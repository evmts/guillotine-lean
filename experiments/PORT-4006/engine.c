/* Stand-in EVM for exercising trace-divergence tooling (PORT-4006).
 *
 * This is NOT guillotine-lean and says nothing about its speed. It is a small
 * original interpreter for an opcode subset which speaks the repository's
 * canonical `--trace` / `--trace-profile` contract and adds a digest protocol:
 *
 *   --digest N          one line per N logical steps: "<steps> <hash>"
 *   --trace - --from A --to B   canonical NDJSON for steps [A,B), then stop;
 *                       each row also carries the running digest as "h"
 *
 * The digest covers pc, op, gas, depth, memSize, refund, every stack word and
 * the memory bytes each store left behind, and the gas a caller keeps. The stack is hashed incrementally,
 * so a step costs O(1) at any stack depth. It is an error-detecting checksum,
 * not a cryptographic hash.
 *
 * MINI_FAULT="<engine>:<kind>:<step>" seeds one bug (gas|value|mem|jump|halt|cost) in
 * the named engine at the first eligible step >= <step>, and prints the step it
 * hit on stderr. Engine "guillotine-cpp" reports static gasCost for MLOAD,
 * MSTORE and MSTORE8, the convention scripts/parity_trace.py already tolerates.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef unsigned __int128 u128;
typedef uint64_t u64;
typedef struct { u64 l[4]; } W;                       /* little-endian limbs */
typedef struct { u64 addr; uint8_t *code; size_t n; int warm; } Acct;
typedef struct { int ok; u64 gas; uint8_t *out; size_t n; } Res;

static Acct accts[16];
static int nacct, static_cost, paranoid, stopped, faulted;
static char fault[16] = "";
static u64 fault_step, seq, chain = 0x243f6a8885a308d3ull;
static enum { PLAIN, TRACE, DIGEST, PROFILE } mode;
static u64 from, to = UINT64_MAX, every = 4096;
static u64 opcount[256], ncalls;
static uint32_t *tri;
static FILE *out;
static char names[256][16];

static void die(const char *m) { fprintf(stderr, "engine: %s\n", m); exit(2); }

static inline u64 mix(u64 a, u64 b) {
    u128 p = (u128)(a ^ 0x9e3779b97f4a7c15ull) * (b ^ 0xc2b2ae3d27d4eb4full);
    return (u64)p ^ (u64)(p >> 64);
}
static inline u64 absorb(u64 h, u64 v) { return mix(h + 0x165667b19e3779f9ull, v) + (h << 7 | h >> 57); }
static inline u64 wordhash(int i, const W *w) {
    u64 h = absorb((u64)i + 1, w->l[0]);
    h = absorb(h, w->l[1]); h = absorb(h, w->l[2]);
    return absorb(h, w->l[3]);
}

static void init_names(void) {
    static const struct { int at; const char *s; } g[] = {
        {0x00, "STOP ADD MUL SUB"}, {0x10, "LT GT"}, {0x14, "EQ ISZERO AND OR XOR NOT"},
        {0x1b, "SHL SHR"}, {0x50, "POP MLOAD MSTORE MSTORE8"}, {0x56, "JUMP JUMPI PC MSIZE GAS JUMPDEST"},
        {0xf3, "RETURN"}, {0xfa, "STATICCALL"}, {0xfd, "REVERT"}};
    for (int i = 0; i < 256; i++) strcpy(names[i], "INVALID");
    for (size_t k = 0; k < sizeof g / sizeof *g; k++) {
        char b[80]; strcpy(b, g[k].s);
        int i = g[k].at;
        for (char *t = strtok(b, " "); t; t = strtok(0, " ")) strcpy(names[i++], t);
    }
    for (int i = 0; i <= 32; i++) snprintf(names[0x5f + i], 16, "PUSH%d", i);
    for (int i = 0; i < 16; i++) { snprintf(names[0x80 + i], 16, "DUP%d", i + 1); snprintf(names[0x90 + i], 16, "SWAP%d", i + 1); }
}

typedef struct {
    W st[1024]; int n; u64 sh;                        /* sh: positional sum of wordhash */
    uint8_t *mem; size_t msz, cap; u64 gas, pc; int depth; u64 win;
} Frame;

static inline void put(Frame *f, int i, W w) {
    if (mode == DIGEST || mode == TRACE) f->sh += wordhash(i, &w) - (i < f->n ? wordhash(i, &f->st[i]) : 0);
    f->st[i] = w; if (i >= f->n) f->n = i + 1;
}
static inline void drop(Frame *f, int k) {
    if (mode == DIGEST || mode == TRACE) for (int i = 1; i <= k; i++) f->sh -= wordhash(f->n - i, &f->st[f->n - i]);
    f->n -= k;
}
static inline W small(u64 v) { return (W){{v, 0, 0, 0}}; }
static inline int fits(const W *w) { return !(w->l[1] | w->l[2] | w->l[3]) && w->l[0] < (1ull << 32); }
static u64 memcost(u64 b) { u64 w = b / 32; return 3 * w + w * w / 512; }

static void hexword(FILE *o, const W *w) {
    int i = 3; while (i > 0 && !w->l[i]) i--;
    fprintf(o, "0x%llx", (unsigned long long)w->l[i]);
    while (i--) fprintf(o, "%016llx", (unsigned long long)w->l[i]);
}

/* Record the state before step `seq`. */
static void observe(Frame *f, int op, u64 cost, u64 stat) {
    if (mode == PLAIN) return;
    if (mode == PROFILE) {
        opcount[op]++;
        if (op == 0xfa) ncalls++;
        u64 w = f->win;                               /* sentinel-prefixed window */
        if (w >= 0x10000) tri[((w & 0xffff) << 8) | op]++;
        f->win = w < 256 ? (w << 8) + op : 0x10000 + (((w << 8) + op) & 0xffff);
        return;
    }
    if (paranoid) {
        u64 h = 0; for (int i = 0; i < f->n; i++) h += wordhash(i, &f->st[i]);
        if (h != f->sh) die("incremental stack hash is wrong");
    }
    chain = absorb(chain, f->pc << 8 | (u64)op);
    chain = absorb(chain, f->gas);
    chain = absorb(chain, (u64)f->depth << 40 | (u64)f->msz);
    chain = absorb(chain, f->sh + (u64)f->n);
    chain = absorb(chain, 0);                          /* refund: always 0 in this subset */
    if (mode == DIGEST) {
        if ((seq + 1) % every == 0) fprintf(out, "%llu %016llx\n", (unsigned long long)seq + 1, (unsigned long long)chain);
        return;
    }
    if (seq < from) return;
    if (seq >= to) { stopped = 1; return; }
    fprintf(out, "{\"depth\":%d,\"gas\":%llu,\"gasCost\":%llu,\"memSize\":%zu,\"op\":%d,\"opName\":\"%s\",\"pc\":%llu,\"refund\":0,\"stack\":[",
            f->depth, (unsigned long long)f->gas, (unsigned long long)(static_cost ? stat : cost), f->msz, op, names[op], (unsigned long long)f->pc);
    for (int i = 0; i < f->n; i++) { fputs(i ? ",\"" : "\"", out); hexword(out, &f->st[i]); fputc('"', out); }
    fprintf(out, "],\"step\":%llu,\"tier\":0", (unsigned long long)seq);
    if (from || to != UINT64_MAX) fprintf(out, ",\"h\":\"%016llx\"", (unsigned long long)chain);
    fputs("}\n", out);
}

static int due(const char *kind) {
    if (faulted || seq < fault_step || strcmp(fault, kind)) return 0;
    faulted = 1; fprintf(stderr, "FAULT %s %llu\n", kind, (unsigned long long)seq); return 1;
}

static void grow(Frame *f, u64 end) {
    end = (end + 31) / 32 * 32;
    if (end <= f->msz) return;
    if (end > f->cap) {
        size_t c = f->cap ? f->cap : 1024; while (c < end) c *= 2;
        if (!(f->mem = realloc(f->mem, c))) die("out of memory");
        memset(f->mem + f->cap, 0, c - f->cap); f->cap = c;
    }
    f->msz = end;
}
/* Fold what a store actually left in memory, not what it was asked to write. */
static void readback(Frame *f, u64 at, u64 n) {
    if (mode != DIGEST && mode != TRACE) return;
    u64 v; chain = absorb(chain, at);
    for (; n >= 8; at += 8, n -= 8) { memcpy(&v, f->mem + at, 8); chain = absorb(chain, v); }
    for (; n; at++, n--) chain = absorb(chain, f->mem[at]);
}

static Acct *find(u64 a) { for (int i = 0; i < nacct; i++) if (accts[i].addr == a) return &accts[i]; return 0; }

static Res run(const uint8_t *code, size_t len, u64 gas, int depth) {
    int entry_warm[16];
    for (int i = 0; i < nacct; ++i) entry_warm[i] = accts[i].warm;
    Frame *f = calloc(1, sizeof *f);
    uint8_t *jd = calloc(len + 1, 1);
    if (!f || !jd) die("out of memory");
    for (size_t i = 0; i < len; i++) { if (code[i] == 0x5b) jd[i] = 1; else if (code[i] >= 0x60 && code[i] <= 0x7f) i += code[i] - 0x5f; }
    f->gas = gas; f->depth = depth; f->win = 1;
    Res r = {0, 0, 0, 0};
    for (;;) {
        int op = f->pc < len ? code[f->pc] : 0, need = 0, grows = 0;
        u64 c = 3, end = 0; int bad = 0;
        if (op >= 0x5f && op <= 0x7f) { grows = 1; if (op == 0x5f) c = 2; }
        else if (op >= 0x80 && op <= 0x8f) { need = op - 0x7f; grows = 1; }
        else if (op >= 0x90 && op <= 0x9f) need = op - 0x8e;
        else switch (op) {
            case 0x00: c = 0; break;
            case 0x02: c = 5; need = 2; break;
            case 0x01: case 0x03: case 0x10: case 0x11: case 0x14: case 0x16: case 0x17: case 0x18: case 0x1b: case 0x1c:
            case 0x52: case 0x53: need = 2; break;
            case 0x15: case 0x19: case 0x51: need = 1; break;
            case 0x50: c = 2; need = 1; break;
            case 0x56: c = 8; need = 1; break;
            case 0x57: c = 10; need = 2; break;
            case 0x58: case 0x59: case 0x5a: c = 2; grows = 1; break;
            case 0x5b: c = 1; break;
            case 0xf3: case 0xfd: c = 0; need = 2; break;
            case 0xfa: c = 100; need = 6; break;
            default: c = 0; bad = 1;
        }
        if (f->n < need || f->n + grows > 1024) bad = 1;
        W *t = f->st + f->n;                          /* t[-1] is the top word */
        u64 stat = c;
        if (!bad) {
            if (op == 0x51 || op == 0x52 || op == 0x53) {
                if (!fits(&t[-1])) bad = 1; else end = t[-1].l[0] + (op == 0x53 ? 1 : 32);
            } else if (op == 0xf3 || op == 0xfd) {
                if (!fits(&t[-1]) || !fits(&t[-2])) bad = 1; else if (t[-2].l[0]) end = t[-1].l[0] + t[-2].l[0];
            } else if (op == 0xfa) {
                for (int i = 3; i <= 6; i++) if (!fits(&t[-i])) bad = 1;
                if (!bad) {
                    if (t[-4].l[0]) end = t[-3].l[0] + t[-4].l[0];
                    if (t[-6].l[0] && t[-5].l[0] + t[-6].l[0] > end) end = t[-5].l[0] + t[-6].l[0];
                    Acct *a = find(t[-2].l[0]);
                    if (a && !a->warm) { c = stat = 2600; }
                    else if (!a && t[-2].l[0] != 4) die("unknown call target");
                }
            }
            if (end > f->msz) c += memcost((end + 31) / 32 * 32) - memcost(f->msz);
            if (op != 0x51 && op != 0x52 && op != 0x53) stat = c;
        }
        int lie = due("cost");                       /* report a wrong gasCost, charge the right one */
        observe(f, op, c + lie, stat + lie);
        if (stopped) break;
        if (due("halt")) { seq++; break; }
        if (due("gas")) c++;
        if (bad || f->gas < c) { seq++; break; }      /* exceptional halt burns all gas */
        if (op == 0xfa) {
            Acct *target = find(t[-2].l[0]);
            if (target) target->warm = 1;
        }
        f->gas -= c; grow(f, end);
        u64 next = f->pc + 1; int made = 0; W a, b, v;
        a = need >= 1 ? t[-1] : small(0); b = need >= 2 ? t[-2] : small(0);
        if (op >= 0x5f && op <= 0x7f) {
            int k = op - 0x5f; v = small(0);
            for (int i = 0; i < k; i++) {
                u64 by = f->pc + 1 + i < len ? code[f->pc + 1 + i] : 0; int bit = 8 * (k - 1 - i);
                v.l[bit / 64] |= by << (bit % 64);
            }
            put(f, f->n, v); next += k; made = 1;
        } else if (op >= 0x80 && op <= 0x8f) { put(f, f->n, t[-need]); made = 1; }
        else if (op >= 0x90 && op <= 0x9f) { v = t[-1]; W o = t[-need]; put(f, f->n - need, v); put(f, f->n - 1, o); }
        else switch (op) {
            case 0x01: { u128 k = 0; for (int i = 0; i < 4; i++) { k += (u128)a.l[i] + b.l[i]; v.l[i] = (u64)k; k >>= 64; } made = 2; break; }
            case 0x03: { u64 br = 0; for (int i = 0; i < 4; i++) { u128 d = (u128)a.l[i] - b.l[i] - br; v.l[i] = (u64)d; br = (u64)(d >> 64) & 1; } made = 2; break; }
            case 0x02: {
                v = small(0);
                for (int i = 0; i < 4; i++) { u64 k = 0; for (int j = 0; i + j < 4; j++) { u128 p = (u128)a.l[i] * b.l[j] + v.l[i + j] + k; v.l[i + j] = (u64)p; k = (u64)(p >> 64); } }
                made = 2; break; }
            case 0x10: case 0x11: {
                int i = 3; while (i > 0 && a.l[i] == b.l[i]) i--;
                v = small(op == 0x10 ? a.l[i] < b.l[i] : a.l[i] > b.l[i]); made = 2; break; }
            case 0x14: v = small(!memcmp(&a, &b, sizeof a)); made = 2; break;
            case 0x15: v = small(!(a.l[0] | a.l[1] | a.l[2] | a.l[3])); made = 3; break;
            case 0x16: for (int i = 0; i < 4; i++) v.l[i] = a.l[i] & b.l[i]; made = 2; break;
            case 0x17: for (int i = 0; i < 4; i++) v.l[i] = a.l[i] | b.l[i]; made = 2; break;
            case 0x18: for (int i = 0; i < 4; i++) v.l[i] = a.l[i] ^ b.l[i]; made = 2; break;
            case 0x19: for (int i = 0; i < 4; i++) v.l[i] = ~a.l[i]; made = 3; break;
            case 0x1b: case 0x1c: {
                v = small(0);
                if (fits(&a) && a.l[0] < 256) {
                    int q = (int)a.l[0] / 64, s = (int)a.l[0] % 64;
                    for (int i = 0; i < 4; i++) {
                        if (op == 0x1b) { if (i >= q) v.l[i] = b.l[i - q] << s | (s && i > q ? b.l[i - q - 1] >> (64 - s) : 0); }
                        else if (i + q < 4) v.l[i] = b.l[i + q] >> s | (s && i + q < 3 ? b.l[i + q + 1] << (64 - s) : 0);
                    }
                }
                made = 2; break; }
            case 0x50: drop(f, 1); break;
            case 0x51: for (int i = 0; i < 4; i++) { memcpy(&v.l[3 - i], f->mem + a.l[0] + 8 * i, 8); v.l[3 - i] = __builtin_bswap64(v.l[3 - i]); } made = 3; break;
            case 0x52: case 0x53: {
                u64 n = op == 0x52 ? 32 : 1;
                if (n == 1) f->mem[a.l[0]] = (uint8_t)b.l[0];
                else for (int i = 0; i < 4; i++) { u64 x = __builtin_bswap64(b.l[3 - i]); memcpy(f->mem + a.l[0] + 8 * i, &x, 8); }
                if (due("mem")) f->mem[a.l[0]] ^= 1;
                readback(f, a.l[0], n); drop(f, 2); break; }
            case 0x56: case 0x57: {
                int take = op == 0x56 || (b.l[0] | b.l[1] | b.l[2] | b.l[3]);
                if (op == 0x57 && due("jump")) take = !take;
                drop(f, need);
                if (take) { if (!fits(&a) || a.l[0] >= len || !jd[a.l[0]]) bad = 1; else next = a.l[0]; }
                break; }
            case 0x58: put(f, f->n, small(f->pc)); made = 1; break;
            case 0x59: put(f, f->n, small(f->msz)); made = 1; break;
            case 0x5a: put(f, f->n, small(f->gas)); made = 1; break;
            case 0xfa: {
                W g = t[-1]; u64 ain = t[-3].l[0], nin = t[-4].l[0], aout = t[-5].l[0], nout = t[-6].l[0], tgt = t[-2].l[0];
                u64 cap = f->gas - f->gas / 64, fwd = (g.l[1] | g.l[2] | g.l[3]) || g.l[0] > cap ? cap : g.l[0];
                Res s = {1, 0, 0, 0};
                f->gas -= fwd; drop(f, 6);
                chain = absorb(chain, f->gas);        /* caller gas is off-trace until the callee returns */
                if (tgt == 4) {
                    u64 pc = 15 + 3 * ((nin + 31) / 32);
                    if (fwd < pc) s.ok = 0;
                    else { s.gas = fwd - pc; s.n = nin; if (nin) { s.out = malloc(nin); memcpy(s.out, f->mem + ain, nin); } }
                } else { seq++; Acct *x = find(tgt); s = run(x->code, x->n, fwd, depth + 1); seq--; }
                if (s.n < nout) nout = s.n;
                if (nout) { memcpy(f->mem + aout, s.out, nout); readback(f, aout, nout); }
                free(s.out); f->gas += s.gas;
                put(f, f->n, small((u64)s.ok));
                if (stopped) goto done;
                break; }
            default: break;
        }
        if (made == 2) { drop(f, 2); put(f, f->n, v); }
        else if (made == 3) put(f, f->n - 1, v);
        if (made && op != 0x5b && due("value")) { v = f->st[f->n - 1]; v.l[0] ^= 1; put(f, f->n - 1, v); }
        seq++;
        if (bad) break;
        if (op == 0x00) { r.ok = 1; r.gas = f->gas; break; }
        if (op == 0xf3 || op == 0xfd) {
            r.ok = op == 0xf3; r.gas = f->gas; r.n = b.l[0];
            if (r.n) { r.out = malloc(r.n); memcpy(r.out, f->mem + a.l[0], r.n); }
            break;
        }
        f->pc = next;
    }
done:
    if (!r.ok) for (int i = 0; i < nacct; ++i) accts[i].warm = entry_warm[i];
    free(f->mem); free(f); free(jd);
    return r;
}

/* Reads only the flat fixture shape written by workloads.py. */
static char *after(char *p, const char *key) { p = strstr(p, key); return p ? p + strlen(key) : 0; }
static int nib(int c) { return c <= '9' ? c - '0' : c - 'a' + 10; }

static int rank(const void *a, const void *b) {
    const u64 *x = a, *y = b;
    if (x[0] != y[0]) return x[0] < y[0] ? 1 : -1;
    return x[1] < y[1] ? -1 : x[1] > y[1];
}

int main(int argc, char **argv) {
    const char *path = 0, *engine = "guillotine-lean", *how = "warm";
    out = stdout;
    for (int i = 1; i < argc; i += 2) {
        if (i + 1 == argc) die("missing option value");
        char *k = argv[i], *v = argv[i + 1];
        if (!strcmp(k, "--workload")) path = v;
        else if (!strcmp(k, "--engine")) engine = v;
        else if (!strcmp(k, "--mode")) how = v;
        else if (!strcmp(k, "--trace") && !strcmp(v, "-")) mode = TRACE;
        else if (!strcmp(k, "--trace-profile") && !strcmp(v, "-")) mode = PROFILE;
        else if (!strcmp(k, "--digest")) { mode = DIGEST; every = strtoull(v, 0, 10); if (!every) die("window must be positive"); }
        else if (!strcmp(k, "--from")) from = strtoull(v, 0, 10);
        else if (!strcmp(k, "--to")) to = strtoull(v, 0, 10);
        else die("unknown option");
    }
    paranoid = getenv("MINI_PARANOID") != 0;
    static_cost = !strcmp(engine, "guillotine-cpp");
    char *spec = getenv("MINI_FAULT"), who[32], kind[16]; unsigned long long at;
    if (spec && *spec) {
        if (sscanf(spec, "%31[^:]:%15[^:]:%llu", who, kind, &at) != 3) die("bad MINI_FAULT");
        if (!strcmp(who, engine)) { strcpy(fault, kind); fault_step = at; }
    }
    init_names();
    FILE *in = path ? fopen(path, "rb") : 0; if (!in) die("cannot open workload");
    fseek(in, 0, SEEK_END); long n = ftell(in); rewind(in);
    char *text = calloc((size_t)n + 1, 1); if (fread(text, 1, (size_t)n, in) != (size_t)n) die("short read");
    fclose(in);
    char *p = after(text, "\"name\": \""), name[64] = ""; if (p) sscanf(p, "%63[^\"]", name);
    for (p = text; (p = after(p, "\"address\": \"0x")); ) {
        if (nacct == 16) die("too many accounts");
        Acct *a = &accts[nacct++]; a->addr = strtoull(p, 0, 16);
        if (!(p = after(p, "\"code\": \"0x"))) die("account without code");
        size_t k = strspn(p, "0123456789abcdef"); a->n = k / 2; a->code = malloc(k / 2 + 1);
        for (size_t i = 0; i < k / 2; i++) a->code[i] = (uint8_t)(nib(p[2 * i]) << 4 | nib(p[2 * i + 1]));
    }
    if (!(p = after(text, "\"to\": \"0x"))) die("no tx.to");
    Acct *a = find(strtoull(p, 0, 16)); if (!a) die("no target account");
    p = after(p, "\"gas_limit\": "); if (!p) die("no tx.gas_limit");
    u64 limit = strtoull(p, 0, 10); if (limit < 21000) die("gas below intrinsic");
    if (mode == PROFILE && !(tri = calloc(1 << 24, sizeof *tri))) die("out of memory");
    a->warm = 1;
    Res r = run(a->code, a->n, limit - 21000, 1);
    if (stopped) return 0;
    if (*fault && !faulted) fprintf(stderr, "FAULT none\n");
    if (mode == DIGEST) {
        if (seq % every) fprintf(out, "%llu %016llx\n", (unsigned long long)seq, (unsigned long long)chain);
    }
    fprintf(out, "{\"engine\":\"%s\",\"workload\":\"%s\",\"success\":%s,\"gas_used\":%llu,\"output_hex\":\"0x", engine, name,
            r.ok ? "true" : "false", (unsigned long long)(limit - r.gas));
    for (size_t i = 0; i < r.n; i++) fprintf(out, "%02x", r.out[i]);
    fputs("\"", out);
    if (mode != PROFILE) fprintf(out, ",\"summary\":true,\"steps\":%llu}\n", (unsigned long long)seq);
    else {
        fprintf(out, ",\"schema_version\":1,\"mode\":\"%s\",\"total_evm_ops\":%llu,\"total_dispatches\":%llu", how, (unsigned long long)seq, (unsigned long long)seq);
        fputs(",\"sload_count\":0,\"sstore_count\":0,\"tload_count\":0,\"tstore_count\":0,\"keccak_count\":0,\"create_count\":0,\"log_count\":0,\"precompile_calls\":{}", out);
        fprintf(out, ",\"call_count\":%llu,\"top_opcodes\":[", (unsigned long long)ncalls);
        u64 (*v)[2] = malloc(sizeof *v * 65536); size_t m = 0;
        for (int i = 0; i < 256; i++) if (opcount[i]) { v[m][0] = opcount[i]; v[m++][1] = (u64)i; }
        qsort(v, m, sizeof *v, rank);
        for (size_t i = 0; i < m; i++) fprintf(out, "%s[\"%s\",%llu]", i ? "," : "", names[v[i][1]], (unsigned long long)v[i][0]);
        fputs("],\"top_trigrams\":[", out); m = 0;
        for (u64 i = 0; i < 1 << 24; i++) if (tri[i]) { if (m == 65536) die("too many trigrams"); v[m][0] = tri[i]; v[m++][1] = i; }
        qsort(v, m, sizeof *v, rank);
        for (size_t i = 0; i < m; i++) fprintf(out, "%s[\"%s,%s,%s\",%llu]", i ? "," : "", names[v[i][1] >> 16], names[v[i][1] >> 8 & 255], names[v[i][1] & 255], (unsigned long long)v[i][0]);
        fputs("]}\n", out);
    }
    return 0;
}
