// Cryptographic primitives adapted from evmts/guillotine-c, MIT, Copyright
// 2023. Fork dispatch, input-dependent gas charges and identity are implemented
// in Lean.
#include <blst.h>
#include <gmp.h>
#include <lean/lean.h>
#include <mcl/bn_c384_256.h>
#include <openssl/ec.h>
#include <openssl/obj_mac.h>
#include <openssl/sha.h>
#include <pthread.h>
#include <secp256k1_recovery.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint8_t B;
typedef lean_object *Result;

static Result some(lean_object *value) {
  lean_object *obj = lean_alloc_ctor(1, 1, 0);
  lean_ctor_set(obj, 0, value);
  return obj;
}

static Result output(const B *p, size_t size) {
  lean_object *bytes = lean_alloc_sarray(1, size, size);
  if (size)
    memcpy(lean_sarray_cptr(bytes), p, size);
  return some(bytes);
}

#define BAD lean_box(0)
#define OUT(p, n) output(p, n)

static Result recover(B *buf) {
  for (int i = 32; i < 63; i++)
    if (buf[i])
      return OUT(NULL, 0);
  if (buf[63] != 27 && buf[63] != 28)
    return OUT(NULL, 0);
  B pubkey[65];
  size_t n = sizeof(pubkey);
  secp256k1_ecdsa_recoverable_signature sig;
  secp256k1_pubkey pub;
  const secp256k1_context *ctx = secp256k1_context_static;
  if (!secp256k1_ecdsa_recoverable_signature_parse_compact(ctx, &sig, buf + 64,
                                                           buf[63] - 27) ||
      !secp256k1_ecdsa_recover(ctx, &pub, &sig, buf) ||
      !secp256k1_ec_pubkey_serialize(ctx, pubkey, &n, &pub,
                                     SECP256K1_EC_UNCOMPRESSED))
    return OUT(NULL, 0);
  return OUT(pubkey + 1, 64);
}

// P-256 has cofactor one, so a point with coordinates below the field prime
// that satisfies the curve equation is a valid public key. That skips the
// order multiplication EC_KEY_check_key performs. The key object is reused.
static bool p256(B *p) {
  static _Thread_local EC_KEY *k;
  static _Thread_local EC_POINT *q;
  if (!k) {
    k = EC_KEY_new_by_curve_name(NID_X9_62_prime256v1);
    if (!k || !(q = EC_POINT_new(EC_KEY_get0_group(k))))
      abort();
  }
  static const B prime[32] = {0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x01,
                              0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
                              0x00, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff,
                              0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff};
  if (memcmp(p + 96, prime, 32) >= 0 || memcmp(p + 128, prime, 32) >= 0)
    return false;
  ECDSA_SIG *s = ECDSA_SIG_new();
  BIGNUM *x = BN_bin2bn(p + 96, 32, NULL), *y = BN_bin2bn(p + 128, 32, NULL);
  if (!s || !x || !y ||
      !ECDSA_SIG_set0(s, BN_bin2bn(p + 32, 32, NULL),
                      BN_bin2bn(p + 64, 32, NULL)))
    abort();
  bool ok =
      EC_POINT_set_affine_coordinates(EC_KEY_get0_group(k), q, x, y, NULL) &&
      EC_KEY_set_public_key(k, q) && ECDSA_do_verify(p, 32, s, k) == 1;
  BN_free(x);
  BN_free(y);
  ECDSA_SIG_free(s);
  return ok;
}

// Called after Lean has checked the length restriction and charged gas. Inputs
// contain exactly the declared operands, including any right padding.
LEAN_EXPORT lean_obj_res guillotine_modexp(b_lean_obj_arg base,
                                           b_lean_obj_arg exp,
                                           b_lean_obj_arg modulus) {
  size_t len = lean_sarray_size(modulus);
  lean_object *result = lean_alloc_sarray(1, len, len);
  B *out = lean_sarray_cptr(result);
  memset(out, 0, len);
  mpz_t b, e, m;
  mpz_inits(b, e, m, NULL);
  mpz_import(b, lean_sarray_size(base), 1, 1, 1, 0, lean_sarray_cptr(base));
  mpz_import(e, lean_sarray_size(exp), 1, 1, 1, 0, lean_sarray_cptr(exp));
  mpz_import(m, len, 1, 1, 1, 0, lean_sarray_cptr(modulus));
  if (mpz_sgn(m)) {
    mpz_powm(b, b, e, m);
    size_t n = (mpz_sizeinbase(b, 2) + 7) / 8;
    mpz_export(out + len - n, NULL, 1, 1, 1, 0, b);
  }
  mpz_clears(b, e, m, NULL);
  return result;
}
static void blake(B *out, B *p, uint32_t rounds) {
  static const uint64_t iv[] = {0x6a09e667f3bcc908, 0xbb67ae8584caa73b,
                                0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
                                0x510e527fade682d1, 0x9b05688c2b3e6c1f,
                                0x1f83d9abfb41bd6b, 0x5be0cd19137e2179};
  static const B sigma[10][16] = {
      {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15},
      {14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3},
      {11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4},
      {7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8},
      {9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13},
      {2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9},
      {12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11},
      {13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10},
      {6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5},
      {10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0}};
  uint64_t h[8], v[16], m[16], t[2];
  memcpy(h, p + 4, 64);
  memcpy(m, p + 68, 128);
  memcpy(t, p + 196, 16);
  memcpy(v, h, 64);
  memcpy(v + 8, iv, 64);
  v[12] ^= t[0];
  v[13] ^= t[1];
  if (p[212])
    v[14] = ~v[14];
  for (uint32_t i = 0; i < rounds; i++) {
    const B *s = sigma[i % 10];
    for (int j = 0; j < 8; j++) {
      int a = j % 4, b = 4 + (a + (j >= 4)) % 4, c = 8 + (a + 2 * (j >= 4)) % 4,
          d = 12 + (a + 3 * (j >= 4)) % 4;
      v[a] += v[b] + m[s[j * 2]];
      v[d] = __builtin_rotateright64(v[d] ^ v[a], 32);
      v[c] += v[d];
      v[b] = __builtin_rotateright64(v[b] ^ v[c], 24);
      v[a] += v[b] + m[s[j * 2 + 1]];
      v[d] = __builtin_rotateright64(v[d] ^ v[a], 16);
      v[c] += v[d];
      v[b] = __builtin_rotateright64(v[b] ^ v[c], 63);
    }
  }
  for (int i = 0; i < 8; i++)
    h[i] ^= v[i] ^ v[i + 8];
  memcpy(out, h, 64);
}
static pthread_once_t bn_once = PTHREAD_ONCE_INIT, kzg_once = PTHREAD_ONCE_INIT;
static void init_bn(void) {
  if (mclBn_init(MCL_BN_SNARK1, MCLBN_COMPILED_TIME_VAR))
    abort();
  // g2() checks the subgroup once, explicitly.
  mclBn_verifyOrderG2(0);
}
static bool fp(mclBnFp *x, B *p) {
  static const B prime[32] = {0x30, 0x64, 0x4e, 0x72, 0xe1, 0x31, 0xa0, 0x29,
                              0xb8, 0x50, 0x45, 0xb6, 0x81, 0x81, 0x58, 0x5d,
                              0x97, 0x81, 0x6a, 0x91, 0x68, 0x71, 0xca, 0x8d,
                              0x3c, 0x20, 0x8c, 0x16, 0xd8, 0x7c, 0xfd, 0x47};
  return memcmp(p, prime, 32) < 0 && !mclBnFp_setBigEndianMod(x, p, 32);
}
static bool zero(B *p, size_t n) {
  for (size_t i = 0; i < n; i++)
    if (p[i])
      return false;
  return true;
}
static bool g1(mclBnG1 *q, B *p) {
  if (zero(p, 64)) {
    mclBnG1_clear(q);
    return true;
  }
  mclBnFp_setInt(&q->z, 1);
  return fp(&q->x, p) && fp(&q->y, p + 32) && mclBnG1_isValid(q);
}
static bool g2(mclBnG2 *q, B *p) {
  if (zero(p, 128)) {
    mclBnG2_clear(q);
    return true;
  }
  mclBnFp2_clear(&q->z);
  mclBnFp_setInt(&q->z.d[0], 1);
  return fp(&q->x.d[1], p) && fp(&q->x.d[0], p + 32) &&
         fp(&q->y.d[1], p + 64) && fp(&q->y.d[0], p + 96) &&
         mclBnG2_isValid(q) && mclBnG2_isValidOrder(q);
}
static Result bn(int id, B *p, size_t n, B *buf) {
  pthread_once(&bn_once, init_bn);
  B out[64] = {0};
  mclBnG1 a, b;
  if (id == 8) {
    if (n % 192)
      return BAD;
    // One shared Miller loop over every pair with two finite points.
    size_t pairs = 0;
    mclBnG1 *ps = calloc(n / 192 + 1, sizeof(*ps));
    mclBnG2 *qs = calloc(n / 192 + 1, sizeof(*qs));
    if (!ps || !qs)
      abort();
    for (size_t i = 0; i < n; i += 192) {
      if (!g1(&ps[pairs], p + i) || !g2(&qs[pairs], p + i + 64)) {
        free(ps);
        free(qs);
        return BAD;
      }
      pairs += !mclBnG1_isZero(&ps[pairs]) && !mclBnG2_isZero(&qs[pairs]);
    }
    mclBnGT acc;
    mclBnGT_setInt(&acc, 1);
    if (pairs) {
      mclBn_millerLoopVec(&acc, ps, qs, pairs);
      mclBn_finalExp(&acc, &acc);
    }
    free(ps);
    free(qs);
    out[31] = mclBnGT_isOne(&acc);
    return OUT(out, 32);
  }
  if (!g1(&a, buf))
    return BAD;
  if (id == 6) {
    if (!g1(&b, buf + 64))
      return BAD;
    mclBnG1_add(&a, &a, &b);
  } else {
    mclBnFr scalar;
    if (mclBnFr_setBigEndianMod(&scalar, buf + 64, 32))
      return BAD;
    mclBnG1_mul(&a, &a, &scalar);
  }
  if (!mclBnG1_isZero(&a)) {
    mclBnG1_normalize(&a, &a);
    B le[64];
    if (mclBnFp_serialize(le, 32, &a.x) != 32 ||
        mclBnFp_serialize(le + 32, 32, &a.y) != 32)
      abort();
    for (int i = 0; i < 64; i++)
      out[i] = le[i ^ 31];
  }
  return OUT(out, 64);
}
// The packaged c-kzg archive omits the setup and eip4844 header directories.
// Keep the settings opaque and aligned for the library's process lifetime.
static _Alignas(64) B settings[65536];
extern int load_trusted_setup_file(void *, FILE *, uint64_t);
extern int verify_kzg_proof(bool *, const void *, const void *, const void *,
                            const void *, const void *);
static void init_kzg(void) {
  FILE *f = fopen("/opt/evm-deps/trusted_setup.txt", "r");
  if (!f || load_trusted_setup_file(settings, f, 0) || fclose(f))
    abort();
}
static bool field(blst_fp *x, B *p) {
  B b[48];
  blst_fp_from_bendian(x, p + 16);
  blst_bendian_from_fp(b, x);
  return zero(p, 16) && !memcmp(b, p + 16, 48);
}
static bool point1(blst_p1 *q, B *p, bool sub) {
  blst_p1_affine t;
  if (!field(&t.x, p) || !field(&t.y, p + 64))
    return false;
  blst_p1_from_affine(q, &t);
  return blst_p1_on_curve(q) && (!sub || blst_p1_in_g1(q));
}
static bool field2(blst_fp2 *x, B *p) {
  return field(&x->fp[0], p) && field(&x->fp[1], p + 64);
}
static bool point2(blst_p2 *q, B *p, bool sub) {
  blst_p2_affine t;
  if (!field2(&t.x, p) || !field2(&t.y, p + 128))
    return false;
  blst_p2_from_affine(q, &t);
  return blst_p2_on_curve(q) && (!sub || blst_p2_in_g2(q));
}
static Result bls(int id, B *p, size_t n) {
  B out[256] = {0};
  blst_p1 a = {0}, b;
  blst_p2 c = {0}, d;
  if (!n)
    return BAD;
  if (id == 11) {
    if (n != 256 || !point1(&a, p, false) || !point1(&b, p + 128, false))
      return BAD;
    blst_p1_add_or_double(&a, &a, &b);
  }
  if (id == 13) {
    if (n != 512 || !point2(&c, p, false) || !point2(&d, p + 256, false))
      return BAD;
    blst_p2_add_or_double(&c, &c, &d);
  }
  if (id == 12 || id == 14) {
    size_t step = id == 12 ? 160 : 288;
    if (n % step)
      return BAD;
    for (size_t i = 0; i < n; i += step) {
      blst_scalar s;
      blst_scalar_from_bendian(&s, p + i + step - 32);
      if (id == 12) {
        if (!point1(&b, p + i, true))
          return BAD;
        blst_p1_mult(&b, &b, s.b, 256);
        blst_p1_add_or_double(&a, &a, &b);
      } else {
        if (!point2(&d, p + i, true))
          return BAD;
        blst_p2_mult(&d, &d, s.b, 256);
        blst_p2_add_or_double(&c, &c, &d);
      }
    }
  }
  if (id == 15) {
    if (n % 384)
      return BAD;
    blst_fp12 acc = *blst_fp12_one(), t;
    for (size_t i = 0; i < n; i += 384) {
      if (!point1(&b, p + i, true) || !point2(&d, p + i + 128, true))
        return BAD;
      if (blst_p1_is_inf(&b) || blst_p2_is_inf(&d))
        continue;
      blst_p1_affine x;
      blst_p2_affine y;
      blst_p1_to_affine(&x, &b);
      blst_p2_to_affine(&y, &d);
      blst_miller_loop(&t, &y, &x);
      blst_fp12_mul(&acc, &acc, &t);
    }
    blst_final_exp(&acc, &acc);
    out[31] = blst_fp12_is_one(&acc);
    return OUT(out, 32);
  }
  if (id == 16) {
    blst_fp x;
    if (n != 64 || !field(&x, p))
      return BAD;
    blst_map_to_g1(&a, &x, NULL);
  }
  if (id == 17) {
    blst_fp2 x;
    if (n != 128 || !field2(&x, p))
      return BAD;
    blst_map_to_g2(&c, &x, NULL);
  }
  if (id == 11 || id == 12 || id == 16) {
    blst_p1_affine x;
    blst_p1_to_affine(&x, &a);
    blst_bendian_from_fp(out + 16, &x.x);
    blst_bendian_from_fp(out + 80, &x.y);
    return OUT(out, 128);
  }
  blst_p2_affine y;
  blst_p2_to_affine(&y, &c);
  for (int i = 0; i < 2; i++) {
    blst_bendian_from_fp(out + 16 + 64 * i, &y.x.fp[i]);
    blst_bendian_from_fp(out + 144 + 64 * i, &y.y.fp[i]);
  }
  return OUT(out, 256);
}

LEAN_EXPORT lean_obj_res guillotine_precompile(uint32_t id,
                                               b_lean_obj_arg input) {
  B buf[128] = {0}, out[64] = {0};
  B *p = lean_sarray_cptr(input);
  size_t n = lean_sarray_size(input);
  if (id == 1 || (id >= 6 && id <= 7)) {
    memcpy(buf, p, n < sizeof(buf) ? n : sizeof(buf));
  }
  switch (id) {
  case 1:
    return recover(buf);
  case 2:
    SHA256(p, n, out);
    return OUT(out, 32);
  case 6:
  case 7:
  case 8:
    return bn(id, p, n, buf);
  case 9:
    if (n != 213 || p[212] > 1)
      return BAD;
    blake(out, p,
          (uint32_t)p[0] << 24 | (uint32_t)p[1] << 16 | (uint32_t)p[2] << 8 |
              p[3]);
    return OUT(out, 64);
  case 10: {
    if (n != 192)
      return BAD;
    SHA256(p + 96, 48, out);
    out[0] = 1;
    if (memcmp(out, p, 32))
      return BAD;
    pthread_once(&kzg_once, init_kzg);
    bool ok = false;
    if (verify_kzg_proof(&ok, p + 96, p + 32, p + 64, p + 144, settings) || !ok)
      return BAD;
    static const B scalar_order[32] = {
        0x73, 0xed, 0xa7, 0x53, 0x29, 0x9d, 0x7d, 0x48, 0x33, 0x39, 0xd8,
        0x08, 0x09, 0xa1, 0xd8, 0x05, 0x53, 0xbd, 0xa4, 0x02, 0xff, 0xfe,
        0x5b, 0xfe, 0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x01};
    memset(out, 0, 32);
    out[30] = 16;
    memcpy(out + 32, scalar_order, 32);
    return OUT(out, 64);
  }
  case 11:
  case 12:
  case 13:
  case 14:
  case 15:
  case 16:
  case 17:
    return bls(id, p, n);
  case 256:
    out[31] = 1;
    return OUT(out, n == 160 && p256(p) ? 32 : 0);
  default:
    return BAD;
  }
}
