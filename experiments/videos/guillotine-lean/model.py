"""Small Python model of the jump path in guillotine-lean, written from the source.

It covers only the opcodes needed here. It is NOT the Lean binary: it exists so the
gas values on screen are computed and compared with what Tests.lean expects.
Source: Guillotine/Hot.lean, Guillotine/Analysis.lean, GuillotineSpec/Evm.lean.
"""

NAMES = {0x00: "STOP", 0x01: "ADD", 0x10: "LT", 0x11: "GT", 0x52: "MSTORE", 0x56: "JUMP",
         0x57: "JUMPI", 0x5B: "JUMPDEST", 0x5F: "PUSH0", 0x60: "PUSH1", 0x80: "DUP1", 0xF3: "RETURN"}


def push_size(op):
    return op - 0x5F if 0x60 <= op <= 0x7F else 0


def boundaries(code):
    pc, out = 0, set()
    while pc < len(code):
        out.add(pc)
        pc += 1 + push_size(code[pc])
    return out


def valid_dest(code, dest):
    return 0 <= dest < len(code) and code[dest] == 0x5B and dest in boundaries(code)


def clear_window(code, dest):
    """True when no byte in the 32 before dest could be a PUSH that covers it."""
    return all(push_size(code[dest - k]) <= k - 1 for k in range(1, min(dest, 32) + 1))


def jump_trace(code, gas, tier):
    """PUSH1/JUMP/JUMPDEST/STOP only. Returns (success, gas left, dispatches, tags)."""
    tags = [0] * len(code)
    if tier == "tier1":  # whole-code compile: fuse PUSH1+JUMP, mark every JUMPDEST
        for pc in boundaries(code):
            if code[pc] == 0x5B:
                tags[pc] = 0xC0
            elif code[pc] == 0x60 and pc + 2 < len(code) and code[pc + 2] == 0x56:
                tags[pc] = 2
    pc, stack, steps = 0, [], []
    while True:
        if pc >= len(code): return True, gas, steps, tags
        op, before = code[pc], gas
        if tags[pc] == 2 and op == 0x60 and gas >= 11:
            dest, gas, name = code[pc + 1], gas - 11, "PUSH1+JUMP"
            if not valid_dest(code, dest): return False, 0, steps, tags
            if gas:  # compiled target also consumes its JUMPDEST, but only if payable
                dest, gas, name = dest + 1, gas - 1, "PUSH1+JUMP+JUMPDEST"
            pc = dest
        elif op == 0x60 and gas >= 3:
            stack.append(code[pc + 1] if pc + 1 < len(code) else 0)
            pc, gas, name = pc + 2, gas - 3, "PUSH1"
        elif op == 0x56 and gas >= 8:
            if not stack: return False, 0, steps, tags
            dest = stack.pop()
            if not valid_dest(code, dest):
                return False, 0, steps, tags
            if not tags[dest] & 0x40:
                tags[dest] = 0x80 | ((tags[dest] & 3) + 1)
            pc, gas, name = dest, gas - 8, "JUMP"
        elif op == 0x5B and gas >= 1:
            pc, gas, name = pc + 1, gas - 1, "JUMPDEST"
        elif op == 0x00:
            return True, gas, steps, tags
        else:
            return False, 0, steps + [("OUT OF GAS at " + NAMES[op], before, 0)], tags
        steps.append((name, before, gas))


def run_plain(code):
    """Gas-free run that records taken jumps, used for the counted-loop note."""
    pc, st, jumps, mem = 0, [], [], 0
    while pc < len(code):
        op = code[pc]
        nxt = pc + 1 + push_size(op)
        if op == 0x5F: st.append(0)
        elif op == 0x60: st.append(code[pc + 1] if pc + 1 < len(code) else 0)
        elif op == 0x80: st.append(st[-1])
        elif op == 0x01: st.append(st.pop() + st.pop())
        elif op in (0x10, 0x11):
            a, b = st.pop(), st.pop()
            st.append(int(a < b if op == 0x10 else a > b))
        elif op == 0x52: _, mem = st.pop(), st.pop()
        elif op == 0x57:
            dest, cond = st.pop(), st.pop()
            if cond:
                jumps.append(dest)
                if not valid_dest(code, dest): return "invalid jump", jumps, mem
                nxt = dest
        elif op in (0x00, 0xF3): return "success", jumps, mem
        elif op != 0x5B: raise ValueError(hex(op))
        pc = nxt
    return "success", jumps, mem


CODE = bytes.fromhex("6003565b00")

if __name__ == "__main__":
    for tier in ("adaptive", "tier1"):
        for gas in (12, 11):
            print(tier, gas, jump_trace(CODE, gas, tier))
    print("Tests.lean line 61 loop:", run_plain(bytes.fromhex("5f5b6001018060081060025760005260206000f3")))
