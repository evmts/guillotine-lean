"""Original bytecode workloads in the repository's fixture schema."""

import json
import sys

OPS = {"STOP": 0x00, "ADD": 0x01, "MUL": 0x02, "SUB": 0x03, "LT": 0x10, "XOR": 0x18, "SHL": 0x1b, "SHR": 0x1c,
       "POP": 0x50, "MLOAD": 0x51, "MSTORE": 0x52, "JUMP": 0x56, "JUMPI": 0x57, "JUMPDEST": 0x5b,
       "RETURN": 0xf3, "STATICCALL": 0xfa}
OPS.update({f"DUP{i}": 0x7f + i for i in range(1, 17)})
OPS.update({f"SWAP{i}": 0x8f + i for i in range(1, 17)})


def asm(source):
    """Assemble mnemonics, decimal pushes, `name:` labels and `@name` references."""
    code, labels, refs = bytearray(), {}, []
    for word in source.split():
        if word.endswith(":"):
            labels[word[:-1]] = len(code)
            code.append(0x5b)
        elif word.startswith("@"):
            refs.append((len(code) + 1, word[1:]))
            code += b"\x61\0\0"
        elif word.isdigit():
            raw = int(word).to_bytes(max(1, (int(word).bit_length() + 7) // 8), "big")
            code += bytes([0x5f + len(raw)]) + raw
        else:
            code.append(OPS[word])
    for at, name in refs:
        code[at:at + 2] = labels[name].to_bytes(2, "big")
    return "0x" + code.hex()


def fixture(name, accounts, gas):
    rows = [{"address": hex(a), "nonce": 0, "balance": "0x0", "code": c, "storage": []} for a, c in accounts]
    return {"name": name, "hardfork": "OSAKA",
            "block": {"coinbase": "0x80", "timestamp": 0, "number": 1, "basefee": 0,
                      "gas_limit": gas, "prevrandao": 0, "chain_id": 1},
            "accounts": rows,
            "tx": {"caller": "0x21", "to": "0x20", "gas_price": 0, "gas_limit": gas,
                   "value": 0, "input": "0x", "access_list": []}}


END = "0 MSTORE 32 0 RETURN"


def product(n):
    """Multiply-accumulate loop: 14 steps per iteration, shallow stack."""
    return fixture("product", [(0x20, asm(
        f"1 {n} loop: DUP1 SWAP2 MUL 3 ADD SWAP1 1 SWAP1 SUB DUP1 @loop JUMPI POP {END}"))], 21_100 + 64 * n)


def memory(n):
    """Store/load mix that revisits 64 words, expanding memory in the first pass."""
    return fixture("memory", [(0x20, asm(
        f"7 {n} loop: DUP1 63 SWAP1 XOR 5 SHL 2047 DUP2 LT @ok JUMPI POP 0 ok: "
        "DUP3 DUP2 MSTORE MLOAD 13 ADD SWAP2 POP 1 SWAP1 SUB DUP1 @loop JUMPI POP " + END))], 40_000 + 140 * n)


def deep(n, depth=900):
    """The product loop above a tall stack: the adverse case for full-stack traces."""
    return fixture("deep", [(0x20, asm(
        "1 " * depth + f"1 {n} loop: DUP1 SWAP2 MUL 3 ADD SWAP1 1 SWAP1 SUB DUP1 @loop JUMPI POP {END}"))],
        30_000 + 64 * n)


def calls(n):
    """STATICCALL per iteration into a contract that writes and returns a word."""
    child = asm("5 7 MUL " + END)
    return fixture("calls", [(0x20, asm(
        f"{n} loop: 32 0 0 0 64 65535 STATICCALL 0 MLOAD ADD POP 1 SWAP1 SUB DUP1 @loop JUMPI POP 0 MLOAD {END}")),
        (0x40, child)], 40_000 + 260 * n)


MAKERS = {"product": product, "memory": memory, "deep": deep, "calls": calls}

if __name__ == "__main__":
    print(json.dumps(MAKERS[sys.argv[1]](int(sys.argv[2]))))
