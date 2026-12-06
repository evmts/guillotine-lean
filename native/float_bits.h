// Inline definitions of the two Lean runtime bit casts used by the unboxed
// EVM stack (`Float.ofBits`, `Float.toBits` over `FloatArray`). The runtime
// exports them as out-of-line functions; a call per stack limb would dominate
// the interpreter. Both are plain 64-bit reinterpretations, exactly as in the
// Lean runtime. No interpreter logic lives here.
#ifndef GUILLOTINE_FLOAT_BITS_H
#define GUILLOTINE_FLOAT_BITS_H
#include <stdint.h>
static inline __attribute__((always_inline)) double guillotine_float_of_bits(uint64_t u) {
  double d;
  __builtin_memcpy(&d, &u, sizeof d);
  return d;
}
static inline __attribute__((always_inline)) uint64_t guillotine_float_to_bits(double d) {
  uint64_t u;
  __builtin_memcpy(&u, &d, sizeof u);
  return u;
}
#define lean_float_of_bits guillotine_float_of_bits
#define lean_float_to_bits guillotine_float_to_bits
#endif
