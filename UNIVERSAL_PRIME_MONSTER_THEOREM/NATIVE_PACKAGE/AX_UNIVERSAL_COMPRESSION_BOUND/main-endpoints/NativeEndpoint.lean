import UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.AX_UNIVERSAL_COMPRESSION_BOUND.supplication_02.NativeProof

set_option autoImplicit false
noncomputable section

open Polynomial

namespace UniversalPrimeMonsterTheorem

/-- AX04 native contract supplier for downstream nodes. -/
theorem ax04_native (q : ℕ) [Fact q.Prime] : PolynomialBound q :=
  UNIVERSAL_PRIME_POLYNOMIAL_COMPRESSION_native q

/-- Public unconditional AX04 endpoint, with only the prime-field and
nonconstant-image premises. This exact declaration is a new work-check
candidate, not a separately certified theorem-binary. -/
theorem AX04_UNIVERSAL_COMPRESSION_BOUND
    (q : ℕ) [Fact q.Prime] (F : (ZMod q)[X])
    (hF : 2 ≤ imageCard q F) :
    q - 1 ≤ (imageCard q F - 1) * F.natDegree :=
  ax04_native q F hF

end UniversalPrimeMonsterTheorem
