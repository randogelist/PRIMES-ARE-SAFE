import UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.AX_EXPRESSION_CIRCUIT_DEPTH.supplication_02.NativeTransfer

set_option autoImplicit false
noncomputable section

namespace UniversalPrimeMonsterTheorem

/-- AX05's native contract supplier, for downstream theorem assembly. -/
theorem ax05_native (q : ℕ) [Fact q.Prime] : ExpressionBound q :=
  UNIVERSAL_PRIME_EXPRESSION_DEPTH_native q

end UniversalPrimeMonsterTheorem
