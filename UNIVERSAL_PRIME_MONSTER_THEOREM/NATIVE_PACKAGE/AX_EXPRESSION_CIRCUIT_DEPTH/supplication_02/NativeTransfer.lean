import UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.AX_EXPRESSION_CIRCUIT_DEPTH.supplication_02.Proof
import UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.AX_UNIVERSAL_COMPRESSION_BOUND.NATIVE_SUB_PACKAGE_MAIN

set_option autoImplicit false
noncomputable section

namespace UniversalPrimeMonsterTheorem

/-- Standalone AX05 native candidate. Consume the canonical AX04 native
supplier and the existing expression-depth transfer. No dependence on
MonsterPackage, the full theorem root, AX06, or AX07. -/
theorem UNIVERSAL_PRIME_EXPRESSION_DEPTH_native
    (q : ℕ) [Fact q.Prime] : ExpressionBound q :=
  UNIVERSAL_PRIME_EXPRESSION_DEPTH q (ax04_native q)

end UniversalPrimeMonsterTheorem
