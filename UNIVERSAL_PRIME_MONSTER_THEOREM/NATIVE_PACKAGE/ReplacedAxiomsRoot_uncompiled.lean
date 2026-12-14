import UNIVERSAL_PRIME_MONSTER_THEOREM.Target_Theorem
import UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.AX_EXPRESSION_CIRCUIT_DEPTH.NATIVE_SUB_PACKAGE_MAIN
import UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.AX_STRAIGHT_LINE_MULTIPLICATION_COUNT.«main-endpoints».NativeEndpoint_uncompiled
import UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.AX_COMPRESSION_SHARPNESS.NATIVE_SUB_PACKAGE_MAIN

set_option autoImplicit false
noncomputable section

namespace UniversalPrimeMonsterTheorem

/-- Reassemble the exact historical MonsterPackage from the replacement
native endpoints. AX04 consumes AX02 (hence AX01) and modular AX03;
AX05, AX06 and AX07 consume AX04. The previous conditional assembly
and historical unconditional candidate remain unchanged.
This new root requires its own request-bound native work check. -/
theorem UNIVERSAL_PRIME_MONSTER_THEOREM_replaced_axioms_native
    (q : ℕ) [Fact q.Prime] : MonsterPackage q := by
  have h07 : AX07SharpnessPackage q := ax07_native q
  exact ⟨ax04_native q, ax05_native q, ax06_native q,
    h07.divisor_degree_sharp, h07.divisor_depth_sharp⟩

end UniversalPrimeMonsterTheorem
