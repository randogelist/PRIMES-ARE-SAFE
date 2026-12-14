import UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.CORE.SUB_PACKAGE_MAIN

set_option autoImplicit false
noncomputable section

open Polynomial
open scoped BigOperators

namespace UniversalPrimeMonsterTheorem

/-- AX01, explicit open mathematical obligation (not a Lean axiom). -/
def PowerSumCancellation (q : ℕ) [Fact q.Prime] : Prop :=
  ∀ k : ℕ, k < q - 1 → (∑ x : ZMod q, x ^ k) = 0

end UniversalPrimeMonsterTheorem
