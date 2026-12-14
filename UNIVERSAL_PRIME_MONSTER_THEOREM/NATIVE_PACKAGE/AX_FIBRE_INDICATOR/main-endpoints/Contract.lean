import UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.CORE.SUB_PACKAGE_MAIN

set_option autoImplicit false
noncomputable section

open Polynomial
open scoped BigOperators

namespace UniversalPrimeMonsterTheorem

/-- AX03: nonzero-sum polynomial witness with the degree budget.
The intended witness is the unnormalized product over the image minus a.
No compression inequality is assumed directly. -/
def FibreIndicatorWitness (q : ℕ) [Fact q.Prime] : Prop :=
  ∀ F : (ZMod q)[X], 2 ≤ imageCard q F →
    ∃ G : (ZMod q)[X],
      G.natDegree ≤ (imageCard q F - 1) * F.natDegree ∧
      evalSum q G ≠ 0

end UniversalPrimeMonsterTheorem
