import UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.AX_POLYNOMIAL_EVALUATION_SUM.SUB_PACKAGE_MAIN
import UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.AX_FIBRE_INDICATOR.SUB_PACKAGE_MAIN

set_option autoImplicit false
noncomputable section

open Polynomial
open scoped BigOperators

namespace UniversalPrimeMonsterTheorem

def PolynomialBound (q : ℕ) [Fact q.Prime] : Prop :=
  ∀ F : (ZMod q)[X], 2 ≤ imageCard q F →
    q - 1 ≤ (imageCard q F - 1) * F.natDegree

/-- AX04: actual assembly of the cancellation and indicator contracts. -/
theorem UNIVERSAL_PRIME_POLYNOMIAL_COMPRESSION
    (q : ℕ) [Fact q.Prime]
    (hcancel : PolynomialCancellation q)
    (hindicator : FibreIndicatorWitness q) : PolynomialBound q := by
  intro F hF
  by_contra! hsmall
  obtain ⟨G, hG, hsum⟩ := hindicator F hF
  exact hsum (hcancel G (hG.trans_lt hsmall))

end UniversalPrimeMonsterTheorem
