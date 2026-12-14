import UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.AX_PRIME_FIELD_POWER_SUM.SUB_PACKAGE_MAIN

set_option autoImplicit false
noncomputable section

open Polynomial
open scoped BigOperators

namespace UniversalPrimeMonsterTheorem

def PolynomialCancellation (q : ℕ) [Fact q.Prime] : Prop :=
  ∀ G : (ZMod q)[X], G.natDegree < q - 1 → evalSum q G = 0

/-- AX02: expand coefficients, interchange finite sums, use AX01. -/
theorem polynomial_eval_sum_zero_of_natDegree_lt
    (q : ℕ) [Fact q.Prime] (h : PowerSumCancellation q) :
    PolynomialCancellation q := by
  classical
  intro G hG
  unfold evalSum
  simp only [Polynomial.eval_eq_sum, Polynomial.sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k hk
  rw [← Finset.mul_sum, h k ((Polynomial.le_natDegree_of_mem_supp k hk).trans_lt hG), mul_zero]

end UniversalPrimeMonsterTheorem
