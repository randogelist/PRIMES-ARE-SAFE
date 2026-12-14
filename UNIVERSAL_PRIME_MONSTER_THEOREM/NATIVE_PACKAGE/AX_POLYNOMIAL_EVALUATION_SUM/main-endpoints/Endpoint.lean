import UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.AX_POLYNOMIAL_EVALUATION_SUM.supplication_02.NativeProvider

set_option autoImplicit false
noncomputable section

open Polynomial
open scoped BigOperators

namespace UniversalPrimeMonsterTheorem

/-- AX02 public unconditional contract supplier. -/
theorem ax02_native (q : ℕ) [Fact q.Prime] :
    PolynomialCancellation q :=
  polynomialCancellation_native q

/-- Expanded AX02 endpoint over every prime field, including q = 2.
No power-sum cancellation premise remains. -/
theorem polynomial_eval_sum_zero_of_natDegree_lt_native
    (q : ℕ) [Fact q.Prime] (G : (ZMod q)[X])
    (hG : G.natDegree < q - 1) :
    (∑ x : ZMod q, G.eval x) = 0 := by
  simpa only [evalSum] using ax02_native q G hG

end UniversalPrimeMonsterTheorem
