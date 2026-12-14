import UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.AX_POLYNOMIAL_EVALUATION_SUM.supplication_01.Proof

set_option autoImplicit false
noncomputable section

namespace UniversalPrimeMonsterTheorem

/-- AX02 unconditional supplier, obtained from the existing AX02 assembly
and AX01's theorem-backed prime-field power-sum cancellation. -/
theorem polynomialCancellation_native
    (q : ℕ) [Fact q.Prime] : PolynomialCancellation q :=
  polynomial_eval_sum_zero_of_natDegree_lt q (ax01_native q)

end UniversalPrimeMonsterTheorem
