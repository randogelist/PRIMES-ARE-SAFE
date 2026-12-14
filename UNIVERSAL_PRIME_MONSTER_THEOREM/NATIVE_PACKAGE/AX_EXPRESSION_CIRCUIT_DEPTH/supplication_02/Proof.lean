import UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.AX_UNIVERSAL_COMPRESSION_BOUND.SUB_PACKAGE_MAIN

set_option autoImplicit false
noncomputable section

open Polynomial
open scoped BigOperators

namespace UniversalPrimeMonsterTheorem

def ExpressionBound (q : ℕ) [Fact q.Prime] : Prop :=
  ∀ c : Circuit (ZMod q), 2 ≤ imageCard q c.polynomial →
    q - 1 ≤ (imageCard q c.polynomial - 1) * 2 ^ c.mulDepth

/-- AX05: transfer to the actual expression model, not an assumed complexity bound. -/
theorem UNIVERSAL_PRIME_EXPRESSION_DEPTH
    (q : ℕ) [Fact q.Prime] (hpoly : PolynomialBound q) :
    ExpressionBound q := by
  intro c hc
  exact (hpoly c.polynomial hc).trans
    (Nat.mul_le_mul_left _ (Circuit.degree_le c))

end UniversalPrimeMonsterTheorem
