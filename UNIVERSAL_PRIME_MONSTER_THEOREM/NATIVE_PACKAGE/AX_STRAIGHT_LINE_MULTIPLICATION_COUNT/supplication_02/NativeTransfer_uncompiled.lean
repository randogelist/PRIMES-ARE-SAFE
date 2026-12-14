import UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.AX_STRAIGHT_LINE_MULTIPLICATION_COUNT.supplication_01.DegreeSupply_uncompiled
import UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.AX_STRAIGHT_LINE_MULTIPLICATION_COUNT.supplication_02.Proof
import UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.AX_UNIVERSAL_COMPRESSION_BOUND.NATIVE_SUB_PACKAGE_MAIN

set_option autoImplicit false
noncomputable section

open Polynomial

namespace UniversalPrimeMonsterTheorem

/-- Consume the canonical native AX04 supplier. Retain the local alias to
preserve the existing AX06 declarations and their dependent binders. -/
private theorem ax06_polynomial_supply (q : ℕ) [Fact q.Prime] :
    PolynomialBound q :=
  ax04_native q

/-- AX06's independent unconditional endpoint. Only primality is assumed;
nonconstant output is part of the StraightLineBound statement. -/
theorem ax06_native (q : ℕ) [Fact q.Prime] :
    StraightLineBound q := by
  intro n p hp
  exact UNIVERSAL_PRIME_STRAIGHT_LINE_COUNT q
    (ax06_polynomial_supply q) (n := n) p hp

/-- The same obstruction applies to any retained register, not just
register zero. It uses the total shared multiplication count. -/
theorem ax06_register_bound_native (q : ℕ) [Fact q.Prime]
    {n : ℕ} (p : StraightLine.Program (ZMod q) n) (i : Fin n)
    (hi : 2 ≤ imageCard q (p.polynomial i)) :
    q - 1 ≤ (imageCard q (p.polynomial i) - 1) * 2 ^ p.mulCount :=
  (ax06_polynomial_supply q (p.polynomial i) hi).trans
    (Nat.mul_le_mul_left _ (ax06_register_degree_le p i))

/-- Binary-output specialization; no logarithm or real-number dependency. -/
theorem ax06_binary_bound_native (q : ℕ) [Fact q.Prime]
    {n : ℕ} (p : StraightLine.Program (ZMod q) n)
    (hi : imageCard q p.output = 2) :
    q - 1 ≤ 2 ^ p.mulCount := by
  have hn : 2 ≤ imageCard q p.output := by rw [hi]
  have h := ax06_native q (n := n) p hn
  simpa [hi] using h

end UniversalPrimeMonsterTheorem
