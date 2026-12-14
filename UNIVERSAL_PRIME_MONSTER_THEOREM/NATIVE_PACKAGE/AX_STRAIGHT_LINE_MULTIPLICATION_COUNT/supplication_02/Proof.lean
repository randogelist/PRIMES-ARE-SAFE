import UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.AX_UNIVERSAL_COMPRESSION_BOUND.SUB_PACKAGE_MAIN

set_option autoImplicit false
noncomputable section

open Polynomial
open scoped BigOperators

namespace UniversalPrimeMonsterTheorem

def StraightLineBound (q : ℕ) [Fact q.Prime] : Prop :=
  ∀ {n : ℕ} (p : StraightLine.Program (ZMod q) n),
    2 ≤ imageCard q p.output →
    q - 1 ≤ (imageCard q p.output - 1) * 2 ^ p.mulCount

/-- AX06: transfer to shared-register multiplication instructions. -/
theorem UNIVERSAL_PRIME_STRAIGHT_LINE_COUNT
    (q : ℕ) [Fact q.Prime] (hpoly : PolynomialBound q) :
    StraightLineBound q := by
  intro n p hp
  exact (hpoly p.output hp).trans
    (Nat.mul_le_mul_left _ (StraightLine.Program.output_degree_le p))

end UniversalPrimeMonsterTheorem
