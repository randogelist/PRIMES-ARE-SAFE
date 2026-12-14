import UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.AX_COMPRESSION_SHARPNESS.supplication_01.Contracts
import UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.AX_UNIVERSAL_COMPRESSION_BOUND.SUB_PACKAGE_MAIN

set_option autoImplicit false
noncomputable section

open Polynomial
open scoped BigOperators

namespace UniversalPrimeMonsterTheorem

/-- Cancel a strictly positive common natural-number factor. -/
theorem cancel_positive_factor {m a b : ℕ}
    (hm : 0 < m) (h : m * a ≤ m * b) : a ≤ b := by
  by_contra! hlt
  exact (not_lt_of_ge h) (Nat.mul_lt_mul_of_pos_left hlt hm)

def DivisorDegreeSharp (q : ℕ) [Fact q.Prime] : Prop :=
  ∀ m d : ℕ, 0 < m → 0 < d → m * d = q - 1 →
    imageCard q ((X : (ZMod q)[X]) ^ d) = m + 1 ∧
    ((X : (ZMod q)[X]) ^ d).natDegree = d ∧
    ∀ F : (ZMod q)[X], imageCard q F = m + 1 → d ≤ F.natDegree

theorem UNIVERSAL_PRIME_DIVISOR_DEGREE_SHARP
    (q : ℕ) [Fact q.Prime]
    (hpoly : PolynomialBound q) (himage : PowerImageWitness q) :
    DivisorDegreeSharp q := by
  intro m d hm hd hmd
  refine ⟨himage m d hm hd hmd, ?_, ?_⟩
  · simp [Polynomial.natDegree_pow]
  · intro F hF
    have hs : 2 ≤ imageCard q F := by omega
    have h := hpoly F hs
    rw [hF, Nat.add_sub_cancel, ← hmd] at h
    exact cancel_positive_factor hm h

end UniversalPrimeMonsterTheorem
