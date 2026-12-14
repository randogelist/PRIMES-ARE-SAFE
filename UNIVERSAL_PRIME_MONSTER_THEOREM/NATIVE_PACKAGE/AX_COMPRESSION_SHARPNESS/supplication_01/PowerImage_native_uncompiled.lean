import UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.AX_COMPRESSION_SHARPNESS.supplication_02.Degree

set_option autoImplicit false
noncomputable section

open Polynomial
open scoped BigOperators

namespace UniversalPrimeMonsterTheorem

/-- Prepared AX07 monomial-image discharge using AX04 for the lower bound,
and the root count of X^m-1 for the upper bound. The dependency is acyclic:
AX04 does not use AX07. -/
theorem powerImageWitness_native_candidate
    (q : ℕ) [Fact q.Prime] (hpoly : PolynomialBound q) :
    PowerImageWitness q := by
  classical
  intro m d hm hd hmd
  let P : (ZMod q)[X] := (X : (ZMod q)[X]) ^ d
  let A : Finset (ZMod q) := Finset.univ.image (fun z : ZMod q => P.eval z)
  have h0 : (0 : ZMod q) ∈ A := by
    change (0 : ZMod q) ∈ Finset.univ.image (fun z : ZMod q => P.eval z)
    exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp [P, hd.ne']⟩
  have h1 : (1 : ZMod q) ∈ A := by
    change (1 : ZMod q) ∈ Finset.univ.image (fun z : ZMod q => P.eval z)
    exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by simp [P]⟩
  have h1erase : (1 : ZMod q) ∈ A.erase 0 :=
    Finset.mem_erase.mpr ⟨one_ne_zero, h1⟩
  have herase := Finset.card_erase_of_mem h0
  have hpos : 0 < (A.erase 0).card := Finset.card_pos.mpr ⟨1, h1erase⟩
  have hA : 2 ≤ A.card := by omega
  let Q : (ZMod q)[X] := (X : (ZMod q)[X]) ^ m - C 1
  have hQdeg : Q.natDegree = m := by
    change ((X : (ZMod q)[X]) ^ m - C (1 : ZMod q)).natDegree = m
    exact Polynomial.natDegree_X_pow_sub_C
  have hQnz : Q ≠ 0 := by
    intro hz
    rw [hz, Polynomial.natDegree_zero] at hQdeg
    omega
  have hsubset : (A.erase 0).val ⊆ Q.roots := by
    intro y hy
    have hy' : y ∈ A.erase 0 := Finset.mem_def.mpr hy
    have hyne : y ≠ 0 := (Finset.mem_erase.mp hy').1
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (show y ∈
      Finset.univ.image (fun z : ZMod q => P.eval z) from
        (Finset.mem_erase.mp hy').2)
    have hxpow : x ^ d = y := by simpa [P] using hx
    have hxne : x ≠ 0 := by
      intro hz
      apply hyne
      rw [← hxpow, hz, zero_pow hd.ne']
    have hyPow : y ^ m = 1 := by
      calc
        y ^ m = (x ^ d) ^ m := by rw [hxpow]
        _ = x ^ (d * m) := (pow_mul x d m).symm
        _ = x ^ (q - 1) := by rw [Nat.mul_comm d m, hmd]
        _ = 1 := ZMod.pow_card_sub_one_eq_one hxne
    apply (Polynomial.mem_roots hQnz).mpr
    change Q.eval y = 0
    simp [Q, hyPow]
  have hcardle : (A.erase 0).card ≤ m := by
    simpa only [hQdeg] using Polynomial.card_le_degree_of_subset_roots hsubset
  have hcard : imageCard q P = A.card := by
    simp only [imageCard, A]
  have hs : 2 ≤ imageCard q P := by rw [hcard]; exact hA
  have hdeg : P.natDegree = d := by simp [P]
  have hbound := hpoly P hs
  rw [← hmd, hdeg] at hbound
  have hlower : m ≤ imageCard q P - 1 :=
    cancel_positive_factor hd (by
      calc
        d * m = m * d := Nat.mul_comm _ _
        _ ≤ (imageCard q P - 1) * d := hbound
        _ = d * (imageCard q P - 1) := Nat.mul_comm _ _)
  change imageCard q P = m + 1
  omega

end UniversalPrimeMonsterTheorem
