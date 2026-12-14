import UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.AX_FIBRE_INDICATOR.SUB_PACKAGE_MAIN

set_option autoImplicit false
noncomputable section

open Polynomial
open scoped BigOperators

namespace UniversalPrimeMonsterTheorem

/-- Prepared AX03 discharge: an unnormalized indicator of a nonempty proper
fibre. No division, primitive roots, or assumed compression inequality. -/
theorem fibreIndicatorWitness_native_candidate
    (q : ℕ) [Fact q.Prime] : FibreIndicatorWitness q := by
  classical
  intro F hF
  let A : Finset (ZMod q) := Finset.univ.image (fun z : ZMod q => F.eval z)
  have hA : 2 ≤ A.card := by simpa only [A, imageCard] using hF
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (show a ∈
    Finset.univ.image (fun z : ZMod q => F.eval z) from ha)
  have hAerase : 0 < (A.erase a).card := by
    rw [Finset.card_erase_of_mem ha]
    omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp hAerase
  have hba : b ≠ a := (Finset.mem_erase.mp hb).1
  obtain ⟨y, _, hy⟩ := Finset.mem_image.mp (show b ∈
    Finset.univ.image (fun z : ZMod q => F.eval z) from
      (Finset.mem_erase.mp hb).2)
  let B : Finset (ZMod q) := fibre q F a
  have hxB : x ∈ B := by simp [B, fibre, hx]
  have hyB : y ∉ B := by simpa [B, fibre, hy] using hba
  have hBpos : 0 < B.card := Finset.card_pos.mpr ⟨x, hxB⟩
  have hsub : B ⊆ (Finset.univ : Finset (ZMod q)).erase y := by
    intro z hz
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro heq
    subst z
    exact hyB hz
  have hq : q.Prime := Fact.out
  have hq2 := hq.two_le
  have hBlt : B.card < q := by
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ y),
      Finset.card_univ, ZMod.card] at hle
    omega
  have hBcast : (B.card : ZMod q) ≠ 0 := by
    intro hz
    exact (not_le_of_gt hBlt)
      (Nat.le_of_dvd hBpos ((ZMod.natCast_eq_zero_iff B.card q).mp hz))
  let G : (ZMod q)[X] := ∏ z ∈ A.erase a, (F - C z)
  let c : ZMod q := ∏ z ∈ A.erase a, (a - z)
  have hc : c ≠ 0 := by
    dsimp [c]
    apply Finset.prod_ne_zero_iff.mpr
    intro z hz
    exact sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hz).1)
  have hposEval : ∀ z ∈ B, G.eval z = c := by
    intro z hz
    have he : F.eval z = a := by simpa [B, fibre] using hz
    simp only [G, c, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_C, he]
  have hzeroEval : ∀ z : ZMod q, z ∉ B → G.eval z = 0 := by
    intro z hz
    have hne : F.eval z ≠ a := by
      intro he
      exact hz (by simp [B, fibre, he])
    have hmem : F.eval z ∈ A.erase a := by
      apply Finset.mem_erase.mpr
      refine ⟨hne, ?_⟩
      change F.eval z ∈ Finset.univ.image (fun w : ZMod q => F.eval w)
      exact Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩
    simp only [G, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_C]
    exact Finset.prod_eq_zero hmem (sub_self _)
  have hfactors : ∀ z ∈ A.erase a, F - C z ≠ 0 := by
    intro z hz hzero
    have hEval := congrArg (fun H : (ZMod q)[X] => H.eval x) hzero
    have he : a - z = 0 := by
      simpa only [Polynomial.eval_sub, Polynomial.eval_C,
        Polynomial.eval_zero, hx] using hEval
    exact (Finset.mem_erase.mp hz).1 (sub_eq_zero.mp he).symm
  have hGdeg : G.natDegree = (imageCard q F - 1) * F.natDegree := by
    calc
      G.natDegree = ∑ z ∈ A.erase a, (F - C z).natDegree := by
        dsimp [G]
        exact Polynomial.natDegree_prod (A.erase a) (fun z => F - C z) hfactors
      _ = (A.erase a).card * F.natDegree := by
        simp [Polynomial.natDegree_sub_C]
      _ = (imageCard q F - 1) * F.natDegree := by
        simp only [Finset.card_erase_of_mem ha, A, imageCard]
  have hsum : evalSum q G = (B.card : ZMod q) * c := by
    calc
      evalSum q G = ∑ z ∈ B, G.eval z := by
        unfold evalSum
        symm
        exact Finset.sum_subset (Finset.subset_univ B)
          (fun z _ hz => hzeroEval z hz)
      _ = ∑ _z ∈ B, c := Finset.sum_congr rfl hposEval
      _ = (B.card : ZMod q) * c := by simp [nsmul_eq_mul]
  exact ⟨G, hGdeg.le, by rw [hsum]; exact mul_ne_zero hBcast hc⟩

end UniversalPrimeMonsterTheorem
