import FDSP2_HYPERTRANSCENDENCE.Spine.Labels
import FDSP2_HYPERTRANSCENDENCE.Spine.Recurrence
import FDSP2_HYPERTRANSCENDENCE.Spine.Dilations
import Mathlib.Data.Finset.Sum
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Separating jet coefficients by Taylor index

Choose a point H in the progression of the given jet strictly to the right of
every shift. At H + 2n all ordinary rows disappear. Each contributing jet now
has Taylor index n + d for a fixed natural number d. The jets with a common d
give one multiplier of the shifted coefficient sequence.
-/

noncomputable section

open Filter NumberTheory.Frontdoor
open scoped Classical

namespace NumberTheory.FrontdoorSpecialisation2.Hyper

private theorem lag_real (z : ℂ) (k : ℕ) :
    (z + 2 * (k : ℂ)).re = z.re + 2 * (k : ℝ) := by
  simp [Complex.mul_re]

private theorem lag_add (i : Row) (n d : ℕ) :
    exponentAt i (n + d) = exponentAt i d + 2 * (n : ℂ) := by
  simp only [exponentAt, Nat.cast_add]
  ring

private theorem lag_match {i : Row} {n k : ℕ} {H : ℂ}
    (hi : (rowShift i).re < H.re) (he : exponentAt i k = H + 2 * (n : ℂ)) :
    n < k ∧ ∃ d : ℕ, exponentAt i d = H := by
  have hre := congrArg Complex.re he
  rw [exponentAt, lag_real, lag_real] at hre
  have hnk : n < k := by
    by_contra hn
    have hkn : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_of_not_gt hn)
    linarith only [hi, hre, hkn]
  refine ⟨hnk, k - n, ?_⟩
  have h : exponentAt i (k - n) + 2 * (n : ℂ) = H + 2 * (n : ℂ) := by
    rw [← lag_add, Nat.add_sub_of_le hnk.le, he]
  exact add_right_cancel h

private def jetLag (H : ℂ) (i : Jet) : ℕ :=
  if h : ∃ d : ℕ, exponentAt (.inl i) d = H then Classical.choose h else 0

private theorem jetLag_spec {H : ℂ} {i : Jet}
    (h : ∃ d : ℕ, exponentAt (.inl i) d = H) :
    exponentAt (.inl i) (jetLag H i) = H := by
  rw [jetLag, dif_pos h]
  exact Classical.choose_spec h

private theorem jet_at_lag (b : ℕ) (c : ℕ → ℕ) (r n : ℕ)
    {i : Jet} {d m : ℕ} {H : ℂ} (hd : exponentAt (.inl i) d = H) (hm : i.m = m) :
    atExponent b c r (H + 2 * (n : ℂ)) m (.inl i) =
      (coeff b c (n + d) : ℂ) * jetFactor i (n + d) := by
  have he : exponentAt (.inl i) (n + d) = H + 2 * (n : ℂ) := by rw [lag_add, hd]
  unfold atExponent
  rw [tsum_eq_single (n + d)]
  · rw [if_pos (And.intro he (show rowOrder (.inl i) = m from hm)), amplitude]
  · intro k hk
    apply if_neg
    intro h
    have heq : exponentAt (.inl i) k = exponentAt (.inl i) (n + d) :=
      h.1.trans he.symm
    unfold exponentAt at heq
    have hcast : (k : ℂ) = ((n + d : ℕ) : ℂ) :=
      mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (add_left_cancel heq)
    exact hk (Nat.cast_injective hcast)

private abbrev lagJets (S : Finset Row) (a : Row → ℂ) (m : ℕ) (H : ℂ) : Finset Jet :=
  S.toLeft.filter fun i =>
    a (.inl i) ≠ 0 ∧ i.m = m ∧ ∃ d : ℕ, exponentAt (.inl i) d = H

private theorem lag_sum {b : ℕ} {c : ℕ → ℕ} {S : Finset Row} {a : Row → ℂ}
    {H : ℂ} (hH : ∀ i ∈ S, (rowShift i).re < H.re) (r m n : ℕ)
    (hz : ∑ i ∈ S, a i * atExponent b c r (H + 2 * (n : ℂ)) m i = 0) :
    ∑ i ∈ lagJets S a m H, a (.inl i) *
      ((coeff b c (n + jetLag H i) : ℂ) * jetFactor i (n + jetLag H i)) = 0 := by
  let T := lagJets S a m H
  let F : Row → ℂ := fun i => a i * atExponent b c r (H + 2 * (n : ℂ)) m i
  calc
    _ = ∑ i ∈ T, F (.inl i) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hh := (Finset.mem_filter.mp hi).2
      unfold F
      rw [jet_at_lag b c r n (jetLag_spec hh.2.2) hh.2.1]
    _ = ∑ i ∈ T.image (Sum.inl : Jet → Row), F i := by
      symm
      exact Finset.sum_image (f := F) (g := (Sum.inl : Jet → Row)) Sum.inl_injective.injOn
    _ = ∑ i ∈ S, F i := by
      apply Finset.sum_subset
      · intro i hi
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hi
        exact Finset.mem_toLeft.mp (Finset.mem_filter.mp hu).1
      intro i hi hnot
      by_cases ha : a i = 0
      · simp only [F, ha, zero_mul]
      have hzero : ∀ k : ℕ,
          (if exponentAt i k = H + 2 * (n : ℂ) ∧ rowOrder i = m
           then amplitude b c r i k else 0) = 0 := by
        intro k
        by_cases h : exponentAt i k = H + 2 * (n : ℂ) ∧ rowOrder i = m
        · rw [if_pos h]
          obtain ⟨hk, hd⟩ := lag_match (hH i hi) h.1
          cases i with
          | inl u =>
            exfalso
            apply hnot
            have hu : u ∈ T := Finset.mem_filter.mpr
              ⟨Finset.mem_toLeft.mpr hi, ha, h.2, hd⟩
            exact Finset.mem_image_of_mem (Sum.inl : Jet → Row) hu
          | inr v =>
            have hpos : 0 < k := (Nat.zero_le n).trans_lt hk
            rw [amplitude, if_neg hpos.ne']
        · exact if_neg h
      simp only [F, atExponent, hzero, tsum_zero, mul_zero]
    _ = 0 := hz

private theorem jet_fields {i j : Jet} (hh : i.h = j.h) (hm : i.m = j.m)
    (hp : (i.t, i.l) = (j.t, j.l)) : i = j := by
  rcases i with ⟨x, t, ht, m, l⟩
  rcases j with ⟨y, u, hu, k, q⟩
  change x = y at hh
  change m = k at hm
  change (t, l) = (u, q) at hp
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
  subst y
  subst k
  rfl

private theorem uniform_lag_bounds (D : Finset ℕ) (hD : D.Nonempty) (B : ℕ → ℕ → ℂ)
    (hb : ∀ d ∈ D, ∃ C : ℝ, 1 < C ∧
      ∀ᶠ n : ℕ in atTop, (C ^ n)⁻¹ ≤ ‖B d n‖ ∧ ‖B d n‖ ≤ C ^ n) :
    ∃ C : ℝ, 1 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ d ∈ D,
      (C ^ n)⁻¹ ≤ ‖B d n‖ ∧ ‖B d n‖ ≤ C ^ n := by
  choose! C hC hB using hb
  obtain ⟨d₀, hd₀, hmax⟩ := D.exists_max_image C hD
  refine ⟨C d₀, hC d₀ hd₀, (eventually_all_finset D).mpr ?_⟩
  intro d hd
  filter_upwards [hB d hd] with n hn
  have hpos := zero_lt_one.trans (hC d hd)
  have hp := pow_le_pow_left₀ hpos.le (hmax d hd) n
  exact ⟨(inv_anti₀ (pow_pos hpos n) hp).trans hn.1, hn.2.trans hp⟩

private theorem lag_contradiction {b : ℕ} {σ : ℝ} {c : ℕ → ℕ}
    (hb : 2 ≤ b) (hc : Admissible b σ c) (T : Finset Jet) (ht : T.Nonempty)
    (f : Jet → ℂ) (hf : ∀ i ∈ T, f i ≠ 0) (d : Jet → ℕ)
    (hi : ∀ i ∈ T, ∀ j ∈ T, d i = d j → (i.t, i.l) = (j.t, j.l) → i = j)
    (hrel : ∀ n : ℕ, ∑ i ∈ T, f i *
      ((coeff b c (n + d i) : ℂ) * jetFactor i (n + d i)) = 0) : False := by
  let D := T.image d
  let W := fun k : ℕ => T.filter fun i => d i = k
  let B := fun k n : ℕ => ∑ i ∈ W k, f i * jetFactor i (n + k)
  have hD : D.Nonempty := ht.image d
  have hbounds : ∀ k ∈ D, ∃ C : ℝ, 1 < C ∧
      ∀ᶠ n : ℕ in atTop, (C ^ n)⁻¹ ≤ ‖B k n‖ ∧ ‖B k n‖ ≤ C ^ n := by
    intro k hk
    obtain ⟨i, hti, hdi⟩ := Finset.mem_image.mp hk
    have hw : (W k).Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hti, hdi⟩⟩
    refine dilation_bounds (W k) hw f (fun u hu => hf u (Finset.mem_filter.mp hu).1) ?_ k
    intro u hu v hv he
    obtain ⟨htu, hdu⟩ := Finset.mem_filter.mp hu
    obtain ⟨htv, hdv⟩ := Finset.mem_filter.mp hv
    exact hi u htu v htv (hdu.trans hdv.symm) he
  obtain ⟨C, hC, hB⟩ := uniform_lag_bounds D hD B hbounds
  apply no_shifted_relation hb hc D hD id (fun _ _ _ _ he => he) B C hC hB
  refine Eventually.of_forall fun n => ?_
  change ∑ k ∈ T.image d, (coeff b c (n + k) : ℂ) * B k n = 0
  refine Eq.trans ?_ (hrel n)
  refine Finset.sum_image' (s := T) (g := d)
    (f := fun k => (coeff b c (n + k) : ℂ) * B k n)
    (fun j => f j * ((coeff b c (n + d j) : ℂ) * jetFactor j (n + d j))) ?_
  intro i _
  unfold B
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [(Finset.mem_filter.mp hj).2]
  ring

/-- All jet coefficients in a finite relation vanishing by mode must vanish. -/
theorem jets_vanish {b : ℕ} {σ : ℝ} {c : ℕ → ℕ} (hb : 2 ≤ b)
    (hc : NumberTheory.Frontdoor.Admissible b σ c) {S : Finset Row} {a : Row → ℂ}
    {r : ℕ} (hm : ∀ z : ℂ, ∀ m : ℕ, ∑ i ∈ S, a i * atExponent b c r z m i = 0)
    (j : Jet) (hj : Sum.inl j ∈ S) : a (.inl j) = 0 := by
  by_contra hne
  obtain ⟨i₀, _, hmax⟩ := S.exists_max_image (fun i => (rowShift i).re) ⟨_, hj⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ((rowShift i₀).re - j.h.re)
  let H := exponentAt (.inl j) N
  have hH : ∀ i ∈ S, (rowShift i).re < H.re := by
    intro i hi
    refine (hmax i hi).trans_lt ?_
    change (rowShift i₀).re < (j.h + 2 * (N : ℂ)).re
    rw [lag_real]
    linarith only [hN, show 0 ≤ (N : ℝ) from Nat.cast_nonneg N]
  let T := lagJets S a j.m H
  have ht : T.Nonempty :=
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_toLeft.mpr hj, hne, rfl, N, rfl⟩⟩
  have hs (i : Jet) (hi : i ∈ T) :
      a (.inl i) ≠ 0 ∧ i.m = j.m ∧ i.h + 2 * (jetLag H i : ℂ) = H := by
    obtain ⟨_, ha, ho, hd⟩ := Finset.mem_filter.mp hi
    exact ⟨ha, ho, jetLag_spec hd⟩
  refine lag_contradiction hb hc T ht (fun i => a (.inl i))
    (fun i hi => (hs i hi).1) (jetLag H) ?_ ?_
  · intro i hi u hu hd hp
    have he := (hs i hi).2.2.trans (hs u hu).2.2.symm
    rw [hd] at he
    exact jet_fields (add_right_cancel he) ((hs i hi).2.1.trans (hs u hu).2.1.symm) hp
  · intro n
    exact lag_sum hH r j.m n (hm (H + 2 * (n : ℂ)) j.m)

end NumberTheory.FrontdoorSpecialisation2.Hyper

end
