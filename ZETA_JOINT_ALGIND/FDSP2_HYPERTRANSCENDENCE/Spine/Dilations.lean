import FDSP2_HYPERTRANSCENDENCE.Spine.Labels
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential bounds for a single grouped lag

The largest dilation dominates every smaller positive dilation. Among the
terms with that dilation, the largest derivative order gives the unique
leading term. Normalization by its power and exponential leaves a nonzero
limit, even for complex coefficients.
-/

noncomputable section

open Filter Topology
open scoped BigOperators

namespace NumberTheory.FrontdoorSpecialisation2.Hyper

private def profile (t : ℝ) (l n : ℕ) : ℝ := (n : ℝ) ^ l * t ^ n

private theorem profile_pos {t : ℝ} (ht : 0 < t) (l : ℕ) {n : ℕ} (hn : 0 < n) :
    0 < profile t l n := by
  unfold profile
  positivity

private theorem desc_ratio_limit (l : ℕ) :
    Tendsto (fun n : ℕ => (n.descFactorial l : ℝ) / (n : ℝ) ^ l) atTop (𝓝 1) := by
  induction l with
  | zero =>
    simp only [Nat.descFactorial_zero, Nat.cast_one, pow_zero, div_one]
    exact tendsto_const_nhds
  | succ l ih =>
    have hq : Tendsto (fun n : ℕ => 1 - (l : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_const_div_atTop_nhds_zero_nat (l : ℝ))
    have hm := hq.mul ih
    rw [one_mul] at hm
    refine hm.congr' ?_
    filter_upwards [eventually_ge_atTop (l + 1)] with n hn
    have hn0 : 0 < n := by omega
    have hnR : (n : ℝ) ≠ 0 := by positivity
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (show l ≤ n by omega), pow_succ]
    field_simp <;> ring

private theorem profile_ratio_zero {t T : ℝ} (ht : 0 < t) (hT : 0 < T) (l L : ℕ)
    (h : t < T ∨ (t = T ∧ l < L)) :
    Tendsto (fun n : ℕ => profile t l n / profile T L n) atTop (𝓝 0) := by
  rcases h with hlt | ⟨heq, hlt⟩
  · have hg := tendsto_pow_const_mul_const_pow_of_lt_one l
      (div_pos ht hT).le ((div_lt_one hT).mpr hlt)
    have hi : Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) ^ L) atTop (𝓝 ((0 : ℝ) ^ L)) :=
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).pow L
    have hm := hg.mul hi
    rw [zero_mul] at hm
    refine hm.congr fun n => ?_
    rw [div_pow, inv_pow]
    simp only [profile, div_eq_mul_inv, mul_inv_rev]
    ring
  · subst t
    have hi := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).pow (L - l)
    rw [zero_pow (Nat.sub_pos_of_lt hlt).ne'] at hi
    refine hi.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : 0 < n := hn
    have hnR : (n : ℝ) ≠ 0 := by positivity
    have hp : (n : ℝ) ^ L = (n : ℝ) ^ l * (n : ℝ) ^ (L - l) := by
      rw [← pow_add, Nat.add_sub_of_le hlt.le]
    unfold profile
    rw [hp, inv_pow]
    field_simp <;> ring

private def realFactor (j : Jet) (n : ℕ) : ℝ :=
  (n.descFactorial j.l : ℝ) * j.t ^ (n - j.l)

private theorem realFactor_cast (j : Jet) (n : ℕ) :
    (realFactor j n : ℂ) = jetFactor j n := by
  simp [realFactor, jetFactor]

private theorem jet_ratio_self (j : Jet) :
    Tendsto (fun n : ℕ => jetFactor j n / (profile j.t j.l n : ℂ))
      atTop (𝓝 (((j.t ^ j.l)⁻¹ : ℝ) : ℂ)) := by
  have hr : Tendsto (fun n : ℕ => realFactor j n / profile j.t j.l n)
      atTop (𝓝 ((j.t ^ j.l)⁻¹)) := by
    have hm := (desc_ratio_limit j.l).mul_const ((j.t ^ j.l)⁻¹)
    rw [one_mul] at hm
    refine hm.congr' ?_
    filter_upwards [eventually_ge_atTop (j.l + 1)] with n hn
    have hn0 : 0 < n := by omega
    have hnR : (n : ℝ) ≠ 0 := by positivity
    have ht := j.ht
    have hp : j.t ^ n = j.t ^ (n - j.l) * j.t ^ j.l := by
      rw [← pow_add, Nat.sub_add_cancel (show j.l ≤ n by omega)]
    unfold realFactor profile
    rw [hp]
    field_simp <;> ring
  simpa only [Complex.ofReal_div, realFactor_cast] using hr.ofReal

private theorem jet_ratio_small (j k : Jet)
    (h : j.t < k.t ∨ (j.t = k.t ∧ j.l < k.l)) :
    Tendsto (fun n : ℕ => jetFactor j n / (profile k.t k.l n : ℂ))
      atTop (𝓝 0) := by
  have hs := (profile_ratio_zero j.ht k.ht j.l k.l h).ofReal
  have hm := (jet_ratio_self j).mul hs
  rw [Complex.ofReal_zero, mul_zero] at hm
  refine hm.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hne : (profile j.t j.l n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (profile_pos j.ht j.l hn).ne'
  rw [Complex.ofReal_div, div_mul_div_cancel₀ hne]

private theorem leading_jet (S : Finset Jet) (hS : S.Nonempty)
    (hi : Set.InjOn (fun j : Jet => (j.t, j.l)) (↑S : Set Jet)) :
    ∃ k ∈ S, ∀ j ∈ S, j ≠ k → j.t < k.t ∨ (j.t = k.t ∧ j.l < k.l) := by
  classical
  obtain ⟨u, hu, hmax⟩ := S.exists_max_image Jet.t hS
  let T := S.filter fun j => j.t = u.t
  have huT : u ∈ T := Finset.mem_filter.mpr ⟨hu, rfl⟩
  obtain ⟨k, hk, hdeg⟩ := T.exists_max_image Jet.l ⟨u, huT⟩
  obtain ⟨hkS, hkt⟩ := Finset.mem_filter.mp hk
  refine ⟨k, hkS, ?_⟩
  intro j hj hjk
  rcases lt_or_eq_of_le (hmax j hj) with hlt | he
  · exact Or.inl (hlt.trans_eq hkt.symm)
  · have hjT : j ∈ T := Finset.mem_filter.mpr ⟨hj, he⟩
    have heq : j.t = k.t := he.trans hkt.symm
    refine Or.inr ⟨heq, lt_of_le_of_ne (hdeg j hjT) ?_⟩
    intro hel
    exact hjk (hi hj hkS (Prod.ext heq hel))

private theorem sum_profile_limit (S : Finset Jet) (hS : S.Nonempty)
    (a : Jet → ℂ) (ha : ∀ j ∈ S, a j ≠ 0)
    (hi : Set.InjOn (fun j : Jet => (j.t, j.l)) (↑S : Set Jet)) :
    ∃ k : Jet, ∃ z : ℂ, z ≠ 0 ∧ Tendsto
      (fun n : ℕ => (∑ j ∈ S, a j * jetFactor j n) / (profile k.t k.l n : ℂ))
      atTop (𝓝 z) := by
  classical
  obtain ⟨k, hk, hlead⟩ := leading_jet S hS hi
  let z : ℂ := a k * (((k.t ^ k.l)⁻¹ : ℝ) : ℂ)
  have hz : z ≠ 0 := mul_ne_zero (ha k hk)
    (Complex.ofReal_ne_zero.mpr (inv_pos.mpr (pow_pos k.ht k.l)).ne')
  refine ⟨k, z, hz, ?_⟩
  have hlim : Tendsto (fun n : ℕ => ∑ j ∈ S,
      a j * (jetFactor j n / (profile k.t k.l n : ℂ)))
      atTop (𝓝 (∑ j ∈ S, if j = k then z else 0)) := by
    refine tendsto_finsetSum
      (f := fun j n => a j * (jetFactor j n / (profile k.t k.l n : ℂ)))
      (a := fun j => if j = k then z else 0) S fun j hj => ?_
    by_cases hjk : j = k
    · subst j
      rw [if_pos rfl]
      exact (jet_ratio_self k).const_mul (a k)
    · rw [if_neg hjk]
      simpa only [mul_zero] using (jet_ratio_small j k (hlead j hj hjk)).const_mul (a j)
  have hsum : (∑ j ∈ S, if j = k then z else 0) = z := by simp [hk]
  rw [hsum] at hlim
  refine hlim.congr fun n => ?_
  simp only [div_eq_mul_inv, Finset.sum_mul, mul_assoc]

private theorem profile_bounds (F : ℕ → ℂ) (k : Jet) (z : ℂ) (hz : z ≠ 0)
    (hlim : Tendsto (fun n : ℕ => F n / (profile k.t k.l n : ℂ)) atTop (𝓝 z)) :
    ∃ C : ℝ, 1 < C ∧ ∀ᶠ n : ℕ in atTop, (C ^ n)⁻¹ ≤ ‖F n‖ ∧ ‖F n‖ ≤ C ^ n := by
  let C := k.t + k.t⁻¹ + 1
  have ht := k.ht
  have hti := inv_pos.mpr ht
  have hC : 1 < C := by unfold C; linarith
  have hCpos := zero_lt_one.trans hC
  have htC : k.t < C := by unfold C; linarith
  have htiC : k.t⁻¹ < C := by unfold C; linarith
  have hlo : Tendsto (fun n : ℕ => (C ^ n)⁻¹ / profile k.t k.l n) atTop (𝓝 0) := by
    simpa only [profile, pow_zero, one_mul, inv_pow] using
      profile_ratio_zero (inv_pos.mpr hCpos) ht 0 k.l (Or.inl (inv_lt_of_inv_lt₀ ht htiC))
  have hhi : Tendsto (fun n : ℕ => profile k.t k.l n / C ^ n) atTop (𝓝 0) := by
    simpa only [profile, pow_zero, one_mul] using
      profile_ratio_zero ht hCpos k.l 0 (Or.inl htC)
  have hnrm : Tendsto (fun n : ℕ => ‖F n‖ / profile k.t k.l n) atTop (𝓝 ‖z‖) := by
    refine hlim.norm.congr fun n => ?_
    have hp : 0 ≤ profile k.t k.l n := by unfold profile; positivity
    rw [norm_div, Complex.norm_of_nonneg hp]
  have hup := hnrm.mul hhi
  rw [mul_zero] at hup
  have hhalf : 0 < ‖z‖ / 2 := half_pos (norm_pos_iff.mpr hz)
  have hhalf' : ‖z‖ / 2 < ‖z‖ := half_lt_self (norm_pos_iff.mpr hz)
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hlo.eventually (gt_mem_nhds hhalf),
    hnrm.eventually (lt_mem_nhds hhalf'), hup.eventually (gt_mem_nhds zero_lt_one)]
    with n hn hl hm hu
  have hp := profile_pos ht k.l hn
  have hlow : (C ^ n)⁻¹ < ‖F n‖ := (div_lt_div_iff_of_pos_right hp).mp (hl.trans hm)
  rw [div_mul_div_cancel₀ hp.ne', div_lt_one (pow_pos hCpos n)] at hu
  exact ⟨hlow.le, hu.le⟩

/-- Uniform two-sided exponential bounds after an arbitrary fixed index shift. -/
theorem dilation_bounds (S : Finset Jet) (hS : S.Nonempty)
    (a : Jet → ℂ) (ha : ∀ j ∈ S, a j ≠ 0)
    (hi : Set.InjOn (fun j : Jet => (j.t, j.l)) (↑S : Set Jet)) (d : ℕ) :
    ∃ C : ℝ, 1 < C ∧ ∀ᶠ n : ℕ in atTop,
      (C ^ n)⁻¹ ≤ ‖∑ j ∈ S, a j * jetFactor j (n + d)‖ ∧
        ‖∑ j ∈ S, a j * jetFactor j (n + d)‖ ≤ C ^ n := by
  obtain ⟨k, z, hz, hlim⟩ := sum_profile_limit S hS a ha hi
  obtain ⟨C, hC, hb⟩ :=
    profile_bounds (fun n => ∑ j ∈ S, a j * jetFactor j n) k z hz hlim
  obtain ⟨N, hN⟩ := eventually_atTop.1 hb
  refine ⟨C ^ 2, one_lt_pow₀ hC (by decide : (2 : ℕ) ≠ 0), ?_⟩
  refine eventually_atTop.2 ⟨N + d, ?_⟩
  intro n hn
  obtain ⟨hl, hu⟩ := hN (n + d) (by omega)
  have hcmp : C ^ (n + d) ≤ (C ^ 2) ^ n := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hC.le (by omega)
  have hinv : ((C ^ 2) ^ n)⁻¹ ≤ (C ^ (n + d))⁻¹ := by
    simpa only [one_div] using
      one_div_le_one_div_of_le (pow_pos (zero_lt_one.trans hC) _) hcmp
  exact ⟨hinv.trans hl, hu.trans hcmp⟩

end NumberTheory.FrontdoorSpecialisation2.Hyper

end
