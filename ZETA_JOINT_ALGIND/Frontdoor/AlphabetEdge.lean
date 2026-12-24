import Frontdoor.Definitions
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-!
# FRONTDOOR: finite exponent and alphabet edge

These are ordinary proof bodies for the fixed definitions. The concrete
cubic growth estimate `(j+3)^2 ≤ ratio b j / 2` is kept as an explicit
hypothesis where it is needed. No analytic or irrationality assumption occurs.

Static source candidate for Lean 4.33.0 and the pinned Mathlib foundation.
No Lean, Lake, or kernel execution was performed while preparing this file.
-/

namespace NumberTheory.Frontdoor

@[simp] theorem exponent_zero : exponent 0 = 2 := by
  norm_num [exponent]

@[simp] theorem exponent_one : exponent 1 = 0 := by
  norm_num [exponent]

theorem exponent_nonneg (s : ℝ) (hs : 0 ≤ s) (ht : s ≤ 1) :
    0 ≤ exponent s := by
  unfold exponent
  exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr ht)) (by linarith)

theorem exponent_le_two (s : ℝ) (hs : 0 ≤ s) : exponent s ≤ 2 := by
  unfold exponent
  have hd : 0 < 1 + 2 * s := by linarith
  apply (div_le_iff₀ hd).2
  nlinarith

theorem exponent_pos (s : ℝ) (hs : 0 ≤ s) (ht : s < 1) :
    0 < exponent s := by
  unfold exponent
  exact div_pos (mul_pos (by norm_num) (sub_pos.mpr ht)) (by linarith)

theorem exponent_lt_two (s : ℝ) (hs : 0 < s) : exponent s < 2 := by
  unfold exponent
  have hd : 0 < 1 + 2 * s := by linarith
  apply (div_lt_iff₀ hd).2
  nlinarith

theorem exponent_antitone (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    exponent t ≤ exponent s := by
  have ht : 0 ≤ t := hs.trans hst
  have hds : 0 < 1 + 2 * s := by linarith
  have hdt : 0 < 1 + 2 * t := by linarith
  unfold exponent
  apply (div_le_div_iff₀ hdt hds).2
  nlinarith

theorem weight_le_half_ratio (b : ℕ) (s : ℝ) (j : ℕ) :
    weight b s j ≤ ratio b j / 2 := by
  exact min_le_left _ _

theorem cutoff_le_weight (b : ℕ) (s : ℝ) (j : ℕ)
    (hcut : (j + 3)^2 ≤ ratio b j / 2) :
    (j + 3)^2 ≤ weight b s j := by
  exact le_min hcut (le_max_left _ _)

theorem weight_pos_of_cutoff (b : ℕ) (s : ℝ) (j : ℕ)
    (hcut : (j + 3)^2 ≤ ratio b j / 2) :
    0 < weight b s j := by
  have hp : 0 < (j + 3)^2 := by positivity
  exact hp.trans_le (cutoff_le_weight b s j hcut)

theorem weight_ge_four_of_cutoff (b : ℕ) (s : ℝ) (j : ℕ)
    (hcut : (j + 3)^2 ≤ ratio b j / 2) :
    4 ≤ weight b s j := by
  have hthree : 3 ≤ j + 3 := by omega
  have hsquare : 3 * 3 ≤ (j + 3) * (j + 3) :=
    Nat.mul_le_mul hthree hthree
  have hfour : 4 ≤ (j + 3)^2 := by
    simpa only [pow_two] using (by decide : (4 : ℕ) ≤ 3 * 3).trans hsquare
  exact hfour.trans (cutoff_le_weight b s j hcut)

theorem weights_unbounded_of_cutoff (b : ℕ) (s : ℝ)
    (hcut : ∀ j : ℕ, (j + 3)^2 ≤ ratio b j / 2) :
    ∀ K : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → K ≤ weight b s n := by
  intro K
  refine ⟨K, ?_⟩
  intro n hKn
  have hn : n ≤ n + 3 := by omega
  have hpower : n + 3 ≤ (n + 3)^2 := by
    calc
      n + 3 = (n + 3) * 1 := by simp
      _ ≤ (n + 3) * (n + 3) :=
        Nat.mul_le_mul_left _ (by omega : 1 ≤ n + 3)
      _ = (n + 3)^2 := by rw [pow_two]
  exact hKn.trans (hn.trans (hpower.trans (cutoff_le_weight b s n (hcut n))))

theorem twice_weight_le_ratio (b : ℕ) (s : ℝ) (j : ℕ) :
    2 * weight b s j ≤ ratio b j := by
  have h := (Nat.le_div_iff_mul_le (by decide : 0 < (2 : ℕ))).1
    (weight_le_half_ratio b s j)
  simpa only [Nat.mul_comm] using h

theorem alphabet_ge_two_of_admittedBounds (b : ℕ) (s : ℝ) (j : ℕ)
    (hw : 0 < weight b s j)
    (hr : 2 * weight b s j ≤ ratio b j) :
    2 ≤ alphabet b s j := by
  exact (Nat.le_div_iff_mul_le hw).2 hr

theorem alphabet_ge_two_of_cutoff (b : ℕ) (s : ℝ) (j : ℕ)
    (hcut : (j + 3)^2 ≤ ratio b j / 2) :
    2 ≤ alphabet b s j := by
  exact alphabet_ge_two_of_admittedBounds b s j
    (weight_pos_of_cutoff b s j hcut) (twice_weight_le_ratio b s j)

theorem weight_antitone_parameter (b : ℕ) (s t : ℝ) (j : ℕ)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    weight b t j ≤ weight b s j := by
  have hqN : 1 ≤ denom b j := by
    unfold denom
    omega
  have hq : (1 : ℝ) ≤ (denom b j : ℝ) := by exact_mod_cast hqN
  have hp : (denom b j : ℝ) ^ exponent t ≤ (denom b j : ℝ) ^ exponent s :=
    Real.rpow_le_rpow_of_exponent_le hq (exponent_antitone s t hs hst)
  exact min_le_min le_rfl (max_le_max le_rfl (Nat.ceil_mono hp))

theorem alphabet_mono_parameter (b : ℕ) (s t : ℝ) (j : ℕ)
    (hs : 0 ≤ s) (hst : s ≤ t)
    (hcut : (j + 3)^2 ≤ ratio b j / 2) :
    alphabet b s j ≤ alphabet b t j := by
  have hwt : 0 < weight b t j := weight_pos_of_cutoff b t j hcut
  have hw : weight b t j ≤ weight b s j :=
    weight_antitone_parameter b s t j hs hst
  apply (Nat.le_div_iff_mul_le hwt).2
  calc
    alphabet b s j * weight b t j ≤ alphabet b s j * weight b s j :=
      Nat.mul_le_mul_left _ hw
    _ ≤ ratio b j := Nat.div_mul_le_self _ _

theorem weight_one_of_cutoff (b j : ℕ)
    (hcut : (j + 3)^2 ≤ ratio b j / 2) :
    weight b 1 j = (j + 3)^2 := by
  have hone : 1 ≤ (j + 3)^2 := by
    have hp : 0 < (j + 3)^2 := by positivity
    omega
  unfold weight
  rw [exponent_one, Real.rpow_zero, Nat.ceil_one,
    max_eq_left hone, min_eq_right hcut]

theorem alphabet_one_of_cutoff (b j : ℕ)
    (hcut : (j + 3)^2 ≤ ratio b j / 2) :
    alphabet b 1 j = ratio b j / (j + 3)^2 := by
  unfold alphabet
  rw [weight_one_of_cutoff b j hcut]

/-- At parameter zero, the ceiling term forces the upper clipping branch. -/
theorem weight_zero (b j : ℕ) : weight b 0 j = ratio b j / 2 := by
  have hceil : Nat.ceil ((denom b j : ℝ) ^ exponent 0) = (denom b j)^2 := by
    rw [exponent_zero, Real.rpow_two, ← Nat.cast_pow, Nat.ceil_natCast]
  have hrq : ratio b j ≤ (denom b j)^2 := by
    let a : ℕ := b ^ (3 ^ (j + 1))
    have hm : a * (a - 1) ≤ a * a :=
      Nat.mul_le_mul_left a (Nat.sub_le a 1)
    change a * (a - 1) + 1 ≤ (a + 1)^2
    nlinarith
  have hh : ratio b j / 2 ≤ ratio b j := by omega
  unfold weight
  rw [hceil]
  exact min_eq_left (hh.trans (hrq.trans (le_max_right _ _)))

theorem alphabet_zero_of_ratio_ge_four (b j : ℕ)
    (hr : 4 ≤ ratio b j) : alphabet b 0 j = 2 := by
  unfold alphabet
  rw [weight_zero]
  have hp : 0 < ratio b j / 2 := by omega
  have hlo : 2 * (ratio b j / 2) ≤ ratio b j := by omega
  have hhi : ratio b j < 3 * (ratio b j / 2) := by omega
  have hge : 2 ≤ ratio b j / (ratio b j / 2) :=
    (Nat.le_div_iff_mul_le hp).2 hlo
  have hlt : ratio b j / (ratio b j / 2) < 3 :=
    (Nat.div_lt_iff_lt_mul hp).2 hhi
  omega

theorem alphabet_zero_of_cutoff (b j : ℕ)
    (hcut : (j + 3)^2 ≤ ratio b j / 2) : alphabet b 0 j = 2 := by
  have hw : 4 ≤ weight b 0 j := weight_ge_four_of_cutoff b 0 j hcut
  have hh : weight b 0 j ≤ ratio b j / 2 := weight_le_half_ratio b 0 j
  apply alphabet_zero_of_ratio_ge_four b j
  omega

end NumberTheory.Frontdoor
