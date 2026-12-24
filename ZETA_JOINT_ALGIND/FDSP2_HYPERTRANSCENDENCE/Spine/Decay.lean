import Frontdoor.VariableTailEdge
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Decay of the shifted FRONTDOOR coefficients

A geometric majorant survives multiplication by any fixed Gaussian growth
factor. Consequently no eventual forward recurrence with merely exponential
loss can hold, even when the size of the forward jump is unrestricted.
-/

noncomputable section

open Filter NumberTheory.Frontdoor
open scoped Topology

namespace NumberTheory.FrontdoorSpecialisation2.Hyper

def coeff (b : ℕ) (c : ℕ → ℕ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => variableTerm b c j

variable {b : ℕ} {σ : ℝ} {c : ℕ → ℕ}

@[simp] theorem coeff_zero (b : ℕ) (c : ℕ → ℕ) : coeff b c 0 = 1 := rfl

theorem coeff_pos (hc : Admissible b σ c) (n : ℕ) : 0 < coeff b c n := by
  cases n with
  | zero => exact zero_lt_one
  | succ j => exact variableTerm_pos b σ c hc j

private theorem cube_bound (n : ℕ) : (n + 3) ^ 3 ≤ 3 ^ (n + 3) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show n.succ + 3 = n + 3 + 1 by omega, pow_succ (3 : ℕ) (n + 3)]
    calc
      (n + 3 + 1) ^ 3 ≤ (n + 3) ^ 3 * 3 := by
        nlinarith only [Nat.zero_le n, Nat.zero_le (n ^ 2), Nat.zero_le (n ^ 3)]
      _ ≤ _ := Nat.mul_le_mul_right 3 ih

private theorem le_square (n : ℕ) : n ≤ n ^ 2 := by
  cases n with
  | zero => norm_num
  | succ n =>
    rw [sq]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos n)

private theorem exponent_bound (k n : ℕ) (hn : k + 4 ≤ n) :
    k * n ^ 2 + n ≤ 3 ^ n := by
  have hn3 : 3 ≤ n := by omega
  calc
    k * n ^ 2 + n ≤ k * n ^ 2 + n ^ 2 := Nat.add_le_add le_rfl (le_square n)
    _ = (k + 1) * n ^ 2 := by ring
    _ ≤ n * n ^ 2 := Nat.mul_le_mul_right _ (by omega)
    _ = n ^ 3 := by ring
    _ ≤ 3 ^ n := by simpa only [Nat.sub_add_cancel hn3] using cube_bound (n - 3)

theorem coeff_geometric (hb : 2 ≤ b) (hc : Admissible b σ c) (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, coeff b c n * C ^ (n ^ 2) ≤ (1 / 2 : ℝ) ^ n := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  refine eventually_atTop.2 ⟨k + 4, ?_⟩
  intro n hn
  have hpow : C ^ (n ^ 2) * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (3 ^ n : ℕ) := by
    calc
      C ^ (n ^ 2) * (2 : ℝ) ^ n ≤ ((2 : ℝ) ^ k) ^ (n ^ 2) * (2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC hk.le _) (by positivity)
      _ = (2 : ℝ) ^ (k * n ^ 2 + n) := by rw [pow_add, pow_mul]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (exponent_bound k n hn)
  cases n with
  | zero => omega
  | succ j =>
    have hd : (2 : ℝ) ^ (3 ^ (j + 1) : ℕ) ≤ (denom b j : ℝ) := by
      have hdNat : (2 : ℕ) ^ (3 ^ (j + 1) : ℕ) ≤ denom b j :=
        (Nat.pow_le_pow_left hb _).trans (Nat.le_succ _)
      exact_mod_cast hdNat
    have hdpos := denom_cast_positive b j
    rw [div_pow, one_pow, le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ j.succ), mul_assoc]
    calc
      _ ≤ (1 / (denom b j : ℝ)) * (C ^ (j.succ ^ 2) * (2 : ℝ) ^ j.succ) :=
        mul_le_mul_of_nonneg_right (variableTerm_le_inv_denom b σ c hc j) (by positivity)
      _ ≤ (1 / (denom b j : ℝ)) * (denom b j : ℝ) :=
        mul_le_mul_of_nonneg_left (hpow.trans hd) (by positivity)
      _ = 1 := div_mul_cancel₀ _ hdpos.ne'

theorem coeff_gaussian_summable (hb : 2 ≤ b) (hc : Admissible b σ c)
    (C : ℝ) (hC : 0 ≤ C) :
    Summable (fun n : ℕ => coeff b c n * C ^ (n ^ 2)) := by
  have hg : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine hg.of_norm_bounded_eventually_nat ?_
  refine (coeff_geometric hb hc C hC).mono ?_
  intro n hn
  change ‖coeff b c n * C ^ (n ^ 2)‖ ≤ (1 / 2 : ℝ) ^ n
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (coeff_pos hc n).le (pow_nonneg hC _))]
  exact hn

theorem coeff_superGaussian (hb : 2 ≤ b) (hc : Admissible b σ c)
    (C : ℝ) (hC : 1 < C) :
    Tendsto (fun n : ℕ => coeff b c n * C ^ (n ^ 2)) atTop (𝓝 0) :=
  (coeff_gaussian_summable hb hc C (zero_le_one.trans hC.le)).tendsto_atTop_zero

theorem coeff_summable (hb : 2 ≤ b) (hc : Admissible b σ c) (r : ℝ) (hr : 0 ≤ r) :
    Summable (fun n : ℕ => coeff b c n * r ^ n) := by
  have hR : 1 ≤ r + 1 := by linarith
  refine (coeff_gaussian_summable hb hc (r + 1) (zero_le_one.trans hR)).of_norm_bounded ?_
  intro n
  change ‖coeff b c n * r ^ n‖ ≤ coeff b c n * (r + 1) ^ (n ^ 2)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (coeff_pos hc n).le (pow_nonneg hr _))]
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ hr (show r ≤ r + 1 by linarith) n).trans
      (pow_le_pow_right₀ hR (le_square n))) (coeff_pos hc n).le

/-- Only positivity and one weighted limit are needed to rule out the recurrence. -/
theorem no_forward_recurrence {a : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (C : ℝ) (hC : 1 < C)
    (hlim : Tendsto (fun n : ℕ => a n * C ^ (n ^ 2)) atTop (𝓝 0)) :
    ¬ ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, n < m ∧ a n ≤ a m * C ^ n := by
  intro hrec
  obtain ⟨N, hN⟩ := eventually_atTop.1 hrec
  let f : ℕ → ℝ := fun n => a n * C ^ (n ^ 2)
  have hCpos : 0 < C := zero_lt_one.trans hC
  have hstep : ∀ n : ℕ, N ≤ n → ∃ m : ℕ, n < m ∧ f n ≤ f m := by
    intro n hn
    obtain ⟨m, hm, hl⟩ := hN n hn
    have hsq : n + n ^ 2 ≤ m ^ 2 := by
      have ht : n + 1 ≤ m := hm
      nlinarith [Nat.pow_le_pow_left ht 2]
    refine ⟨m, hm, ?_⟩
    calc
      f n ≤ (a m * C ^ n) * C ^ (n ^ 2) :=
        mul_le_mul_of_nonneg_right hl (pow_nonneg hCpos.le _)
      _ = a m * C ^ (n + n ^ 2) := by rw [pow_add, mul_assoc]
      _ ≤ f m := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hC.le hsq) (ha m).le
  have hex : ∀ k : ℕ, ∃ m : ℕ, N + k ≤ m ∧ f N ≤ f m := by
    intro k
    induction k with
    | zero => exact ⟨N, by omega, le_rfl⟩
    | succ k ih =>
      obtain ⟨n, hn, hle⟩ := ih
      obtain ⟨m, hm, hf⟩ := hstep n (by omega)
      exact ⟨m, by omega, hle.trans hf⟩
  have hpos : 0 < f N := mul_pos (ha N) (pow_pos hCpos _)
  have hsmall : ∀ᶠ n : ℕ in atTop, f n < f N := hlim.eventually (gt_mem_nhds hpos)
  obtain ⟨k, hk⟩ := eventually_atTop.1 hsmall
  obtain ⟨m, hm, hf⟩ := hex k
  exact (not_lt_of_ge hf) (hk m (by omega))

theorem coeff_no_recurrence (hb : 2 ≤ b) (hc : Admissible b σ c)
    (C : ℝ) (hC : 1 < C) :
    ¬ ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, n < m ∧ coeff b c n ≤ coeff b c m * C ^ n :=
  no_forward_recurrence (coeff_pos hc) C hC (coeff_superGaussian hb hc C hC)

theorem coeff_tail_strict (hb : 2 ≤ b) (hc : Admissible b σ c)
    (C : ℝ) (hC : 1 < C) :
    ∃ᶠ n : ℕ in atTop, ∀ m : ℕ, n < m → coeff b c m * C ^ n < coeff b c n := by
  have hf := Filter.not_eventually.1 (coeff_no_recurrence hb hc C hC)
  exact hf.mono fun n hn m hnm => lt_of_not_ge (fun h => hn ⟨m, hnm, h⟩)

end NumberTheory.FrontdoorSpecialisation2.Hyper

end
