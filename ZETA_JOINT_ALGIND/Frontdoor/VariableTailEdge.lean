import Frontdoor.PrefixEdge
import Frontdoor.GeometricGrowthEdge
import Frontdoor.WeightAdmissionEdge
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# FRONTDOOR: constructive tails for every admissible digit sequence

The alphabet inequality bounds each variable term by `1 / (w_n * q_n)`.
Relative denominator doubling and monotone weights then bound the shifted
tail by a geometric series. The resulting positive tail estimate applies
throughout the closed parameter interval, including both endpoints.

All statements refer to the fixed FRONTDOOR series and finite prefixes.
Neither project research axiom is imported or used. This is a source
candidate; a native work pass must be established separately.
-/

noncomputable section

open scoped BigOperators

namespace NumberTheory.Frontdoor

def variableTerm (b : ℕ) (c : ℕ → ℕ) (n : ℕ) : ℝ :=
  (c n : ℝ) / (denom b (n + 1) : ℝ)

def variableTail (b : ℕ) (c : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∑' k : ℕ, variableTerm b c (k + n)

theorem variableTerm_nonneg (b : ℕ) (c : ℕ → ℕ) (n : ℕ) :
    0 ≤ variableTerm b c n := by
  exact div_nonneg (Nat.cast_nonneg _) (denom_cast_positive b (n + 1)).le

theorem variableTerm_pos (b : ℕ) (s : ℝ) (c : ℕ → ℕ)
    (hc : Admissible b s c) (n : ℕ) : 0 < variableTerm b c n := by
  have hcN : 0 < c n := (by decide : (0 : ℕ) < 1).trans_le (hc n).1
  have hcR : (0 : ℝ) < (c n : ℝ) := by exact_mod_cast hcN
  exact div_pos hcR (denom_cast_positive b (n + 1))

theorem admissible_digit_mul_weight_le_ratio (b : ℕ) (s : ℝ)
    (c : ℕ → ℕ) (hc : Admissible b s c) (n : ℕ) :
    c n * weight b s n ≤ ratio b n := by
  calc
    c n * weight b s n ≤ alphabet b s n * weight b s n :=
      Nat.mul_le_mul (hc n).2 (le_refl _)
    _ ≤ ratio b n := Nat.div_mul_le_self _ _

/-- A summable majorant independent of the digit stream and parameter. -/
theorem variableTerm_le_inv_denom (b : ℕ) (s : ℝ) (c : ℕ → ℕ)
    (hc : Admissible b s c) (n : ℕ) :
    variableTerm b c n ≤ 1 / (denom b n : ℝ) := by
  have hcN : c n ≤ ratio b n := (hc n).2.trans (Nat.div_le_self _ _)
  have hcR : (c n : ℝ) ≤ (ratio b n : ℝ) := by exact_mod_cast hcN
  unfold variableTerm
  apply (div_le_div_iff₀ (denom_cast_positive b (n + 1))
    (denom_cast_positive b n)).2
  rw [denom_step_cast]
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right hcR (denom_cast_positive b n).le

theorem variable_series_summable (b : ℕ) (hb : 2 ≤ b) (s : ℝ)
    (c : ℕ → ℕ) (hc : Admissible b s c) : Summable (variableTerm b c) := by
  have hmajorant : Summable (fun n : ℕ => (denom b n : ℝ)⁻¹) := by
    simpa only [Real.rpow_neg_one] using
      summable_denom_rpow_neg b hb 1 (by norm_num)
  refine hmajorant.of_norm_bounded (fun n => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (variableTerm_nonneg b c n)]
  simpa only [one_div] using variableTerm_le_inv_denom b s c hc n

/-- The sharper term bound retains the current weight. -/
theorem variableTerm_le_weight_denom (b : ℕ) (hb : 2 ≤ b) (s : ℝ)
    (c : ℕ → ℕ) (hc : Admissible b s c) (n : ℕ) :
    variableTerm b c n ≤
      1 / ((weight b s n : ℝ) * (denom b n : ℝ)) := by
  have hwN : 0 < weight b s n :=
    weight_pos_of_cutoff b s n (cubic_cutoff b hb n)
  have hw : (0 : ℝ) < (weight b s n : ℝ) := by exact_mod_cast hwN
  have hcw : (c n : ℝ) * (weight b s n : ℝ) ≤ (ratio b n : ℝ) := by
    exact_mod_cast admissible_digit_mul_weight_le_ratio b s c hc n
  unfold variableTerm
  apply (div_le_div_iff₀ (denom_cast_positive b (n + 1))
    (mul_pos hw (denom_cast_positive b n))).2
  rw [denom_step_cast]
  simpa only [one_mul, mul_assoc] using
    mul_le_mul_of_nonneg_right hcw (denom_cast_positive b n).le

/-- Relative doubling starts at an arbitrary prefix denominator. -/
theorem denom_shift_ge_two_pow (b : ℕ) (hb : 2 ≤ b) (n k : ℕ) :
    2^k * denom b n ≤ denom b (k + n) := by
  induction k with
  | zero => simp only [pow_zero, one_mul, Nat.zero_add, le_refl]
  | succ k ih =>
    have hshift : (k + 1) + n = (k + n) + 1 := by omega
    rw [hshift, denom_step, pow_succ]
    calc
      (2^k * 2) * denom b n = 2 * (2^k * denom b n) := by ring
      _ ≤ ratio b (k + n) * denom b (k + n) :=
        Nat.mul_le_mul (cubic_ratio_ge_two b hb (k + n)) ih

theorem denom_cast_shift_ge_two_pow (b : ℕ) (hb : 2 ≤ b) (n k : ℕ) :
    (2 : ℝ)^k * (denom b n : ℝ) ≤ (denom b (k + n) : ℝ) := by
  exact_mod_cast denom_shift_ge_two_pow b hb n k

theorem inv_denom_shift_le_geometric (b : ℕ) (hb : 2 ≤ b) (n k : ℕ) :
    1 / (denom b (k + n) : ℝ) ≤
      (1 / 2 : ℝ)^k * (1 / (denom b n : ℝ)) := by
  calc
    1 / (denom b (k + n) : ℝ) ≤
        1 / ((2 : ℝ)^k * (denom b n : ℝ)) := by
      apply (div_le_div_iff₀ (denom_cast_positive b (k + n))
        (mul_pos (pow_pos (by norm_num) k) (denom_cast_positive b n))).2
      simpa only [one_mul] using denom_cast_shift_ge_two_pow b hb n k
    _ = (1 / 2 : ℝ)^k * (1 / (denom b n : ℝ)) := by
      simp only [one_div, mul_inv, inv_pow]

theorem variableTerm_shift_le_geometric
    (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (hs : 0 ≤ s) (ht : s ≤ 1)
    (c : ℕ → ℕ) (hc : Admissible b s c) (n k : ℕ) :
    variableTerm b c (k + n) ≤
      (1 / 2 : ℝ)^k * (1 / ((weight b s n : ℝ) * (denom b n : ℝ))) := by
  have hwnN : 0 < weight b s n :=
    weight_pos_of_cutoff b s n (cubic_cutoff b hb n)
  have hwkN : 0 < weight b s (k + n) :=
    weight_pos_of_cutoff b s (k + n) (cubic_cutoff b hb (k + n))
  have hwn : (0 : ℝ) < (weight b s n : ℝ) := by exact_mod_cast hwnN
  have hwk : (0 : ℝ) < (weight b s (k + n) : ℝ) := by exact_mod_cast hwkN
  have hwmN : weight b s n ≤ weight b s (k + n) :=
    weight_monotone b s hs ht (by omega : n ≤ k + n)
  have hwm : (weight b s n : ℝ) ≤ (weight b s (k + n) : ℝ) := by
    exact_mod_cast hwmN
  have hqk : (0 : ℝ) < (denom b (k + n) : ℝ) := denom_cast_positive b (k + n)
  calc
    variableTerm b c (k + n) ≤
        1 / ((weight b s (k + n) : ℝ) * (denom b (k + n) : ℝ)) :=
      variableTerm_le_weight_denom b hb s c hc (k + n)
    _ ≤ 1 / ((weight b s n : ℝ) * (denom b (k + n) : ℝ)) := by
      apply (div_le_div_iff₀ (mul_pos hwk hqk) (mul_pos hwn hqk)).2
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hwm hqk.le
    _ = (1 / (weight b s n : ℝ)) * (1 / (denom b (k + n) : ℝ)) := by
      simp only [one_div, mul_inv]
    _ ≤ (1 / (weight b s n : ℝ)) *
        ((1 / 2 : ℝ)^k * (1 / (denom b n : ℝ))) :=
      mul_le_mul_of_nonneg_left (inv_denom_shift_le_geometric b hb n k)
        (div_nonneg (by norm_num) hwn.le)
    _ = (1 / 2 : ℝ)^k *
        (1 / ((weight b s n : ℝ) * (denom b n : ℝ))) := by
      simp only [one_div, mul_inv]
      ring

/-- The actual shifted tail is strictly positive and bounded by an
explicit geometric sum, at every index including zero. -/
theorem variableTail_bounds
    (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (hs : 0 ≤ s) (ht : s ≤ 1)
    (c : ℕ → ℕ) (hc : Admissible b s c) (n : ℕ) :
    0 < variableTail b c n ∧
      variableTail b c n ≤ 2 / ((weight b s n : ℝ) * (denom b n : ℝ)) := by
  have hseries := variable_series_summable b hb s c hc
  have htail : Summable (fun k : ℕ => variableTerm b c (k + n)) :=
    (summable_nat_add_iff n).2 hseries
  have hpos : 0 < ∑' k : ℕ, variableTerm b c (k + n) := by
    apply htail.tsum_pos (fun k => variableTerm_nonneg b c (k + n)) 0
    simpa only [Nat.zero_add] using variableTerm_pos b s c hc n
  have hbound : (∑' k : ℕ, variableTerm b c (k + n)) ≤
      2 * (1 / ((weight b s n : ℝ) * (denom b n : ℝ))) :=
    hasSum_le (fun k => variableTerm_shift_le_geometric b hb s hs ht c hc n k)
      htail.hasSum
      (hasSum_geometric_two.mul_right
        (1 / ((weight b s n : ℝ) * (denom b n : ℝ))))
  refine ⟨hpos, ?_⟩
  change (∑' k : ℕ, variableTerm b c (k + n)) ≤
    2 / ((weight b s n : ℝ) * (denom b n : ℝ))
  simpa only [div_eq_mul_inv, one_mul] using hbound

/-- Splitting the convergent series identifies the tail with the actual
value minus its independently defined finite prefix. -/
theorem value_sub_finitePrefix_eq_variableTail
    (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (c : ℕ → ℕ)
    (hc : Admissible b s c) (n : ℕ) :
    value b c - finitePrefix b c n = variableTail b c n := by
  have hsplit := (variable_series_summable b hb s c hc).sum_add_tsum_nat_add n
  change ((seed b : ℝ) / (denom b 0 : ℝ) + ∑' j : ℕ, variableTerm b c j) -
      ((seed b : ℝ) / (denom b 0 : ℝ) +
        ∑ j ∈ Finset.range n, variableTerm b c j) =
    ∑' k : ℕ, variableTerm b c (k + n)
  linarith only [hsplit]

theorem value_sub_finitePrefix_bounds
    (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (hs : 0 ≤ s) (ht : s ≤ 1)
    (c : ℕ → ℕ) (hc : Admissible b s c) (n : ℕ) :
    0 < value b c - finitePrefix b c n ∧
      value b c - finitePrefix b c n ≤
        2 / ((weight b s n : ℝ) * (denom b n : ℝ)) := by
  rw [value_sub_finitePrefix_eq_variableTail b hb s c hc n]
  exact variableTail_bounds b hb s hs ht c hc n

end NumberTheory.Frontdoor
