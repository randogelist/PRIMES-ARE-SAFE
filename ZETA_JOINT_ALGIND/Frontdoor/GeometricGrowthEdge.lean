import Frontdoor.CubicGrowthEdge
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# FRONTDOOR: summable positive inverse powers of the denominators

The ratio cutoff implies that each denominator is at least twice its
predecessor. Thus `2^n ≤ denom b n` for every index when `2 ≤ b`.
Negative real powers are bounded by a geometric series whose ratio is
`2^(-t)`, strictly between zero and one for `0 < t`.

The same comparison also permits any fixed natural polynomial weight.
Static source candidate; no Lean, Lake, or kernel execution was performed.
No additional axiom or asymptotic assumption is introduced.
-/

namespace NumberTheory.Frontdoor

theorem cubic_ratio_ge_two (b : ℕ) (hb : 2 ≤ b) (n : ℕ) :
    2 ≤ ratio b n := by
  have hcut := cubic_ratio_cutoff_mul b hb n
  have hpos : 0 < (n + 3)^2 := by positivity
  omega

theorem denom_ge_two_pow (b : ℕ) (hb : 2 ≤ b) (n : ℕ) :
    2^n ≤ denom b n := by
  induction n with
  | zero =>
    simpa only [pow_zero] using
      (show 1 ≤ denom b 0 from denom_positive b 0)
  | succ n ih =>
    calc
      2^(n + 1) = 2 * 2^n := by rw [pow_succ, Nat.mul_comm]
      _ ≤ ratio b n * denom b n :=
        Nat.mul_le_mul (cubic_ratio_ge_two b hb n) ih
      _ = denom b (n + 1) := (denom_step b n).symm

theorem denom_cast_ge_two_pow (b : ℕ) (hb : 2 ≤ b) (n : ℕ) :
    (2 : ℝ)^n ≤ (denom b n : ℝ) := by
  exact_mod_cast denom_ge_two_pow b hb n

theorem denom_rpow_neg_le_geometric (b : ℕ) (hb : 2 ≤ b)
    (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    (denom b n : ℝ) ^ (-t) ≤ ((2 : ℝ) ^ (-t))^n := by
  calc
    (denom b n : ℝ) ^ (-t) ≤ ((2 : ℝ)^n) ^ (-t) :=
      Real.rpow_le_rpow_of_nonpos (pow_pos (by norm_num) n)
        (denom_cast_ge_two_pow b hb n) (neg_nonpos.mpr ht)
    _ = ((2 : ℝ) ^ (-t))^n :=
      (Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2) (-t) n).symm

theorem summable_denom_rpow_neg (b : ℕ) (hb : 2 ≤ b)
    (t : ℝ) (ht : 0 < t) :
    Summable (fun n : ℕ ↦ (denom b n : ℝ) ^ (-t)) := by
  have hrpos : (0 : ℝ) < (2 : ℝ) ^ (-t) :=
    Real.rpow_pos_of_pos (by norm_num) (-t)
  have hrlt : (2 : ℝ) ^ (-t) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr ht)
  have hg : Summable (fun n : ℕ ↦ ((2 : ℝ) ^ (-t))^n) :=
    summable_geometric_of_lt_one hrpos.le hrlt
  refine hg.of_norm_bounded (fun n ↦ ?_)
  rw [Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (denom_cast_positive b n).le (-t))]
  exact denom_rpow_neg_le_geometric b hb t ht.le n

theorem summable_nat_pow_mul_denom_rpow_neg (b : ℕ) (hb : 2 ≤ b)
    (t : ℝ) (ht : 0 < t) (k : ℕ) :
    Summable (fun n : ℕ ↦ (n : ℝ)^k * (denom b n : ℝ) ^ (-t)) := by
  have hrpos : (0 : ℝ) < (2 : ℝ) ^ (-t) :=
    Real.rpow_pos_of_pos (by norm_num) (-t)
  have hrlt : (2 : ℝ) ^ (-t) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr ht)
  have hrnorm : ‖(2 : ℝ) ^ (-t)‖ < 1 := by
    simpa only [Real.norm_eq_abs, abs_of_pos hrpos] using hrlt
  have hg : Summable (fun n : ℕ ↦ (n : ℝ)^k * ((2 : ℝ) ^ (-t))^n) :=
    summable_pow_mul_geometric_of_norm_lt_one k hrnorm
  refine hg.of_norm_bounded (fun n ↦ ?_)
  have hn : (0 : ℝ) ≤ (n : ℝ)^k := pow_nonneg (Nat.cast_nonneg n) k
  have hq : (0 : ℝ) ≤ (denom b n : ℝ) ^ (-t) :=
    Real.rpow_nonneg (denom_cast_positive b n).le (-t)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hn hq)]
  exact mul_le_mul_of_nonneg_left (denom_rpow_neg_le_geometric b hb t ht.le n) hn

end NumberTheory.Frontdoor
