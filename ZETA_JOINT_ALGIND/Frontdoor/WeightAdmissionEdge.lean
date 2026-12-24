import Frontdoor.AlphabetEdge
import Frontdoor.DenominatorEdge
import Mathlib.Order.Monotone.Basic

/-!
# FRONTDOOR: monotonicity of the clipped weights

The denominator recurrence proves monotonicity of the denominators and
the polynomial ratios. Nonnegative real exponents then preserve order
through the power, natural ceiling, maximum, and clipping minimum.

These proofs hold for every natural base. Admission to the FRONTDOOR
family will impose `2 ≤ b` separately. No additional growth hypothesis,
analytic assumption, or axiom is introduced here.

Static source candidate; no Lean, Lake, or kernel execution was performed.
-/

namespace NumberTheory.Frontdoor

theorem denom_le_succ (b n : ℕ) : denom b n ≤ denom b (n + 1) := by
  rw [denom_step]
  have hr : 1 ≤ ratio b n := ratio_positive b n
  simpa only [one_mul] using
    (Nat.mul_le_mul hr (le_refl (denom b n)))

theorem denom_monotone (b : ℕ) : Monotone (denom b) :=
  monotone_nat_of_le_succ (denom_le_succ b)

theorem ratio_monotone (b : ℕ) : Monotone (ratio b) := by
  intro m n hmn
  have hq : denom b m ≤ denom b n := denom_monotone b hmn
  have ha : b ^ (3 ^ (m + 1)) ≤ b ^ (3 ^ (n + 1)) := by
    unfold denom at hq
    omega
  have hsub : b ^ (3 ^ (m + 1)) - 1 ≤ b ^ (3 ^ (n + 1)) - 1 :=
    Nat.sub_le_sub_right ha 1
  exact Nat.add_le_add_right (Nat.mul_le_mul ha hsub) 1

theorem cutoff_monotone : Monotone (fun j : ℕ ↦ (j + 3)^2) := by
  intro m n hmn
  have hshift : m + 3 ≤ n + 3 := Nat.add_le_add_right hmn 3
  simpa only [pow_two] using Nat.mul_le_mul hshift hshift

theorem weight_monotone_of_exponent_nonneg (b : ℕ) (s : ℝ)
    (hs : 0 ≤ exponent s) : Monotone (weight b s) := by
  intro m n hmn
  have hq : (denom b m : ℝ) ≤ (denom b n : ℝ) := by
    exact_mod_cast denom_monotone b hmn
  have hpower : (denom b m : ℝ) ^ exponent s ≤
      (denom b n : ℝ) ^ exponent s :=
    Real.rpow_le_rpow (le_of_lt (denom_cast_positive b m)) hq hs
  have hceil : Nat.ceil ((denom b m : ℝ) ^ exponent s) ≤
      Nat.ceil ((denom b n : ℝ) ^ exponent s) :=
    Nat.ceil_mono hpower
  have hratio : ratio b m ≤ ratio b n := ratio_monotone b hmn
  have hhalf : ratio b m / 2 ≤ ratio b n / 2 := by omega
  exact min_le_min hhalf (max_le_max (cutoff_monotone hmn) hceil)

theorem weight_monotone (b : ℕ) (s : ℝ)
    (hs : 0 ≤ s) (ht : s ≤ 1) : Monotone (weight b s) :=
  weight_monotone_of_exponent_nonneg b s (exponent_nonneg s hs ht)

end NumberTheory.Frontdoor
