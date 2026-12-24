import Frontdoor.Definitions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# FRONTDOOR: concrete denominator edge

Finite arithmetic for the actual fixed definitions. The cubic factorization
is proved directly over the naturals, including the zero case needed for
truncated subtraction. No convergence or irrationality assumption occurs.

Prepared source; no native compilation is asserted by this file.
-/

namespace NumberTheory.Frontdoor

theorem denom_positive (b n : ℕ) : 0 < denom b n := by
  unfold denom
  exact Nat.succ_pos _

theorem denom_cast_positive (b n : ℕ) : (0 : ℝ) < (denom b n : ℝ) := by
  exact_mod_cast denom_positive b n

theorem ratio_positive (b n : ℕ) : 0 < ratio b n := by
  unfold ratio
  exact Nat.succ_pos _

/-- Natural subtraction is harmless after splitting off the zero case. -/
theorem cubic_factorization_nat (a : ℕ) :
    a^3 + 1 = (a * (a - 1) + 1) * (a + 1) := by
  cases a with
  | zero => norm_num
  | succ a =>
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    ring

/-- The actual FRONTDOOR denominators nest. This identity holds even before
the later admission restriction `2 ≤ b` is imposed. -/
theorem denom_step (b n : ℕ) :
    denom b (n + 1) = ratio b n * denom b n := by
  have hcube : b ^ (3 ^ ((n + 1) + 1)) = (b ^ (3 ^ (n + 1)))^3 := by
    rw [pow_succ (3 : ℕ) (n + 1), pow_mul]
  change b ^ (3 ^ ((n + 1) + 1)) + 1 =
    (b ^ (3 ^ (n + 1)) * (b ^ (3 ^ (n + 1)) - 1) + 1) *
      (b ^ (3 ^ (n + 1)) + 1)
  rw [hcube]
  exact cubic_factorization_nat (b ^ (3 ^ (n + 1)))

theorem denom_step_cast (b n : ℕ) :
    (denom b (n + 1) : ℝ) = (ratio b n : ℝ) * (denom b n : ℝ) := by
  exact_mod_cast denom_step b n

theorem denom_cast (b n : ℕ) :
    (denom b n : ℝ) = (b : ℝ) ^ (3 ^ (n + 1)) + 1 := by
  simp [denom]

theorem denom_zero_cast (b : ℕ) :
    (denom b 0 : ℝ) = (b : ℝ)^3 + 1 := by
  norm_num [denom]

theorem seed_cast (b : ℕ) (hb : 2 ≤ b) :
    (seed b : ℝ) = (b : ℝ)^2 - (b : ℝ) + 2 := by
  have hb1 : 1 ≤ b := (by decide : (1 : ℕ) ≤ 2).trans hb
  have hmul : b ≤ b * b := by
    simpa using Nat.mul_le_mul_left b hb1
  have hsq : b ≤ b^2 := by simpa only [pow_two] using hmul
  unfold seed
  rw [Nat.cast_add, Nat.cast_sub hsq]
  norm_num

/-- The seed is exactly the first two all-one terms, at exponents 1 and 3. -/
theorem seed_fraction (b : ℕ) (hb : 2 ≤ b) :
    (seed b : ℝ) / (denom b 0 : ℝ) =
      1 / ((b : ℝ) + 1) + 1 / ((b : ℝ)^3 + 1) := by
  have hfirst : (b : ℝ) + 1 ≠ 0 := by positivity
  have hthird : (b : ℝ)^3 + 1 ≠ 0 := by positivity
  rw [seed_cast b hb, denom_zero_cast b]
  field_simp [hfirst, hthird]
  <;> ring

end NumberTheory.Frontdoor
