import Frontdoor.DenominatorEdge
import Lean.Elab.Tactic.Omega

/-!
# FRONTDOOR: cubic growth clears the polynomial cutoff

The fixed denominator powers grow by cubing at each step. An elementary
linear lower bound for these powers implies the concrete admission cutoff
needed by the digit weights. All inequalities are over the naturals.

Prepared source; no native compilation is asserted by this file.
-/

namespace NumberTheory.Frontdoor

/-- Successive powers in the fixed denominator definition are cubes. -/
theorem cubic_power_step (b n : ℕ) :
    b ^ (3 ^ ((n + 1) + 1)) = (b ^ (3 ^ (n + 1)))^3 := by
  rw [pow_succ (3 : ℕ) (n + 1), pow_mul]

/-- A deliberately weak lower bound suffices for the admission cutoff. -/
theorem cubic_power_linear_lower (b : ℕ) (hb : 2 ≤ b) (n : ℕ) :
    2 * (n + 3) ≤ b ^ (3 ^ (n + 1)) := by
  induction n with
  | zero =>
    change 6 ≤ b^3
    have hc : 8 ≤ b^3 := by
      calc
        (8 : ℕ) = (2 * 2) * 2 := by decide
        _ ≤ (b * b) * b := Nat.mul_le_mul (Nat.mul_le_mul hb hb) hb
        _ = b^3 := by ring
    omega
  | succ n ih =>
    rw [cubic_power_step b n]
    let a : ℕ := b ^ (3 ^ (n + 1))
    have ha : 2 * (n + 3) ≤ a := ih
    have ha2 : 2 ≤ a := by omega
    have hsquare : 4 ≤ a * a := Nat.mul_le_mul ha2 ha2
    have hsquare2 : 2 ≤ a * a := by omega
    have hanext : (n + 1) + 3 ≤ a := by omega
    change 2 * ((n + 1) + 3) ≤ a^3
    calc
      2 * ((n + 1) + 3) ≤ 2 * a := Nat.mul_le_mul_left 2 hanext
      _ ≤ (a * a) * a := Nat.mul_le_mul hsquare2 (le_refl a)
      _ = a^3 := by ring

/-- The ratio dominates twice the quadratic cutoff before division. -/
theorem cubic_ratio_cutoff_mul (b : ℕ) (hb : 2 ≤ b) (n : ℕ) :
    2 * (n + 3)^2 ≤ ratio b n := by
  let a : ℕ := b ^ (3 ^ (n + 1))
  have ha : 2 * (n + 3) ≤ a := cubic_power_linear_lower b hb n
  have hsub : n + 3 ≤ a - 1 := by omega
  change 2 * (n + 3)^2 ≤ a * (a - 1) + 1
  calc
    2 * (n + 3)^2 = (2 * (n + 3)) * (n + 3) := by ring
    _ ≤ a * (a - 1) := Nat.mul_le_mul ha hsub
    _ ≤ a * (a - 1) + 1 := Nat.le_succ _

/-- The concrete cubic denominators satisfy the polynomial admission
cutoff for every index, with no eventual-index exception. -/
theorem cubic_cutoff (b : ℕ) (hb : 2 ≤ b) (n : ℕ) :
    (n + 3)^2 ≤ ratio b n / 2 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < (2 : ℕ))).2
  simpa only [Nat.mul_comm] using cubic_ratio_cutoff_mul b hb n

end NumberTheory.Frontdoor
