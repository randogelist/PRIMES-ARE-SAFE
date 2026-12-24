import Frontdoor.DenominatorEdge

/-!
# FRONTDOOR: exact variable-digit prefixes

The single nested denominator clears every finite weighted prefix of the
actual FRONTDOOR series. The digits are arbitrary natural numbers; convergence
and alphabet restrictions are not needed for this finite identity.

Prepared source; no native compilation is asserted by this file.
-/

noncomputable section

open scoped BigOperators

namespace NumberTheory.Frontdoor

def finitePrefix (b : ℕ) (c : ℕ → ℕ) (n : ℕ) : ℝ :=
  (seed b : ℝ) / (denom b 0 : ℝ) +
    ∑ j ∈ Finset.range n, (c j : ℝ) / (denom b (j + 1) : ℝ)

theorem finitePrefix_step (b : ℕ) (c : ℕ → ℕ) (n : ℕ) :
    finitePrefix b c (n + 1) =
      finitePrefix b c n + (c n : ℝ) / (denom b (n + 1) : ℝ) := by
  simp only [finitePrefix, Finset.sum_range_succ]
  ring

theorem prefix_clearing (b : ℕ) (c : ℕ → ℕ) (n : ℕ) :
    (denom b n : ℝ) * finitePrefix b c n = (prefixNum b c n : ℝ) := by
  induction n with
  | zero =>
    have hden : (denom b 0 : ℝ) ≠ 0 := ne_of_gt (denom_cast_positive b 0)
    simp only [finitePrefix, Finset.range_zero, Finset.sum_empty, add_zero, prefixNum]
    field_simp [hden]
    <;> ring
  | succ n ih =>
    have hden : (denom b (n + 1) : ℝ) ≠ 0 :=
      ne_of_gt (denom_cast_positive b (n + 1))
    have hunit : (denom b (n + 1) : ℝ) *
        ((c n : ℝ) / (denom b (n + 1) : ℝ)) = (c n : ℝ) := by
      field_simp [hden]
      <;> ring
    rw [finitePrefix_step, mul_add, hunit, denom_step_cast, mul_assoc, ih]
    simp only [prefixNum, Nat.cast_add, Nat.cast_mul]

theorem prefix_fraction (b : ℕ) (c : ℕ → ℕ) (n : ℕ) :
    (prefixNum b c n : ℝ) / (denom b n : ℝ) = finitePrefix b c n := by
  have hden : (denom b n : ℝ) ≠ 0 := ne_of_gt (denom_cast_positive b n)
  rw [← prefix_clearing b c n]
  field_simp [hden]
  <;> ring

theorem prefix_integer_clearing (b : ℕ) (c : ℕ → ℕ) (n : ℕ) :
    (denom b n : ℝ) * finitePrefix b c n = ((prefixNum b c n : ℤ) : ℝ) := by
  simpa only [Int.cast_natCast] using prefix_clearing b c n

end NumberTheory.Frontdoor
