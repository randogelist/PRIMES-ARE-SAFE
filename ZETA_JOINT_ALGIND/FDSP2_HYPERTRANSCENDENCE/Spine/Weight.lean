import FDSP2_HYPERTRANSCENDENCE.Spine.Decay
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring

/-!
# The entire FRONTDOOR weight and its derivatives

The coefficient estimates give infinite radius of convergence. Evaluating
the derivatives at zero and expanding each derivative there yields the
descending factorial coefficients, with convergence at every complex point.
-/

noncomputable section

open NumberTheory.Frontdoor

namespace NumberTheory.FrontdoorSpecialisation2.Hyper

def weightFunction (b : ℕ) (c : ℕ → ℕ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (coeff b c n : ℂ) * z ^ n

def weightSeries (b : ℕ) (c : ℕ → ℕ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (fun n => (coeff b c n : ℂ))

theorem weightFunction_eq_sum (b : ℕ) (c : ℕ → ℕ) :
    weightFunction b c = (weightSeries b c).sum := by
  funext z
  change weightFunction b c z =
    FormalMultilinearSeries.ofScalarsSum (fun n => (coeff b c n : ℂ)) z
  simp only [weightFunction, FormalMultilinearSeries.ofScalars_sum_eq, smul_eq_mul]

variable {b : ℕ} {σ : ℝ} {c : ℕ → ℕ}

theorem weight_radius (hb : 2 ≤ b) (hc : Admissible b σ c) :
    (weightSeries b c).radius = ⊤ := by
  have hn : ∀ n : ℕ, ‖(coeff b c n : ℂ)‖ = coeff b c n := by
    intro n
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (coeff_pos hc n)]
  apply FormalMultilinearSeries.radius_eq_top_of_summable_norm
  intro r
  simpa only [weightSeries, FormalMultilinearSeries.ofScalars_norm, hn] using
    coeff_summable hb hc (r : ℝ) r.2

theorem weight_hasFPowerSeriesOnBall (hb : 2 ≤ b) (hc : Admissible b σ c) :
    HasFPowerSeriesOnBall (weightFunction b c) (weightSeries b c) 0 ⊤ := by
  have hr := weight_radius hb hc
  have hp := (weightSeries b c).hasFPowerSeriesOnBall (by rw [hr]; exact ENNReal.zero_lt_top)
  rw [hr] at hp
  rw [weightFunction_eq_sum]
  exact hp

theorem weight_entire (hb : 2 ≤ b) (hc : Admissible b σ c) :
    Differentiable ℂ (weightFunction b c) := by
  intro z
  exact ((weight_hasFPowerSeriesOnBall hb hc).analyticOnNhd z
    (Metric.mem_eball.mpr (edist_lt_top _ _))).differentiableAt

theorem weight_hasSum (hb : 2 ≤ b) (hc : Admissible b σ c) (z : ℂ) :
    HasSum (fun n : ℕ => (coeff b c n : ℂ) * z ^ n) (weightFunction b c z) := by
  have hz : z ∈ Metric.eball (0 : ℂ) ⊤ := Metric.mem_eball.mpr (edist_lt_top _ _)
  simpa only [weightSeries, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
    zero_add] using (weight_hasFPowerSeriesOnBall hb hc).hasSum hz

theorem weight_iteratedDeriv_zero (hb : 2 ≤ b) (hc : Admissible b σ c) (n : ℕ) :
    iteratedDeriv n (weightFunction b c) 0 = (n.factorial : ℂ) * (coeff b c n : ℂ) := by
  rw [iteratedDeriv_eq_iteratedFDeriv,
    ← (weight_hasFPowerSeriesOnBall hb hc).factorial_smul 1 n]
  simp only [weightSeries, FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul,
    mul_one, nsmul_eq_mul]

private theorem weight_taylor_coeff (hb : 2 ≤ b) (hc : Admissible b σ c) (l n : ℕ) :
    (n.factorial : ℂ)⁻¹ * iteratedDeriv n (iteratedDeriv l (weightFunction b c)) 0 =
      ((n + l).descFactorial l : ℂ) * (coeff b c (n + l) : ℂ) := by
  have hiter : iteratedDeriv n (iteratedDeriv l (weightFunction b c)) =
      iteratedDeriv (n + l) (weightFunction b c) := by
    simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
  have hfac : ((n + l).factorial : ℂ) =
      (n.factorial : ℂ) * ((n + l).descFactorial l : ℂ) := by
    have h := Nat.factorial_mul_descFactorial (show l ≤ n + l by omega)
    rw [Nat.add_sub_cancel] at h
    exact_mod_cast h.symm
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [hiter, weight_iteratedDeriv_zero hb hc, hfac, mul_assoc (n.factorial : ℂ),
    inv_mul_cancel_left₀ hn]

/-- Taylor expansion of the derivative of order `l`, valid at every `z`. -/
theorem weight_iteratedDeriv_hasSum (hb : 2 ≤ b) (hc : Admissible b σ c)
    (l : ℕ) (z : ℂ) :
    HasSum (fun n : ℕ =>
      ((n + l).descFactorial l : ℂ) * (coeff b c (n + l) : ℂ) * z ^ n)
      (iteratedDeriv l (weightFunction b c) z) := by
  have hd : Differentiable ℂ (iteratedDeriv l (weightFunction b c)) :=
    ContDiff.differentiable_iteratedDeriv' l (weight_entire hb hc).contDiff
  have ht := Complex.hasSum_taylorSeries_of_entire hd 0 z
  have heq : (fun n : ℕ => (n.factorial : ℂ)⁻¹ • (z - 0) ^ n •
      iteratedDeriv n (iteratedDeriv l (weightFunction b c)) 0) =
      (fun n : ℕ => ((n + l).descFactorial l : ℂ) * (coeff b c (n + l) : ℂ) * z ^ n) := by
    funext n
    rw [← weight_taylor_coeff hb hc l n, smul_eq_mul, smul_eq_mul, sub_zero]
    ring
  rw [heq] at ht
  exact ht

theorem weight_iteratedDeriv_eq_tsum (hb : 2 ≤ b) (hc : Admissible b σ c)
    (l : ℕ) (z : ℂ) :
    iteratedDeriv l (weightFunction b c) z =
      ∑' n : ℕ, ((n + l).descFactorial l : ℂ) * (coeff b c (n + l) : ℂ) * z ^ n :=
  (weight_iteratedDeriv_hasSum hb hc l z).tsum_eq.symm

end NumberTheory.FrontdoorSpecialisation2.Hyper

end
