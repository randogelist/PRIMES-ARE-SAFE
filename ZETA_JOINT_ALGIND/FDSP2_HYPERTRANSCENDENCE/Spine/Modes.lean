import FDSP2_HYPERTRANSCENDENCE.Spine.Labels
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Ring

/-!
# Scaling a single Dirichlet mode

At real exponent R and logarithmic order l, the residual norm is a
power of log n divided by a power of n. A mode at the selected exponent
and order retains exactly its imaginary frequency.
-/

noncomputable section

open Filter Topology

namespace NumberTheory.FrontdoorSpecialisation2.Hyper

private theorem norm_scale_mode (R : ℝ) (l : ℕ) (z : ℂ) (m : ℕ)
    {n : ℕ} (hn : 1 < n) :
    ‖scale R l n * mode z m n‖ =
      Real.log n ^ ((m : ℝ) - (l : ℝ)) / (n : ℝ) ^ (z.re - R) := by
  have hn₀ : 0 < n := Nat.zero_lt_of_lt hn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn₀
  have hlog : 0 < Real.log n := Real.log_pos (Nat.one_lt_cast.mpr hn)
  simp only [scale, mode, norm_mul, norm_div, norm_pow, norm_neg,
    ← Complex.natCast_log, Complex.norm_real, Real.norm_of_nonneg hlog.le,
    Real.norm_of_nonneg (Real.rpow_nonneg hn'.le R),
    Complex.norm_natCast_cpow_of_pos hn₀, Complex.neg_re]
  rw [Real.rpow_sub hlog, Real.rpow_natCast, Real.rpow_natCast,
    Real.rpow_sub hn', Real.rpow_neg hn'.le]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

/-- Every mode strictly below the selected growth rate vanishes after scaling.
The exponent comparison takes precedence over the logarithmic order. -/
theorem mode_small (R : ℝ) (l : ℕ) (z : ℂ) (m : ℕ)
    (h : R < z.re ∨ (R = z.re ∧ m < l)) :
    Tendsto (fun n : ℕ => scale R l n * mode z m n) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun n : ℕ =>
      Real.log n ^ ((m : ℝ) - (l : ℝ)) / (n : ℝ) ^ (z.re - R)) atTop (𝓝 0) := by
    rcases h with hr | ⟨rfl, hm⟩
    · exact (isLittleO_log_rpow_rpow_atTop ((m : ℝ) - (l : ℝ))
        (sub_pos.mpr hr)).tendsto_div_nhds_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    · have hp : 0 < (l : ℝ) - (m : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hm)
      have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa only [Function.comp_def, neg_sub, sub_self, Real.rpow_zero, div_one] using
        (tendsto_rpow_neg_atTop hp).comp hlog
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
  exact (norm_scale_mode R l z m hn).symm

/-- For n > 1, the leading term is its unit phase with no residual sign. -/
theorem mode_exact (z : ℂ) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, scale z.re m n * mode z m n = primePhase z.im n := by
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt hn).ne'
  have hlog : -Complex.log (n : ℂ) ≠ 0 := by
    rw [← Complex.natCast_log]
    exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr
      (Real.log_pos (Nat.one_lt_cast.mpr hn)).ne')
  have he : (z.re : ℂ) + (-z) = -((z.im : ℂ) * Complex.I) := by
    calc
      _ = (z.re : ℂ) + -((z.re : ℂ) + (z.im : ℂ) * Complex.I) := by
        rw [Complex.re_add_im]
      _ = _ := by ring
  rw [scale, mode, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hlog),
    Complex.ofReal_cpow n.cast_nonneg, Complex.ofReal_natCast, ← Complex.cpow_add _ _ hn',
    he, Complex.cpow_def_of_ne_zero hn', primePhase, ← Complex.natCast_log, mul_comm]

end NumberTheory.FrontdoorSpecialisation2.Hyper

end
