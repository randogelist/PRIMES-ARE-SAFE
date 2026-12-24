import FDSP2_HYPERTRANSCENDENCE.Spine.Characters
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Mixed derivatives of the deformed Dirichlet series

First differentiate on a bounded open disk in the deformation variable.
Then transfer the resulting series to the argument variable and use the
iterated derivative formula for an absolutely convergent L-series.
All derivatives here are ordinary complex derivatives.
-/

noncomputable section

open Filter Topology

namespace NumberTheory.FrontdoorSpecialisation2.Hyper

/-- A fixed bounded multiplier equal to one on the identity residue class.
Only this single class is needed to separate the deformed rows. -/
structure Twist where
  value : ℕ → ℂ
  bound : ∀ n : ℕ, ‖value n‖ ≤ 1
  level : ℕ
  positive : 0 < level
  on_one : ∀ {Q : ℕ}, level ∣ Q → ∀ {n : ℕ}, (n : ZMod Q) = 1 → value n = 1

def untwisted : Twist where
  value := fun _ => 1
  bound := fun _ => norm_one.le
  level := 1
  positive := Nat.one_pos
  on_one := by intros; rfl

def characterTwist (χ : PrimitiveDirichletCharacter) : Twist where
  value := charValue χ
  bound := fun n => χ.character.norm_le_one (n : ZMod χ.modulus)
  level := χ.modulus
  positive := χ.modulus_pos
  on_one := by
    intro Q hd n hn
    have h := congrArg (ZMod.castHom hd (ZMod χ.modulus)) hn
    rw [map_natCast, map_one] at h
    rw [charValue, h, map_one]

variable (ω : Twist)

/-- Dirichlet transform with a fixed multiplier. -/
def transform (A : ℂ → ℂ) (s t : ℂ) : ℂ :=
  LSeries (fun n => ω.value n * A (t / (n : ℂ) ^ 2)) s

theorem transform_untwisted (A : ℂ → ℂ) (s t : ℂ) :
    transform untwisted A s t = LSeries (fun n => A (t / (n : ℂ) ^ 2)) s := by
  simp only [transform, untwisted, one_mul]

theorem transform_character (χ : PrimitiveDirichletCharacter) (A : ℂ → ℂ) (s t : ℂ) :
    transform (characterTwist χ) A s t =
      LSeries (fun n => χ.character n * A (t / (n : ℂ) ^ 2)) s := rfl

/-- Coefficients of an ordinary mixed derivative, including the argument shift.
The zero entry is set to zero for Dirichlet coefficient uniqueness. -/
def mixedCoeff (A : ℂ → ℂ) (h t : ℂ) (m l n : ℕ) : ℂ :=
  if n = 0 then 0 else
    (-Complex.log n) ^ m *
      (iteratedDeriv l A (t / (n : ℂ) ^ 2) / ((n : ℂ) ^ 2) ^ l) *
      (n : ℂ) ^ (-h)

@[simp] theorem mixedCoeff_zero (A : ℂ → ℂ) (h t : ℂ) (m l : ℕ) :
    mixedCoeff A h t m l 0 = 0 := by
  simp [mixedCoeff]

theorem mixedCoeff_of_ne_zero (A : ℂ → ℂ) (h t : ℂ) (m l : ℕ) {n : ℕ} (hn : n ≠ 0) :
    mixedCoeff A h t m l n =
      (-Complex.log n) ^ m *
        (iteratedDeriv l A (t / (n : ℂ) ^ 2) / ((n : ℂ) ^ 2) ^ l) *
        (n : ℂ) ^ (-h) :=
  if_neg hn

def twistedCoeff (A : ℂ → ℂ) (h t : ℂ) (m l n : ℕ) : ℂ :=
  ω.value n * mixedCoeff A h t m l n

@[simp] theorem twistedCoeff_zero (A : ℂ → ℂ) (h t : ℂ) (m l : ℕ) :
    twistedCoeff ω A h t m l 0 = 0 := by
  simp [twistedCoeff]

private def tWeight (A : ℂ → ℂ) (l : ℕ) (t : ℂ) (n : ℕ) : ℂ :=
  ω.value n * (iteratedDeriv l A (t / (n : ℂ) ^ 2) / ((n : ℂ) ^ 2) ^ l)

private lemma entire_jet {A : ℂ → ℂ} (hA : Differentiable ℂ A) (l : ℕ) :
    Differentiable ℂ (iteratedDeriv l A) := by
  induction l with
  | zero => simpa only [iteratedDeriv_zero] using hA
  | succ l ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv

private lemma tWeight_deriv {A : ℂ → ℂ} (hA : Differentiable ℂ A)
    (l n : ℕ) (t : ℂ) :
    HasDerivAt (fun z => tWeight ω A l z n) (tWeight ω A (l + 1) t n) t := by
  have h₁ := (entire_jet hA l (t / (n : ℂ) ^ 2)).hasDerivAt
  have h₂ := (hasDerivAt_id' t).div_const ((n : ℂ) ^ 2)
  have hc := (h₁.comp t h₂).div_const (((n : ℂ) ^ 2) ^ l)
  simpa only [tWeight, Function.comp_def, iteratedDeriv_succ, pow_succ,
    div_eq_mul_inv, mul_inv_rev, one_mul, mul_assoc] using hc.const_mul (ω.value n)

private lemma tWeight_term_deriv {A : ℂ → ℂ} (hA : Differentiable ℂ A)
    (l n : ℕ) (s t : ℂ) :
    HasDerivAt (fun z => LSeries.term (tWeight ω A l z) s n)
      (LSeries.term (tWeight ω A (l + 1) t) s n) t := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [LSeries.term_zero]
    exact hasDerivAt_const _ _
  · simp only [LSeries.term_of_ne_zero hn]
    exact (tWeight_deriv ω hA l n t).div_const ((n : ℂ) ^ s)

/-- One disk bound works for every nonzero Dirichlet index. -/
private lemma tWeight_bound {A : ℂ → ℂ} (hA : Differentiable ℂ A)
    (l : ℕ) (R : ℝ) :
    ∃ C : ℝ, ∀ t : ℂ, ‖t‖ ≤ R → ∀ n : ℕ, n ≠ 0 → ‖tWeight ω A l t n‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    (entire_jet hA l).continuous.continuousOn
  refine ⟨C, fun t ht n hn => ?_⟩
  have hn' : 1 ≤ ‖(n : ℂ) ^ 2‖ := by
    rw [norm_pow, Complex.norm_natCast]
    exact one_le_pow₀ (Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hn))
  have hz : t / (n : ℂ) ^ 2 ∈ Metric.closedBall (0 : ℂ) R := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_div]
    exact (div_le_self (norm_nonneg _) hn').trans ht
  rw [tWeight, norm_mul, norm_div, norm_pow]
  refine (mul_le_of_le_one_left (div_nonneg (norm_nonneg _)
    (pow_nonneg (norm_nonneg _) _)) (ω.bound n)).trans ?_
  exact (div_le_self (norm_nonneg _) (one_le_pow₀ hn')).trans (hC _ hz)

private lemma tWeight_abscissa {A : ℂ → ℂ} (hA : Differentiable ℂ A)
    (l : ℕ) (t : ℂ) {u : ℂ} (hu : 1 < u.re) :
    LSeries.abscissaOfAbsConv (tWeight ω A l t) < u.re := by
  obtain ⟨C, hC⟩ := tWeight_bound ω hA l ‖t‖
  have h : LSeries.abscissaOfAbsConv (tWeight ω A l t) ≤ 1 :=
    LSeries.abscissaOfAbsConv_le_of_le_const ⟨C, hC t le_rfl⟩
  exact h.trans_lt (by simpa only [EReal.coe_one] using (EReal.coe_lt_coe_iff.mpr hu))

private lemma transform_tJet {A : ℂ → ℂ} (hA : Differentiable ℂ A)
    (l : ℕ) {s : ℂ} (hs : 1 < s.re) :
    iteratedDeriv l (transform ω A s) = fun t => LSeries (tWeight ω A l t) s := by
  induction l with
  | zero =>
    rw [iteratedDeriv_zero]
    funext t
    change (LSeries (fun n => ω.value n * A (t / (n : ℂ) ^ 2)) s) = LSeries (tWeight ω A 0 t) s
    have he : tWeight ω A 0 t = fun n => ω.value n * A (t / (n : ℂ) ^ 2) := by
      funext n
      simp only [tWeight, iteratedDeriv_zero, pow_zero, div_one]
    rw [he]
  | succ l ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    let R : ℝ := ‖t‖ + 1
    let U : Set ℂ := Metric.ball 0 R
    have ht : t ∈ U := by
      change t ∈ Metric.ball (0 : ℂ) R
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_add_of_pos_right _ zero_lt_one
    have hU : IsOpen U := Metric.isOpen_ball
    obtain ⟨C, hC⟩ := tWeight_bound ω hA l R
    let b : ℕ → ℂ := fun _ => (C : ℂ)
    have hb : LSeriesSummable b s :=
      LSeriesSummable_of_bounded_of_one_lt_re (m := ‖(C : ℂ)‖) (fun _ _ => le_rfl) hs
    let F : ℕ → ℂ → ℂ := fun n z => LSeries.term (tWeight ω A l z) s n
    have hF (n : ℕ) : DifferentiableOn ℂ (F n) U :=
      fun z _ => (tWeight_term_deriv ω hA l n s z).differentiableAt.differentiableWithinAt
    have hbound (n : ℕ) (z : ℂ) (hz : z ∈ U) :
        ‖F n z‖ ≤ ‖LSeries.term b s n‖ := by
      rcases eq_or_ne n 0 with rfl | hn
      · simp [F]
      have hz' : ‖z‖ ≤ R := by
        have H : dist z 0 < R := Metric.mem_ball.mp hz
        simpa only [dist_zero_right] using H.le
      apply LSeries.norm_term_le (f := tWeight ω A l z) (g := b) s
      exact (hC z hz' n hn).trans (by
        change C ≤ ‖(C : ℂ)‖
        rw [Complex.norm_real]
        exact Real.le_norm_self C)
    have hb' : Summable (fun n => ‖LSeries.term b s n‖) :=
      summable_norm_iff.mpr (show Summable (LSeries.term b s) from hb)
    have H := Complex.hasSum_deriv_of_summable_norm hb' hF hU hbound ht
    have hterm : (fun n => deriv (F n) t) = LSeries.term (tWeight ω A (l + 1) t) s :=
      funext fun n => (tWeight_term_deriv ω hA l n s t).deriv
    rw [hterm] at H
    exact H.tsum_eq.symm

private lemma logMul_iterate_apply (f : ℕ → ℂ) (m n : ℕ) :
    (LSeries.logMul^[m] f) n = Complex.log n ^ m * f n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', LSeries.logMul, ih, pow_succ', mul_assoc]

private lemma mixed_term (A : ℂ → ℂ) (h t : ℂ) (m l : ℕ) (s : ℂ) :
    LSeries.term (twistedCoeff ω A h t m l) s =
      LSeries.term (((-1 : ℂ) ^ m) • (LSeries.logMul^[m] (tWeight ω A l t))) (s + h) := by
  funext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn,
    twistedCoeff, mixedCoeff_of_ne_zero A h t m l hn, Pi.smul_apply, smul_eq_mul,
    logMul_iterate_apply, Complex.cpow_add s h (Nat.cast_ne_zero.mpr hn),
    Complex.cpow_neg, ← neg_one_mul (Complex.log (n : ℂ)), mul_pow]
  simp only [tWeight, div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm, mul_left_comm]

/-- Absolute convergence throughout the shifted right half-plane. -/
theorem mixed_summable {A : ℂ → ℂ} (hA : Differentiable ℂ A)
    (h t : ℂ) (m l : ℕ) {s : ℂ} (hs : 1 < (s + h).re) :
    LSeriesSummable (twistedCoeff ω A h t m l) s := by
  have ha : LSeries.abscissaOfAbsConv (LSeries.logMul^[m] (tWeight ω A l t)) < (s + h).re := by
    rw [LSeries.absicssaOfAbsConv_logPowMul]
    exact tWeight_abscissa ω hA l t hs
  unfold LSeriesSummable
  rw [mixed_term ω]
  exact (LSeriesSummable_of_abscissaOfAbsConv_lt_re ha).smul ((-1 : ℂ) ^ m)

/-- The convergence premise used by polynomial L-series uniqueness. -/
theorem mixed_abscissa_lt_top {A : ℂ → ℂ} (hA : Differentiable ℂ A)
    (h t : ℂ) (m l : ℕ) :
    LSeries.abscissaOfAbsConv (twistedCoeff ω A h t m l) < ⊤ := by
  have hs : 1 < ((1 + 1 - h : ℂ) + h).re := by
    rw [sub_add_cancel, Complex.add_re, Complex.one_re]
    exact lt_add_of_pos_right _ zero_lt_one
  have H := mixed_summable ω hA h t m l hs
  exact H.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)

/-- The ordinary mixed derivative at a fixed dilation has Dirichlet
coefficients `twistedCoeff`. This includes the order-zero cases. -/
theorem mixed_eval {A : ℂ → ℂ} (hA : Differentiable ℂ A)
    (h t : ℂ) (m l : ℕ) {s : ℂ} (hs : 1 < (s + h).re) :
    iteratedDeriv m (fun w => iteratedDeriv l (transform ω A (w + h)) t) s =
      LSeries (twistedCoeff ω A h t m l) s := by
  have hlocal :
      (fun w => iteratedDeriv l (transform ω A (w + h)) t) =ᶠ[𝓝 s]
      (fun w => LSeries (tWeight ω A l t) (w + h)) := by
    have ho : IsOpen {w : ℂ | 1 < (w + h).re} :=
      isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_id.add continuous_const))
    have hmem : s ∈ {w : ℂ | 1 < (w + h).re} := hs
    filter_upwards [ho.mem_nhds hmem] with w hw
    exact congrFun (transform_tJet ω hA l (s := w + h) hw) t
  rw [Filter.EventuallyEq.iteratedDeriv_eq m hlocal,
    iteratedDeriv_comp_add_const m (LSeries (tWeight ω A l t)) h]
  change iteratedDeriv m (LSeries (tWeight ω A l t)) (s + h) =
    LSeries (twistedCoeff ω A h t m l) s
  rw [LSeries_iteratedDeriv m (tWeight_abscissa ω hA l t hs), ← LSeries_smul]
  exact congrArg (fun f : ℕ → ℂ => ∑' n, f n) (mixed_term ω A h t m l s).symm

/-- The same identity along the positive real tail, for coefficient extraction. -/
theorem mixed_eventually {A : ℂ → ℂ} (hA : Differentiable ℂ A)
    (h t : ℂ) (m l : ℕ) :
    ∀ᶠ x : ℝ in atTop,
      iteratedDeriv m (fun w => iteratedDeriv l (transform ω A (w + h)) t) (x : ℂ) =
        LSeries (twistedCoeff ω A h t m l) (x : ℂ) := by
  filter_upwards [eventually_gt_atTop (1 - h.re)] with x hx
  apply mixed_eval ω hA
  rw [Complex.add_re, Complex.ofReal_re]
  exact sub_lt_iff_lt_add.mp hx

end NumberTheory.FrontdoorSpecialisation2.Hyper

end
