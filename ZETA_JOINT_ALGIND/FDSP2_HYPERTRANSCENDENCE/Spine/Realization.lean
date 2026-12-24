import FDSP2_HYPERTRANSCENDENCE.Spine.Uniqueness
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.NumberTheory.LSeries.Injectivity
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

noncomputable section
open Filter
namespace NumberTheory.FrontdoorSpecialisation2.Hyper

def rightHalf : Filter ℂ := Filter.comap Complex.re (atTop : Filter ℝ)

abbrev RightGerm := Filter.Germ rightHalf ℂ

def germ : (ℂ → ℂ) →+* RightGerm := Filter.Germ.coeRingHom rightHalf

scoped instance germAlgebra : Algebra ℂ RightGerm :=
  Algebra.ofModule
    (fun c f g => Filter.Germ.inductionOn₂ f g fun u v =>
      congrArg (fun w : ℂ → ℂ => germ w) (smul_mul_assoc c u v))
    (fun c f g => Filter.Germ.inductionOn₂ f g fun u v =>
      congrArg (fun w : ℂ → ℂ => germ w) (mul_smul_comm c u v))

theorem germ_const (c : ℂ) : algebraMap ℂ RightGerm c = germ (fun _ => c) := by
  rw [Algebra.algebraMap_eq_smul_one]
  change germ (c • (1 : ℂ → ℂ)) = _
  apply congrArg germ
  funext z
  simp

theorem germ_eq_iff (f g : ℂ → ℂ) :
    germ f = germ g ↔ f =ᶠ[rightHalf] g := Filter.Germ.coe_eq

theorem re_tendsto : Tendsto Complex.re rightHalf atTop := tendsto_comap

theorem real_tendsto : Tendsto Complex.ofReal atTop rightHalf := by
  apply tendsto_comap_iff.mpr
  exact tendsto_id

theorem germ_zero_real {f : ℂ → ℂ} (h : germ f = 0) :
    ∀ᶠ x : ℝ in atTop, f x = 0 := by
  rw [← map_zero germ] at h
  exact real_tendsto.eventually ((germ_eq_iff _ _).mp h)

def argument : RightGerm := germ id

def series (f : ArithmeticFunction ℂ) : RightGerm := germ (LSeries f)

abbrev ConvergesRight (f : ArithmeticFunction ℂ) : Prop :=
  ∀ᶠ s in rightHalf, LSeriesSummable f s

theorem ConvergesRight.finite {f : ArithmeticFunction ℂ} (h : ConvergesRight f) :
    LSeries.abscissaOfAbsConv f < ⊤ := by
  obtain ⟨x, hx⟩ := (real_tendsto.eventually h).exists
  exact hx.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)

theorem series_zero_iff {f : ArithmeticFunction ℂ} (h : ConvergesRight f) :
    series f = 0 ↔ f = 0 := by
  constructor
  · intro hz
    have eq : (fun x : ℝ => LSeries f x) =ᶠ[atTop] (0 : ℝ → ℂ) :=
      germ_zero_real (f := LSeries f) hz
    have hcoeff := (LSeries_eventually_eq_zero_iff'.mp eq).resolve_right h.finite.ne
    apply ArithmeticFunction.ext
    intro n
    by_cases hn : n = 0
    · simp [hn]
    exact hcoeff n hn
  · rintro rfl
    change germ (LSeries (0 : ℕ → ℂ)) = 0
    rw [LSeries_zero, map_zero]

private theorem series_const (a : ℂ) :
    ConvergesRight (algebraMap ℂ (ArithmeticFunction ℂ) a) ∧
    series (algebraMap ℂ (ArithmeticFunction ℂ) a) = algebraMap ℂ RightGerm a := by
  rw [Algebra.algebraMap_eq_smul_one]
  constructor
  · change ∀ᶠ z in rightHalf, LSeriesSummable (a • LSeries.delta) z
    filter_upwards [re_tendsto.eventually (eventually_gt_atTop (1 : ℝ))] with z hz
    apply LSeriesSummable.smul
    exact LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (by
      intro n _
      by_cases hn : n = 1 <;> simp [LSeries.delta, hn]) hz
  · rw [germ_const]
    change germ (LSeries (a • LSeries.delta)) = _
    apply congrArg germ
    funext z
    simp [LSeries_smul, LSeries_delta]

variable {ι : Type*}

theorem series_aeval (f : ι → ArithmeticFunction ℂ) (hf : ∀ i, ConvergesRight (f i))
    (p : MvPolynomial ι ℂ) :
    ConvergesRight (MvPolynomial.aeval f p) ∧
    series (MvPolynomial.aeval f p) = MvPolynomial.aeval (series ∘ f) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
      simp only [MvPolynomial.aeval_C]
      exact series_const a
  | add p q hp hq =>
      rw [map_add, map_add, ← hp.2, ← hq.2]
      constructor
      · exact (hp.1.and hq.1).mono fun _ h => h.1.add h.2
      · unfold series
        rw [← map_add germ]
        apply (germ_eq_iff _ _).mpr
        exact (hp.1.and hq.1).mono fun _ h => LSeries_add h.1 h.2
  | mul_X p i hp =>
      rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, ← hp.2]
      constructor
      · exact (hp.1.and (hf i)).mono fun _ h =>
          ArithmeticFunction.LSeriesSummable_mul h.1 h.2
      · change series _ = series _ * series (f i)
        unfold series
        rw [← map_mul germ]
        apply (germ_eq_iff _ _).mpr
        exact (hp.1.and (hf i)).mono fun _ h =>
          ArithmeticFunction.LSeries_mul' h.1 h.2

theorem series_independent (f : ι → ArithmeticFunction ℂ)
    (hf : ∀ i, ConvergesRight (f i)) (hi : AlgebraicIndependent ℂ f) :
    AlgebraicIndependent ℂ (series ∘ f) := by
  apply algebraicIndependent_iff.mpr
  intro p hp
  obtain ⟨hc, he⟩ := series_aeval f hf p
  exact hi.eq_zero_of_aeval_eq_zero p ((series_zero_iff hc).mp (he.trans hp))

theorem argument_transcendental (f : ι → ArithmeticFunction ℂ)
    (hf : ∀ i, ConvergesRight (f i)) (hi : AlgebraicIndependent ℂ f) :
    Transcendental (Algebra.adjoin ℂ (Set.range (series ∘ f))) argument := by
  classical
  have ha := series_independent f hf hi
  apply transcendental_iff.mpr
  intro P hP
  let coeffs (k : ℕ) := MvPolynomial.aeval f (ha.repr (P.coeff k))
  have hc (k : ℕ) : ConvergesRight (coeffs k) ∧
      series (coeffs k) = (P.coeff k : RightGerm) := by
    obtain ⟨h, e⟩ := series_aeval f hf (ha.repr (P.coeff k))
    exact ⟨h, e.trans (ha.aeval_repr _)⟩
  let S := Finset.range (P.natDegree + 1)
  let F (k : ℕ) (s : ℂ) : ℂ := s ^ k * LSeries (coeffs k) s
  have he : germ (∑ k ∈ S, F k) = 0 := by
    rw [map_sum, ← hP, Polynomial.aeval_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    change germ ((id : ℂ → ℂ) ^ k * LSeries (coeffs k)) = _
    rw [map_mul, map_pow, Algebra.smul_def, mul_comm]
    change series (coeffs k) * argument ^ k = (P.coeff k : RightGerm) * argument ^ k
    rw [(hc k).2]
  have hrel : ∀ᶠ x : ℝ in atTop, ∑ k ∈ S, (x : ℂ)^k * LSeries (coeffs k) x = 0 := by
    simpa only [Finset.sum_apply, F] using germ_zero_real he
  have hz := polynomial_LSeries_unique S (fun k => ⇑(coeffs k))
    (fun _ _ => ArithmeticFunction.map_zero) (fun k _ => (hc k).1.finite) hrel
  apply Polynomial.ext
  intro k
  rw [Polynomial.coeff_zero]
  by_cases hk : k ∈ S
  · apply Subtype.ext
    change (P.coeff k : RightGerm) = 0
    rw [← (hc k).2]
    exact (series_zero_iff (hc k).1).mpr (ArithmeticFunction.ext fun n =>
      congrFun (hz k hk) n)
  · apply Polynomial.coeff_eq_zero_of_natDegree_lt
    simpa [S, Finset.mem_range] using hk

theorem series_with_argument (f : ι → ArithmeticFunction ℂ)
    (hf : ∀ i, ConvergesRight (f i)) (hi : AlgebraicIndependent ℂ f) :
    AlgebraicIndependent ℂ (fun o : Option ι => o.elim argument (series ∘ f)) :=
  (AlgebraicIndependent.option_iff).mpr
    ⟨series_independent f hf hi, argument_transcendental f hf hi⟩

end NumberTheory.FrontdoorSpecialisation2.Hyper

end
