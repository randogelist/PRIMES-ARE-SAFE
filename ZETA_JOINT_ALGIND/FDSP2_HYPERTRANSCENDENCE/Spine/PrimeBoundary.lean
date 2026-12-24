import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Frequency separation at primes by Abel averages

The pole of the von Mangoldt series in a unit residue class detects frequency
zero. Nonprimes have summable boundary weight. Multiplying by the inverse of
one phase therefore extracts its coefficient, without an interval PNT.
-/

noncomputable section

open Filter Topology
open ArithmeticFunction.vonMangoldt

namespace NumberTheory.FrontdoorSpecialisation2.Hyper

variable {q : ℕ} [NeZero q] {a : ZMod q}

/-- The phase n^(-iτ) on positive integers. -/
def primePhase (τ : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (-((τ : ℂ) * Complex.I) * (Real.log n : ℂ))

@[simp] theorem primePhase_zero (n : ℕ) : primePhase 0 n = 1 := by
  simp [primePhase]

@[simp] theorem norm_primePhase (τ : ℝ) (n : ℕ) : ‖primePhase τ n‖ = 1 := by
  rw [primePhase, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.ofReal_im,
    mul_zero, zero_mul, sub_zero, neg_zero, Real.exp_zero]

theorem primePhase_add (τ υ : ℝ) (n : ℕ) :
    primePhase (τ + υ) n = primePhase τ n * primePhase υ n := by
  unfold primePhase
  rw [← Complex.exp_add, Complex.ofReal_add]
  congr 1
  ring

/-- Positive weight on the full residue class, including higher prime powers. -/
def apWeight (a : ZMod q) (δ : ℝ) (n : ℕ) : ℝ :=
  residueClass a n / (n : ℝ) ^ (1 + δ)

theorem apWeight_nonneg (a : ZMod q) (δ : ℝ) (n : ℕ) : 0 ≤ apWeight a δ n :=
  div_nonneg (residueClass_nonneg a n) (Real.rpow_nonneg n.cast_nonneg _)

theorem apWeight_summable (a : ZMod q) {δ : ℝ} (hδ : 0 < δ) :
    Summable (apWeight a δ) := by
  apply LSeries.summable_real_of_abscissaOfAbsConv_lt (f := residueClass a) (x := 1 + δ)
  refine (abscissaOfAbsConv_residueClass_le_one a).trans_lt ?_
  exact_mod_cast (show (1 : ℝ) < 1 + δ by linarith)

theorem apWeight_le_boundary (a : ZMod q) {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    apWeight a δ n ≤ residueClass a n / n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [apWeight]
  have hn' : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hn)
  apply div_le_div_of_nonneg_left (residueClass_nonneg a n) (lt_of_lt_of_le zero_lt_one hn')
  simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_le hn' (show (1 : ℝ) ≤ 1 + δ by linarith)

/-- Normalized Abel average of a sequence in the class a. -/
def apAbel (a : ZMod q) (F : ℕ → ℂ) (δ : ℝ) : ℂ :=
  (δ : ℂ) * ∑' n, (apWeight a δ n : ℂ) * F n

private def boundaryPoint (τ δ : ℝ) : ℂ :=
  ((1 + δ : ℝ) : ℂ) + (τ : ℂ) * Complex.I

@[simp] private theorem boundaryPoint_re (τ δ : ℝ) :
    (boundaryPoint τ δ).re = 1 + δ := by
  simp [boundaryPoint]

private theorem apAbel_phase_eq (a : ZMod q) (τ δ : ℝ) :
    apAbel a (primePhase τ) δ =
      (δ : ℂ) * LSeries (fun n => (residueClass a n : ℂ)) (boundaryPoint τ δ) := by
  unfold apAbel LSeries
  congr 1
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [apWeight]
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hp : primePhase τ n = ((n : ℂ) ^ ((τ : ℂ) * Complex.I))⁻¹ := by
    rw [primePhase, Complex.cpow_def_of_ne_zero hn', ← Complex.exp_neg]
    rw [← Complex.natCast_log]
    congr 1
    ring
  rw [LSeries.term_of_ne_zero hn, boundaryPoint, Complex.cpow_add _ _ hn', hp,
    apWeight, Complex.ofReal_div, Complex.ofReal_cpow n.cast_nonneg, Complex.ofReal_natCast]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The residue at a shifted boundary point is zero unless the shift is zero. -/
theorem apAbel_phase_tendsto (ha : IsUnit a) (τ : ℝ) :
    Tendsto (apAbel a (primePhase τ)) (𝓝[>] (0 : ℝ))
      (𝓝 (if τ = 0 then (q.totient : ℂ)⁻¹ else 0)) := by
  have hδ : Tendsto (fun δ : ℝ => (δ : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using
      (Complex.continuous_ofReal.continuousWithinAt :
        ContinuousWithinAt (fun x : ℝ => (x : ℂ)) (Set.Ioi 0) 0).tendsto
  have hpoint : Tendsto (boundaryPoint τ) (𝓝[>] (0 : ℝ)) (𝓝 (boundaryPoint τ 0)) := by
    have hc' : Continuous (fun δ : ℝ => 1 + δ) := continuous_const.add continuous_id'
    have hc : Continuous (boundaryPoint τ) :=
      (Complex.continuous_ofReal.comp hc').add continuous_const
    exact hc.continuousWithinAt.tendsto
  have haux : Tendsto (fun δ => LFunctionResidueClassAux a (boundaryPoint τ δ))
      (𝓝[>] (0 : ℝ)) (𝓝 (LFunctionResidueClassAux a (boundaryPoint τ 0))) := by
    refine (continuousOn_LFunctionResidueClassAux a (boundaryPoint τ 0)
      (by simp)).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hpoint, ?_⟩)
    filter_upwards [self_mem_nhdsWithin] with δ h
    change 0 < δ at h
    change 1 ≤ (boundaryPoint τ δ).re
    rw [boundaryPoint_re]
    linarith
  have hpole : Tendsto
      (fun δ : ℝ => (δ : ℂ) * ((q.totient : ℂ)⁻¹ / (boundaryPoint τ δ - 1)))
      (𝓝[>] (0 : ℝ)) (𝓝 (if τ = 0 then (q.totient : ℂ)⁻¹ else 0)) := by
    by_cases hτ : τ = 0
    · subst τ
      rw [if_pos rfl]
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with δ h
      change 0 < δ at h
      have hd : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.ne'
      have he : boundaryPoint 0 δ - 1 = (δ : ℂ) := by
        simp [boundaryPoint]
      rw [he, div_eq_mul_inv, mul_comm ((q.totient : ℂ)⁻¹), ← mul_assoc,
        mul_inv_cancel₀ hd, one_mul]
    · rw [if_neg hτ]
      have hne : boundaryPoint τ 0 - 1 ≠ 0 := by
        simpa [boundaryPoint] using
          mul_ne_zero (Complex.ofReal_ne_zero.mpr hτ) Complex.I_ne_zero
      have hprod := hδ.mul ((tendsto_const_nhds (x := (q.totient : ℂ)⁻¹)).div
        (hpoint.sub_const 1) hne)
      rw [zero_mul] at hprod
      exact hprod
  have hlim := (hδ.mul haux).add hpole
  rw [zero_mul, zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hd
  change 0 < δ at hd
  have hs : 1 < (boundaryPoint τ δ).re := by rw [boundaryPoint_re]; linarith
  rw [apAbel_phase_eq, eqOn_LFunctionResidueClassAux ha (show boundaryPoint τ δ ∈
    {z : ℂ | 1 < z.re} from hs), ← mul_add, sub_add_cancel]

theorem apWeight_mass_tendsto (ha : IsUnit a) :
    Tendsto (fun δ : ℝ => δ * ∑' n, apWeight a δ n)
      (𝓝[>] (0 : ℝ)) (𝓝 (q.totient : ℝ)⁻¹) := by
  have h := apAbel_phase_tendsto ha 0
  rw [if_pos rfl] at h
  have he : apAbel a (primePhase 0) =
      fun δ : ℝ => ((δ * ∑' n, apWeight a δ n : ℝ) : ℂ) := by
    funext δ
    simp only [apAbel, primePhase_zero, mul_one, Complex.ofReal_mul, Complex.ofReal_tsum]
  rw [he] at h
  have h' := Complex.continuous_re.continuousAt.tendsto.comp h
  simpa only [Function.comp_def, Complex.ofReal_re, ← Complex.ofReal_natCast,
    ← Complex.ofReal_inv] using h'

/-- The nonprime terms and any finite exceptional prefix have a common
summable majorant independent of δ. -/
theorem apWeight_exceptional_majorant (a : ZMod q) (N : ℕ) :
    ∃ B : ℕ → ℝ, Summable B ∧ (∀ n, 0 ≤ B n) ∧
      ∀ δ : ℝ, 0 < δ → ∀ n : ℕ, (n < N ∨ ¬ n.Prime) → apWeight a δ n ≤ B n := by
  let small : ℕ → ℝ := fun n => if n < N then residueClass a n / n else 0
  let other : ℕ → ℝ := fun n => (if n.Prime then 0 else residueClass a n) / n
  have hs : Summable small := by
    apply summable_of_ne_finset_zero (s := Finset.range N)
    intro n hn
    simp [small, show ¬ n < N by simpa using hn]
  have ho : Summable other := summable_residueClass_non_primes_div a
  have hs₀ (n : ℕ) : 0 ≤ small n := by
    unfold small
    split
    · exact div_nonneg (residueClass_nonneg a n) n.cast_nonneg
    · exact le_rfl
  have ho₀ (n : ℕ) : 0 ≤ other n := by
    unfold other
    apply div_nonneg _ n.cast_nonneg
    split
    · exact le_rfl
    · exact residueClass_nonneg a n
  refine ⟨fun n => small n + other n, hs.add ho, fun n => add_nonneg (hs₀ n) (ho₀ n), ?_⟩
  intro δ hδ n hn
  refine (apWeight_le_boundary a hδ n).trans ?_
  change residueClass a n / (n : ℝ) ≤ small n + other n
  rcases hn with hn | hn
  · rw [show small n = residueClass a n / n from if_pos hn]
    exact le_add_of_nonneg_right (ho₀ n)
  · rw [show other n = residueClass a n / n by simp [other, hn]]
    exact le_add_of_nonneg_left (hs₀ n)

/-- An Abel limit of a bounded sequence tending to zero along the primes
in the chosen class must vanish. Values on higher powers can be arbitrary
within the bound. -/
theorem apAbel_limit_eq_zero (ha : IsUnit a) (F : ℕ → ℂ) {C : ℝ}
    (hC : ∀ n, ‖F n‖ ≤ C)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      n.Prime → (n : ZMod q) = a → ‖F n‖ ≤ ε)
    {z : ℂ} (hz : Tendsto (apAbel a F) (𝓝[>] (0 : ℝ)) (𝓝 z)) : z = 0 := by
  have hC₀ := (norm_nonneg _).trans (hC 0)
  have he (ε : ℝ) (hε : 0 < ε) : ‖z‖ ≤ ε * (q.totient : ℝ)⁻¹ := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h ε hε)
    obtain ⟨B, hB, hB₀, hbad⟩ := apWeight_exceptional_majorant a N
    have hδ : Tendsto (fun δ : ℝ => δ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hlim := (hδ.mul_const (C * ∑' n, B n)).add
      ((apWeight_mass_tendsto ha).const_mul ε)
    rw [zero_mul, zero_add] at hlim
    refine le_of_tendsto_of_tendsto hz.norm hlim ?_
    filter_upwards [self_mem_nhdsWithin] with δ hd
    change 0 < δ at hd
    have hdom : ‖∑' n, (apWeight a δ n : ℂ) * F n‖ ≤
        C * (∑' n, B n) + ε * (∑' n, apWeight a δ n) := by
      refine tsum_of_norm_bounded ((hB.hasSum.mul_left C).add
        ((apWeight_summable a hd).hasSum.mul_left ε)) ?_
      intro n
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (apWeight_nonneg a δ n),
        mul_comm (apWeight a δ n)]
      by_cases good : N ≤ n ∧ n.Prime
      · refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg hC₀ (hB₀ n)))
        by_cases hm : (n : ZMod q) = a
        · exact mul_le_mul_of_nonneg_right (hN n good.1 good.2 hm) (apWeight_nonneg a δ n)
        · have hz' : apWeight a δ n = 0 := by
            simp [apWeight, residueClass, Set.indicator, hm]
          simp [hz']
      · have hb : n < N ∨ ¬ n.Prime := by
          by_cases hn : N ≤ n
          · exact Or.inr fun hp => good ⟨hn, hp⟩
          · exact Or.inl (lt_of_not_ge hn)
        exact (mul_le_mul (hC n) (hbad δ hd n hb) (apWeight_nonneg a δ n) hC₀).trans
          (le_add_of_nonneg_right (mul_nonneg hε.le (apWeight_nonneg a δ n)))
    rw [apAbel, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
    refine (mul_le_mul_of_nonneg_left hdom hd.le).trans ?_
    exact le_of_eq (by ring)
  have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hle : ‖z‖ ≤ 0 * (q.totient : ℝ)⁻¹ :=
    ge_of_tendsto (hid.mul_const _) (by
      filter_upwards [self_mem_nhdsWithin] with ε hε using he ε hε)
  exact norm_le_zero_iff.mp (by simpa only [zero_mul] using hle)

variable {ι : Type*}

private theorem apAbel_sum (a : ZMod q) (s : Finset ι) (τ : ι → ℝ) (c : ι → ℂ)
    {δ : ℝ} (hd : 0 < δ) :
    apAbel a (fun n => ∑ j ∈ s, c j * primePhase (τ j) n) δ =
      ∑ j ∈ s, c j * apAbel a (primePhase (τ j)) δ := by
  have hs (j : ι) :
      Summable (fun n => (apWeight a δ n : ℂ) * primePhase (τ j) n) := by
    refine Summable.of_norm_bounded (apWeight_summable a hd) ?_
    intro n
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_primePhase, mul_one,
      abs_of_nonneg (apWeight_nonneg a δ n), le_refl]
  have he := hasSum_sum (s := s) (f := fun j n =>
      c j * ((apWeight a δ n : ℂ) * primePhase (τ j) n))
    (a := fun j => c j * ∑' n, (apWeight a δ n : ℂ) * primePhase (τ j) n)
    (fun j _ => (hs j).hasSum.mul_left (c j))
  unfold apAbel
  have he' (n : ℕ) :
      (apWeight a δ n : ℂ) * (∑ j ∈ s, c j * primePhase (τ j) n) =
        ∑ j ∈ s, c j * ((apWeight a δ n : ℂ) * primePhase (τ j) n) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  rw [tsum_congr he', he.tsum_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

/-- Finite frequency extraction on one unit residue class. -/
theorem primeFrequency_eq_zero (ha : IsUnit a) (s : Finset ι) (τ : ι → ℝ) (c : ι → ℂ)
    (hinj : Set.InjOn τ (s : Set ι))
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      n.Prime → (n : ZMod q) = a → ‖∑ j ∈ s, c j * primePhase (τ j) n‖ ≤ ε)
    {k : ι} (hk : k ∈ s) : c k = 0 := by
  classical
  let ω : ι → ℝ := fun j => τ j - τ k
  let F : ℕ → ℂ := fun n => ∑ j ∈ s, c j * primePhase (ω j) n
  have hC (n : ℕ) : ‖F n‖ ≤ ∑ j ∈ s, ‖c j‖ := by
    unfold F
    refine (norm_sum_le _ _).trans ?_
    simp [norm_mul]
  have hF (ε : ℝ) (he : 0 < ε) : ∀ᶠ n : ℕ in atTop,
      n.Prime → (n : ZMod q) = a → ‖F n‖ ≤ ε := by
    filter_upwards [h ε he] with n hn
    intro hp hr
    have heq : F n = (∑ j ∈ s, c j * primePhase (τ j) n) * primePhase (-τ k) n := by
      unfold F ω
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [sub_eq_add_neg, primePhase_add, mul_assoc]
    rw [heq, norm_mul, norm_primePhase, mul_one]
    exact hn hp hr
  have hlim : Tendsto (apAbel a F) (𝓝[>] (0 : ℝ))
      (𝓝 (c k * (q.totient : ℂ)⁻¹)) := by
    have ht := tendsto_finsetSum (f := fun j δ => c j * apAbel a (primePhase (ω j)) δ)
      (a := fun j => c j * (if ω j = 0 then (q.totient : ℂ)⁻¹ else 0))
      s (fun j _ => (apAbel_phase_tendsto ha (ω j)).const_mul (c j))
    have hsum : (∑ j ∈ s, c j * (if ω j = 0 then (q.totient : ℂ)⁻¹ else 0)) =
        c k * (q.totient : ℂ)⁻¹ := by
      rw [Finset.sum_eq_single_of_mem k hk]
      · simp [ω]
      · intro j hj hjk
        have hne : ω j ≠ 0 := sub_ne_zero.mpr fun he => hjk (hinj hj hk he)
        simp [hne]
    rw [hsum] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hd
    exact (apAbel_sum a s ω c hd).symm
  have hz := apAbel_limit_eq_zero ha F hC hF hlim
  have hn : (q.totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  exact (mul_eq_zero.mp hz).resolve_right (inv_ne_zero hn)

end NumberTheory.FrontdoorSpecialisation2.Hyper

end
