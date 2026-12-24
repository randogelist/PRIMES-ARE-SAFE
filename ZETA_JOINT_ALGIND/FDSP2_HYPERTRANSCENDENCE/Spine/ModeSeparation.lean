import FDSP2_HYPERTRANSCENDENCE.Spine.Labels
import FDSP2_HYPERTRANSCENDENCE.Spine.Modes
import Mathlib.Data.Finset.Max

/-!
# Separating a finite sum of complex power and logarithmic modes

The least real exponent and the greatest logarithmic order at that exponent
determine a finite sum of phases. The normalized remainder tends to zero
on all integers. The Abel argument separates the phases on a single unit
residue class of primes.
-/

noncomputable section

open Filter Topology
open scoped Classical

namespace NumberTheory.FrontdoorSpecialisation2.Hyper

/-- After rescaling, only imaginary frequencies at the leading real exponent
and logarithmic order contribute to the main term. -/
private theorem mode_slice_error (S : Finset (ℂ × ℕ)) (v : ℂ × ℕ → ℂ)
    (r : ℝ) (l : ℕ)
    (hord : ∀ j ∈ S, v j ≠ 0 → r ≤ j.1.re ∧ (r = j.1.re → j.2 ≤ l)) :
    Tendsto (fun n : ℕ =>
      scale r l n * (∑ j ∈ S, v j * mode j.1 j.2 n) -
        ∑ j ∈ S.filter (fun j => j.1.re = r ∧ j.2 = l),
          v j * primePhase j.1.im n) atTop (𝓝 0) := by
  let E : ℂ × ℕ → ℕ → ℂ := fun j n =>
    v j * (scale r l n * mode j.1 j.2 n) -
      (if j.1.re = r ∧ j.2 = l then v j * primePhase j.1.im n else 0)
  have he (j : ℂ × ℕ) (hj : j ∈ S) : Tendsto (E j) atTop (𝓝 0) := by
    by_cases hlead : j.1.re = r ∧ j.2 = l
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [mode_exact j.1 j.2] with n hn
      dsimp only [E]
      rw [if_pos hlead, ← hlead.1, ← hlead.2, hn, sub_self]
    by_cases hz : v j = 0
    · have hzero : E j = fun _ : ℕ => (0 : ℂ) := by
        funext n
        simp only [E, hz, zero_mul, ite_self, sub_self]
      rw [hzero]
      exact tendsto_const_nhds
    have ho := hord j hj hz
    have hsmall : r < j.1.re ∨ (r = j.1.re ∧ j.2 < l) := by
      rcases lt_or_eq_of_le ho.1 with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr ⟨heq, lt_of_le_of_ne (ho.2 heq)
          (fun h => hlead ⟨heq.symm, h⟩)⟩
    simpa only [E, if_neg hlead, sub_zero, mul_zero] using
      (mode_small r l j.1 j.2 hsmall).const_mul (v j)
  have hsum := tendsto_finsetSum (f := E) (a := fun _ => (0 : ℂ)) S he
  rw [Finset.sum_const_zero] at hsum
  refine hsum.congr' (Eventually.of_forall fun n => ?_)
  simp only [E, Finset.sum_sub_distrib, Finset.sum_filter, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

/-- Vanishing after each scale up to R forces the coefficients with real
exponent at most R to vanish. No restriction is needed above the cutoff. -/
theorem modes_vanish {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a)
    (S : Finset (ℂ × ℕ)) (v : ℂ × ℕ → ℂ) (R : ℝ)
    (h : ∀ r : ℝ, r ≤ R → ∀ l : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      n.Prime → (n : ZMod q) = a →
        ‖scale r l n * (∑ j ∈ S, v j * mode j.1 j.2 n)‖ ≤ ε)
    (x : ℂ × ℕ) (hx : x ∈ S) (hxR : x.1.re ≤ R) : v x = 0 := by
  by_contra hvx
  let T := S.filter fun j => v j ≠ 0
  have hxT : x ∈ T := Finset.mem_filter.mpr ⟨hx, hvx⟩
  obtain ⟨y, hyT, hmin⟩ := T.exists_min_image (fun j => j.1.re) ⟨x, hxT⟩
  let r := y.1.re
  have hr : r ≤ R := (hmin x hxT).trans hxR
  let U := T.filter fun j => j.1.re = r
  have hyU : y ∈ U := Finset.mem_filter.mpr ⟨hyT, rfl⟩
  obtain ⟨k, hkU, hmax⟩ := U.exists_max_image (fun j => j.2) ⟨y, hyU⟩
  have hkT : k ∈ T := (Finset.mem_filter.mp hkU).1
  have hvk : v k ≠ 0 := (Finset.mem_filter.mp hkT).2
  let l := k.2
  let W := S.filter fun j => j.1.re = r ∧ j.2 = l
  have hkW : k ∈ W := Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hkT).1, (Finset.mem_filter.mp hkU).2, rfl⟩
  have hord (j : ℂ × ℕ) (hj : j ∈ S) (hne : v j ≠ 0) :
      r ≤ j.1.re ∧ (r = j.1.re → j.2 ≤ l) := by
    have hjT : j ∈ T := Finset.mem_filter.mpr ⟨hj, hne⟩
    exact ⟨hmin j hjT, fun he => hmax j (Finset.mem_filter.mpr ⟨hjT, he.symm⟩)⟩
  have hinj : Set.InjOn (fun j : ℂ × ℕ => j.1.im) (W : Set (ℂ × ℕ)) := by
    intro i hi j hj hij
    have hi' : i.1.re = r ∧ i.2 = l :=
      (Finset.mem_filter.mp (show i ∈ W from hi)).2
    have hj' : j.1.re = r ∧ j.2 = l :=
      (Finset.mem_filter.mp (show j ∈ W from hj)).2
    exact Prod.ext (Complex.ext (hi'.1.trans hj'.1.symm) hij) (hi'.2.trans hj'.2.symm)
  refine hvk (primeFrequency_eq_zero ha W (fun j => j.1.im) v hinj ?_ hkW)
  intro ε hε
  have htail := Metric.tendsto_nhds.mp (mode_slice_error S v r l hord)
    (ε / 2) (half_pos hε)
  filter_upwards [h r hr l (ε / 2) (half_pos hε), htail] with n hfull herr
  intro hp hm
  let A := scale r l n * (∑ j ∈ S, v j * mode j.1 j.2 n)
  let B := ∑ j ∈ W, v j * primePhase j.1.im n
  have hA : ‖A‖ ≤ ε / 2 := hfull hp hm
  rw [dist_zero_right] at herr
  have hAB : ‖A - B‖ ≤ ε / 2 := herr.le
  change ‖B‖ ≤ ε
  calc
    ‖B‖ = ‖A - (A - B)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖A‖ + ‖A - B‖ := norm_sub_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hA hAB
    _ = ε := add_halves ε

end NumberTheory.FrontdoorSpecialisation2.Hyper

end
