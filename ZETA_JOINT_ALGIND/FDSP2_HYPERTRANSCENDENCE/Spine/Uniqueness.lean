import Mathlib.NumberTheory.LSeries.Injectivity
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniqueness with polynomial coefficients

Absolute convergence somewhere suffices for each of the finitely many
L-series. Restriction to positive integer arguments avoids complex powers
in the comparison of the two consecutive coefficient scales.
-/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Hyper

open Filter Topology

/-- Extract the coefficient at n + 1 along positive integer arguments. -/
private theorem leading_nat_limit (f : ℕ → ℂ) (n : ℕ)
    (hprev : ∀ m ≤ n, f m = 0)
    (hconv : LSeries.abscissaOfAbsConv f < ⊤) :
    Tendsto (fun j : ℕ => (n + 1 : ℂ) ^ j * LSeries f (j : ℂ))
      atTop (𝓝 (f (n + 1))) := by
  have h := (LSeries.tendsto_cpow_mul_atTop hprev hconv).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [Function.comp_def, Complex.ofReal_natCast, Complex.cpow_natCast] using h

/-- At the scale (n + 1)^j / j^d, the degree d term survives.
For k > d, vanishing at n + 1 permits the stronger scale (n + 2)^j. -/
private theorem scaled_term_limit (f : ℕ → ℂ) (n k d : ℕ)
    (hprev : ∀ m ≤ n, f m = 0)
    (hconv : LSeries.abscissaOfAbsConv f < ⊤)
    (hhigh : d < k → f (n + 1) = 0) :
    Tendsto (fun j : ℕ =>
      ((n + 1 : ℂ) ^ j / (j : ℂ) ^ d) * ((j : ℂ) ^ k * LSeries f (j : ℂ)))
      atTop (𝓝 (if k = d then f (n + 1) else 0)) := by
  rcases lt_trichotomy k d with h | h | h
  · rw [if_neg h.ne]
    have hsmall : Tendsto (fun j : ℕ => ((j : ℂ)⁻¹) ^ (d - k)) atTop (𝓝 0) := by
      simpa only [zero_pow (Nat.sub_pos_of_lt h).ne'] using
        (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).pow (d - k)
    have hlim := hsmall.mul (leading_nat_limit f n hprev hconv)
    rw [zero_mul] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with j hj
    have hj0 : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
    have he : (j : ℂ) ^ d = (j : ℂ) ^ (d - k) * (j : ℂ) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel h.le]
    rw [he, inv_pow]
    field_simp [hj0] <;> ring
  · subst k
    rw [if_pos rfl]
    refine (leading_nat_limit f n hprev hconv).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with j hj
    have hj0 : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
    field_simp [hj0] <;> ring
  · rw [if_neg h.ne']
    have hnext : ∀ m ≤ n + 1, f m = 0 := by
      intro m hm
      rcases lt_or_eq_of_le hm with hmn | rfl
      · exact hprev m (Nat.lt_succ_iff.mp hmn)
      · exact hhigh h
    have hbig := leading_nat_limit f (n + 1) hnext hconv
    simp only [Nat.cast_add, Nat.cast_one] at hbig
    let q : ℝ := (n + 1 : ℝ) / (n + 1 + 1 : ℝ)
    have hq : 0 ≤ q := by unfold q; positivity
    have hq' : q < 1 := by
      unfold q
      exact (div_lt_one (by positivity)).mpr (lt_add_one _)
    have hsmall : Tendsto (fun j : ℕ =>
        (j : ℂ) ^ k * ((n + 1 : ℂ) / (n + 1 + 1 : ℂ)) ^ j) atTop (𝓝 0) := by
      simpa only [q, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div,
        Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one,
        Complex.ofReal_zero] using (tendsto_pow_const_mul_const_pow_of_lt_one k hq hq').ofReal
    have hlim := (hsmall.mul ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).pow d)).mul hbig
    rw [zero_mul, zero_mul] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with j hj
    have hj0 : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
    have hden : ((n + 1 + 1 : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (n + 1))
    simp only [Nat.cast_add, Nat.cast_one] at hden
    rw [div_pow, inv_pow]
    field_simp [hj0, hden] <;> ring

/-- A finite polynomial combination of convergent Dirichlet series that
vanishes on a real tail has all coefficients zero. The normalization at
index zero is necessary because LSeries ignores that index. -/
theorem polynomial_LSeries_unique (S : Finset ℕ) (f : ℕ → ℕ → ℂ)
    (hzero : ∀ k ∈ S, f k 0 = 0)
    (hconv : ∀ k ∈ S, LSeries.abscissaOfAbsConv (f k) < ⊤)
    (hrel : ∀ᶠ x : ℝ in atTop, ∑ k ∈ S, (x : ℂ) ^ k * LSeries (f k) x = 0) :
    ∀ k ∈ S, f k = 0 := by
  classical
  have hnrel : ∀ᶠ j : ℕ in atTop, ∑ k ∈ S, (j : ℂ) ^ k * LSeries (f k) (j : ℂ) = 0 := by
    simpa only [Complex.ofReal_natCast] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hrel
  have hall : ∀ n : ℕ, ∀ k ∈ S, f k n = 0 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      cases n with
      | zero => exact hzero
      | succ n =>
        intro i hi
        by_contra hne
        let T := S.filter fun k => f k (n + 1) ≠ 0
        have hT : T.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hne⟩⟩
        let d := T.max' hT
        have hd : d ∈ T := Finset.max'_mem T hT
        obtain ⟨hdS, hdne⟩ := Finset.mem_filter.mp hd
        have hhigh (k : ℕ) (hk : k ∈ S) (hdk : d < k) : f k (n + 1) = 0 := by
          by_contra hkne
          have hkT : k ∈ T := Finset.mem_filter.mpr ⟨hk, hkne⟩
          exact (not_le_of_gt hdk) (Finset.le_max' T k hkT)
        have hlim : Tendsto (fun j : ℕ => ∑ k ∈ S,
            ((n + 1 : ℂ) ^ j / (j : ℂ) ^ d) * ((j : ℂ) ^ k * LSeries (f k) (j : ℂ)))
            atTop (𝓝 (∑ k ∈ S, if k = d then f k (n + 1) else 0)) := by
          refine tendsto_finsetSum
            (f := fun k (j : ℕ) =>
              ((n + 1 : ℂ) ^ j / (j : ℂ) ^ d) * ((j : ℂ) ^ k * LSeries (f k) (j : ℂ)))
            (a := fun k => if k = d then f k (n + 1) else 0) S fun k hk => ?_
          exact scaled_term_limit (f k) n k d
            (fun m hm => ih m (Nat.lt_succ_of_le hm) k hk) (hconv k hk) (hhigh k hk)
        have hsum : (∑ k ∈ S, if k = d then f k (n + 1) else 0) = f d (n + 1) := by
          simp [hdS]
        rw [hsum] at hlim
        have hconst : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 (f d (n + 1))) := by
          refine hlim.congr' ?_
          filter_upwards [hnrel] with j hj
          rw [← Finset.mul_sum, hj, mul_zero]
        exact hdne (tendsto_nhds_unique hconst tendsto_const_nhds)
  intro k hk
  funext n
  exact hall n k hk

end NumberTheory.FrontdoorSpecialisation2.Hyper

end
