import FDSP2_HYPERTRANSCENDENCE.Spine.Decay
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Exclusion of a finite shifted relation

Choose the least active shift. At arbitrarily late indices its coefficient
dominates the sum of all later coefficients, even after allowing exponential
loss on both the leading and the remaining multipliers.
-/

noncomputable section

open Filter NumberTheory.Frontdoor
open scoped BigOperators

namespace NumberTheory.FrontdoorSpecialisation2.Hyper

theorem no_shifted_relation {ι : Type*} [DecidableEq ι] {b : ℕ} {σ : ℝ} {c : ℕ → ℕ}
    (hb : 2 ≤ b) (hc : Admissible b σ c) (S : Finset ι) (hS : S.Nonempty)
    (d : ι → ℕ) (hd : Set.InjOn d (↑S : Set ι)) (B : ι → ℕ → ℂ)
    (C : ℝ) (hC : 1 < C)
    (hB : ∀ᶠ n : ℕ in atTop, ∀ i ∈ S, (C ^ n)⁻¹ ≤ ‖B i n‖ ∧ ‖B i n‖ ≤ C ^ n) :
    ¬ ∀ᶠ n : ℕ in atTop, ∑ i ∈ S, (coeff b c (n + d i) : ℂ) * B i n = 0 := by
  intro hrel
  obtain ⟨i₀, hi₀, hmin⟩ := S.exists_min_image d hS
  let T := S.erase i₀
  let R : ℝ := (T.card : ℝ) + 1
  have hR : 1 ≤ R := by
    unfold R
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hRpos := zero_lt_one.trans_le hR
  have hCpos := zero_lt_one.trans hC
  let D := R * C * C
  have hD : 1 < D := by
    calc
      (1 : ℝ) < C := hC
      _ ≤ R * C := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hR hCpos.le
      _ ≤ R * C * C := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hC.le (mul_pos hRpos hCpos).le
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hB.and hrel)
  obtain ⟨k, hk, hkN⟩ := ((coeff_tail_strict hb hc D hD).and_eventually
    (eventually_ge_atTop (N + 1 + d i₀))).exists
  let n := k - d i₀
  have hnk : n + d i₀ = k := Nat.sub_add_cancel (by omega)
  have hn : 1 ≤ n := by omega
  obtain ⟨hBn, hzero⟩ := hN n (by omega)
  rw [← hnk] at hk
  let x := coeff b c (n + d i₀)
  let z : ι → ℂ := fun i => (coeff b c (n + d i) : ℂ) * B i n
  have hx : 0 < x := coeff_pos hc _
  have hCp : 0 < C ^ n := pow_pos hCpos n
  have hz (i : ι) : ‖z i‖ = coeff b c (n + d i) * ‖B i n‖ := by
    unfold z
    rw [norm_mul, Complex.norm_of_nonneg (coeff_pos hc _).le]
  have lead : x ≤ ‖z i₀‖ * C ^ n := by
    rw [hz]
    calc
      x = x * (C ^ n)⁻¹ * C ^ n := by rw [mul_assoc, inv_mul_cancel₀ hCp.ne', mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hBn i₀ hi₀).1 hx.le) hCp.le
  have small : ∀ i ∈ T, R * ‖z i‖ * C ^ n ≤ x := by
    intro i hi
    obtain ⟨hne, hiS⟩ := Finset.mem_erase.mp hi
    have hlt : d i₀ < d i := lt_of_le_of_ne (hmin i hiS)
      (fun he => hne (hd hiS hi₀ he.symm))
    have hj : n + d i₀ < n + d i := by omega
    have hRpow : R ≤ R ^ n := by
      simpa only [pow_one] using pow_le_pow_right₀ hR hn
    rw [hz]
    calc
      _ ≤ R * (coeff b c (n + d i) * C ^ n) * C ^ n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hBn i hiS).2 (coeff_pos hc _).le) hRpos.le) hCp.le
      _ = coeff b c (n + d i) * (R * C ^ n * C ^ n) := by ring
      _ ≤ coeff b c (n + d i) * (R ^ n * C ^ n * C ^ n) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hRpow hCp.le) hCp.le) (coeff_pos hc _).le
      _ = coeff b c (n + d i) * D ^ n := by unfold D; rw [mul_pow, mul_pow]
      _ ≤ coeff b c (n + d i) * D ^ (n + d i₀) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD.le (by omega)) (coeff_pos hc _).le
      _ ≤ x := (hk (n + d i) hj).le
  have heq : z i₀ = -(∑ i ∈ T, z i) :=
    eq_neg_of_add_eq_zero_left ((Finset.add_sum_erase S z hi₀).trans hzero)
  have hbound : R * x ≤ (T.card : ℝ) * x := by
    calc
      R * x ≤ R * (‖z i₀‖ * C ^ n) := mul_le_mul_of_nonneg_left lead hRpos.le
      _ = R * ‖∑ i ∈ T, z i‖ * C ^ n := by rw [heq, norm_neg, mul_assoc]
      _ ≤ R * (∑ i ∈ T, ‖z i‖) * C ^ n :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (norm_sum_le T z) hRpos.le) hCp.le
      _ = ∑ i ∈ T, R * ‖z i‖ * C ^ n := by rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ ∑ _i ∈ T, x := Finset.sum_le_sum small
      _ = (T.card : ℝ) * x := by simp
  have hlt : (T.card : ℝ) < R := by unfold R; linarith
  exact (not_lt_of_ge hbound) (mul_lt_mul_of_pos_right hlt hx)

end NumberTheory.FrontdoorSpecialisation2.Hyper

end
