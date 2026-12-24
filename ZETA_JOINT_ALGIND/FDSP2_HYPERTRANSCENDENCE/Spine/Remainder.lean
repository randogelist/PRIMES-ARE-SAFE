import FDSP2_HYPERTRANSCENDENCE.Spine.Labels
import FDSP2_HYPERTRANSCENDENCE.Spine.Modes
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Ring

/-!
# A uniform bound for the tail of each row

The Taylor expansion of a jet is indexed by the original power of the
weight. The first `j.l` terms vanish. An ordinary row has only its constant
amplitude, so the same estimate includes ordinary rows with cutoff zero.
-/

noncomputable section

open Filter Topology NumberTheory.Frontdoor

namespace NumberTheory.FrontdoorSpecialisation2.Hyper

variable {b : ℕ} {σ : ℝ} {c : ℕ → ℕ}

private def rowFactor (b : ℕ) (c : ℕ → ℕ) (r : ℕ) : Row → ℂ → ℂ
  | .inl j, x => iteratedDeriv j.l (weightFunction b c) ((j.t : ℂ) * x) * x ^ j.l
  | .inr u, _ => charValue u.χ r

private theorem amplitude_hasSum (hb : 2 ≤ b) (hc : Admissible b σ c)
    (r : ℕ) (i : Row) (x : ℂ) :
    HasSum (fun k : ℕ => amplitude b c r i k * x ^ k) (rowFactor b c r i x) := by
  cases i with
  | inl j =>
    have hzero : (∑ k ∈ Finset.range j.l, amplitude b c r (.inl j) k * x ^ k) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hd : k.descFactorial j.l = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hk)
      simp [amplitude, jetFactor, hd]
    rw [← hasSum_nat_add_iff' j.l, hzero, sub_zero, rowFactor]
    refine ((weight_iteratedDeriv_hasSum hb hc j.l ((j.t : ℂ) * x)).mul_right
      (x ^ j.l)).congr_fun ?_
    intro k
    simp only [amplitude, jetFactor, Nat.add_sub_cancel, pow_add, mul_pow]
    ring
  | inr u =>
    rw [rowFactor]
    refine (hasSum_ite_eq (0 : ℕ) (charValue u.χ r)).congr_fun ?_
    intro k
    by_cases hk : k = 0 <;> simp [amplitude, hk]

theorem amplitude_summable (hb : 2 ≤ b) (hc : Admissible b σ c)
    (r : ℕ) (i : Row) :
    Summable (amplitude b c r i) := by
  simpa only [one_pow, mul_one] using (amplitude_hasSum hb hc r i 1).summable

private theorem mode_shift_even (z : ℂ) (m k : ℕ) {n : ℕ} (hn : n ≠ 0) :
    mode (z + 2 * (k : ℂ)) m n = (((n : ℂ) ^ 2)⁻¹) ^ k * mode z m n := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  unfold mode
  rw [show -(z + 2 * (k : ℂ)) = -z + -(2 * (k : ℂ)) by ring,
    Complex.cpow_add _ _ hn', Complex.cpow_neg (n : ℂ) (2 * (k : ℂ)),
    Complex.cpow_mul_nat, Complex.cpow_two, inv_pow]
  ring

private theorem frozenCoeff_factor (b : ℕ) (c : ℕ → ℕ) (r : ℕ) (i : Row)
    {n : ℕ} (hn : n ≠ 0) :
    frozenCoeff b c r i n =
      rowFactor b c r i (((n : ℂ) ^ 2)⁻¹) * mode (rowShift i) (rowOrder i) n := by
  cases i with
  | inr u => rfl
  | inl j =>
    change mixedCoeff (weightFunction b c) j.h j.t j.m j.l n =
      (iteratedDeriv j.l (weightFunction b c) ((j.t : ℂ) * ((n : ℂ) ^ 2)⁻¹) *
        (((n : ℂ) ^ 2)⁻¹) ^ j.l) * mode j.h j.m n
    rw [mixedCoeff_of_ne_zero _ _ _ _ _ hn]
    simp only [mode, div_eq_mul_inv, inv_pow]
    ring

/-- Expansion of a frozen row, including its logarithmic factor and shift. -/
theorem frozenCoeff_hasSum (hb : 2 ≤ b) (hc : Admissible b σ c)
    (r : ℕ) (i : Row) {n : ℕ} (hn : n ≠ 0) :
    HasSum (fun k : ℕ => amplitude b c r i k * mode (exponentAt i k) (rowOrder i) n)
      (frozenCoeff b c r i n) := by
  rw [frozenCoeff_factor b c r i hn]
  refine ((amplitude_hasSum hb hc r i (((n : ℂ) ^ 2)⁻¹)).mul_right
    (mode (rowShift i) (rowOrder i) n)).congr_fun ?_
  intro k
  rw [exponentAt, mode_shift_even _ _ _ hn, mul_assoc]

private theorem tail_mode_norm_le (i : Row) (K k : ℕ) {n : ℕ} (hn : n ≠ 0) :
    ‖mode (exponentAt i (k + K)) (rowOrder i) n‖ ≤
      ‖mode (exponentAt i K) (rowOrder i) n‖ := by
  have he : exponentAt i (k + K) = exponentAt i K + 2 * (k : ℂ) := by
    simp only [exponentAt, Nat.cast_add]
    ring
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hx : ‖((n : ℂ) ^ 2)⁻¹‖ ≤ 1 := by
    rw [norm_inv, norm_pow, Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ h1)
  rw [he, mode_shift_even _ _ _ hn, norm_mul, norm_pow]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)

/-- The first omitted mode bounds the entire tail, up to a constant
independent of the positive integer argument and the scalar multiplier. -/
theorem row_remainder_bound (hb : 2 ≤ b) (hc : Admissible b σ c)
    (r : ℕ) (i : Row) (K : ℕ) {n : ℕ} (hn : n ≠ 0) (a : ℂ) :
    ‖a * (frozenCoeff b c r i n - truncation b c r i K n)‖ ≤
      (∑' k : ℕ, ‖amplitude b c r i (k + K)‖) *
        ‖a * mode (exponentAt i K) (rowOrder i) n‖ := by
  have ha : Summable (fun k : ℕ => ‖amplitude b c r i (k + K)‖) :=
    summable_norm_iff.mpr ((summable_nat_add_iff K).2 (amplitude_summable hb hc r i))
  have hf := (hasSum_nat_add_iff' K).2 (frozenCoeff_hasSum hb hc r i hn)
  unfold truncation
  refine (hf.mul_left a).norm_le_of_bounded
    (ha.hasSum.mul_right ‖a * mode (exponentAt i K) (rowOrder i) n‖) ?_
  intro k
  simp only [norm_mul]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (tail_mode_norm_le i K k hn) (norm_nonneg _)) (norm_nonneg _)

theorem row_remainder (hb : 2 ≤ b) (hc : Admissible b σ c)
    (r : ℕ) (i : Row) (R : ℝ) (l K : ℕ) (hK : R < (exponentAt i K).re) :
    Tendsto (fun n : ℕ => scale R l n *
      (frozenCoeff b c r i n - truncation b c r i K n)) atTop (𝓝 0) := by
  have hm := mode_small R l (exponentAt i K) (rowOrder i) (Or.inl hK)
  have ht := hm.norm.const_mul (∑' k : ℕ, ‖amplitude b c r i (k + K)‖)
  rw [norm_zero, mul_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
  exact row_remainder_bound hb hc r i K hn (scale R l n)

end NumberTheory.FrontdoorSpecialisation2.Hyper

end
