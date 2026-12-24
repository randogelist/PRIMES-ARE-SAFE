import FDSP2_HYPERTRANSCENDENCE.Spine.ModeSeparation
import FDSP2_HYPERTRANSCENDENCE.Spine.Remainder
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Linarith

/-! A finite truncation suffices to extract any prescribed complex exponent
and logarithmic degree, even when many shifts produce the same exponent. -/

noncomputable section
open Filter Topology
open scoped Classical
namespace NumberTheory.FrontdoorSpecialisation2.Hyper

private theorem exponent_re (i : Row) (k : ℕ) :
    (exponentAt i k).re = (rowShift i).re + 2 * (k : ℝ) := by
  simp [exponentAt, Complex.mul_re]

private theorem common_cutoff (S : Finset Row) (R : ℝ) :
    ∃ K : ℕ, ∀ i ∈ S, R < (exponentAt i K).re := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert j S _ ih =>
    obtain ⟨K, hK⟩ := ih
    obtain ⟨L, hL⟩ := exists_nat_gt (R - (rowShift j).re)
    refine ⟨K + L, ?_⟩
    intro i hi
    rw [exponent_re, Nat.cast_add]
    rcases Finset.mem_insert.mp hi with rfl | hs
    · linarith [show 0 ≤ (K : ℝ) from Nat.cast_nonneg K,
        show 0 ≤ (L : ℝ) from Nat.cast_nonneg L]
    · have h := hK i hs
      rw [exponent_re] at h
      linarith [show 0 ≤ (L : ℝ) from Nat.cast_nonneg L]

private def key (i : Row) (k : ℕ) : ℂ × ℕ := (exponentAt i k, rowOrder i)

private def bucket (b : ℕ) (c : ℕ → ℕ) (r K : ℕ) (i : Row) (x : ℂ × ℕ) : ℂ :=
  ∑ k ∈ Finset.range K, if key i k = x then amplitude b c r i k else 0

private theorem bucket_eq (b : ℕ) (c : ℕ → ℕ) (r K : ℕ) (i : Row) (z : ℂ) (m : ℕ)
    (hK : z.re < (exponentAt i K).re) :
    bucket b c r K i (z,m) = atExponent b c r z m i := by
  unfold atExponent
  rw [tsum_eq_sum (s := Finset.range K)]
  · simp only [bucket, key, Prod.mk.injEq]
  · intro k hk
    have hle : (K : ℝ) ≤ k := by exact_mod_cast (Nat.le_of_not_gt (Finset.mem_range.not.mp hk))
    refine if_neg fun h => ?_
    have he := congrArg Complex.re h.1
    rw [exponent_re] at he hK
    linarith

private theorem bucket_expansion (b : ℕ) (c : ℕ → ℕ) (r K : ℕ) (i : Row)
    (T : Finset (ℂ × ℕ)) (ht : ∀ k ∈ Finset.range K, key i k ∈ T) (n : ℕ) :
    (∑ x ∈ T, bucket b c r K i x * mode x.1 x.2 n) = truncation b c r i K n := by
  simp only [bucket, Finset.sum_mul]
  rw [Finset.sum_comm]
  unfold truncation
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.sum_eq_single_of_mem (key i k) (ht k hk)]
  · simp [key]
  · intro x _ h
    rw [if_neg (Ne.symm h), zero_mul]

private theorem frozen_eq {S : Finset Row} {Q : ℕ} [NeZero Q]
    (hq : CompatibleLevel S Q) (b : ℕ) (c : ℕ → ℕ) (r : (ZMod Q)ˣ)
    {n : ℕ} (hp : n.Prime) (hr : (n : ZMod Q) = (r : ZMod Q))
    (i : Row) (hi : i ∈ S) :
    frozenCoeff b c (r : ZMod Q).val i n = rowCoeff b c i n := by
  cases i with
  | inl j => rfl
  | inr u =>
    change charValue u.χ (r : ZMod Q).val * mode u.h u.m n = ordinaryCoeff u n
    rw [← charValue_eq_unit u.χ (hq u hi) r hr, ordinaryCoeff_of_ne_zero u hp.ne_zero]
    unfold charValue mode
    ring

private theorem finite_expansion (b : ℕ) (c : ℕ → ℕ) (r K : ℕ)
    (S : Finset Row) (a : Row → ℂ) (T : Finset (ℂ × ℕ))
    (ht : ∀ i ∈ S, ∀ k ∈ Finset.range K, key i k ∈ T) (n : ℕ) :
    (∑ x ∈ T, (∑ i ∈ S, a i * bucket b c r K i x) * mode x.1 x.2 n) =
      ∑ i ∈ S, a i * truncation b c r i K n := by
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.mul_sum, bucket_expansion b c r K i T (ht i hi) n]

/-- Separate modes using only the primes in a specified unit class. -/
theorem collect_modes_at {b : ℕ} {σ : ℝ} {c : ℕ → ℕ}
    (hb : 2 ≤ b) (hc : NumberTheory.Frontdoor.Admissible b σ c)
    {S : Finset Row} {a : Row → ℂ} {Q : ℕ} [NeZero Q]
    (hq : CompatibleLevel S Q) (r : (ZMod Q)ˣ)
    (hp : ∀ p : ℕ, p.Prime → (p : ZMod Q) = (r : ZMod Q) →
      ∑ i ∈ S, a i * rowCoeff b c i p = 0) :
    ∀ z : ℂ, ∀ m : ℕ, ∑ i ∈ S, a i * atExponent b c (r : ZMod Q).val z m i = 0 := by
  intro z m
  obtain ⟨K, hK⟩ := common_cutoff S z.re
  let T := insert (z,m) (S.biUnion fun i => (Finset.range K).image (key i))
  have ht (i : Row) (hi : i ∈ S) (k : ℕ) (hk : k ∈ Finset.range K) : key i k ∈ T :=
    Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨i, hi, Finset.mem_image_of_mem (key i) hk⟩)
  let u := (r : ZMod Q).val
  let v (x : ℂ × ℕ) := ∑ i ∈ S, a i * bucket b c u K i x
  have eq : v (z,m) = ∑ i ∈ S, a i * atExponent b c u z m i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [bucket_eq b c u K i z m (hK i hi)]
  change (∑ i ∈ S, a i * atExponent b c u z m i) = 0
  rw [← eq]
  refine modes_vanish r.isUnit T v z.re ?_ (z,m) (Finset.mem_insert_self _ _) le_rfl
  intro R hR l ε hε
  let err (i : Row) (n : ℕ) := a i * (scale R l n *
    (frozenCoeff b c u i n - truncation b c u i K n))
  have hlim : Tendsto (fun n => ∑ i ∈ S, err i n) atTop (𝓝 0) := by
    have H (i : Row) (hi : i ∈ S) : Tendsto (err i) atTop (𝓝 0) := by
      simpa only [err, mul_zero] using
        (row_remainder hb hc u i R l K (hR.trans_lt (hK i hi))).const_mul (a i)
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum (f := err) (a := fun _ => (0 : ℂ)) S H)
  filter_upwards [hlim.norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < ε by simpa using hε))]
    with n hn
  intro hprime hr
  have E : (∑ i ∈ S, err i n) =
      -(scale R l n * (∑ x ∈ T, v x * mode x.1 x.2 n)) := by
    dsimp only [v]
    rw [finite_expansion b c u K S a T ht n]
    calc
      _ = scale R l n * ((∑ i ∈ S, a i * rowCoeff b c i n) -
            ∑ i ∈ S, a i * truncation b c u i K n) := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          unfold err
          rw [← frozen_eq hq b c r hprime hr i hi]
          unfold u
          ring
      _ = _ := by rw [hp n hprime hr, zero_sub, mul_neg]
  change ‖∑ i ∈ S, err i n‖ < ε at hn
  rw [E, norm_neg] at hn
  exact hn.le

/-- Every coefficient of a finite prime relation vanishes separately. -/
theorem collect_modes {b : ℕ} {σ : ℝ} {c : ℕ → ℕ}
    (hb : 2 ≤ b) (hc : NumberTheory.Frontdoor.Admissible b σ c)
    {S : Finset Row} {a : Row → ℂ} {Q : ℕ} [NeZero Q]
    (hq : CompatibleLevel S Q) (hp : VanishesAtPrimes b c S a) :
    VanishesByMode b c S a Q :=
  fun r => collect_modes_at hb hc hq r (fun p h _ => hp p h)

end NumberTheory.FrontdoorSpecialisation2.Hyper

end
