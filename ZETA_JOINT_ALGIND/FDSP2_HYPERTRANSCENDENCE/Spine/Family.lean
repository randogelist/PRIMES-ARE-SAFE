import FDSP2_HYPERTRANSCENDENCE.Spine.Collection
import FDSP2_HYPERTRANSCENDENCE.Spine.Lags
import FDSP2_HYPERTRANSCENDENCE.Spine.OrdinarySeparation
import FDSP2_HYPERTRANSCENDENCE.Spine.PrimeCriterion
import FDSP2_HYPERTRANSCENDENCE.Spine.Realization

/-! Joining the analytic and arithmetic proofs. There is no exceptional set of
codes. The finite set used below is the support of a proposed relation. -/
noncomputable section
open Filter NumberTheory.Frontdoor
namespace NumberTheory.FrontdoorSpecialisation2.Hyper

variable {b : ℕ} {σ : ℝ} {c : ℕ → ℕ}

variable (ω : Twist)

def twistedRow (b : ℕ) (c : ℕ → ℕ) : Row → ArithmeticFunction ℂ
  | .inl j => ⟨twistedCoeff ω (weightFunction b c) j.h j.t j.m j.l,
      twistedCoeff_zero ω (weightFunction b c) j.h j.t j.m j.l⟩
  | .inr u => rowCoeff b c (.inr u)

/-- First restrict to primes congruent to one, where the multiplier drops
out. Once the jet coefficients vanish the remaining relation is untwisted
on every unit class, so all ordinary characters can be separated. -/
theorem prime_rows_independent (hb : 2 ≤ b) (hc : Admissible b σ c) :
    LinearIndependent ℂ (fun i (p : Nat.Primes) => twistedRow ω b c i p.val) := by
  classical
  apply linearIndependent_iff'.mpr
  intro S a ha
  have hp (p : ℕ) (h : p.Prime) : ∑ i ∈ S, a i * twistedRow ω b c i p = 0 := by
    let ev : (Nat.Primes → ℂ) →+ ℂ :=
      { toFun := fun g => g ⟨p, h⟩
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have heval := congrArg ev ha
    rw [map_sum, map_zero] at heval
    refine Eq.trans (Finset.sum_congr rfl ?_) heval
    intro i _
    rfl
  obtain ⟨M, hM, hm⟩ := commonLevel S
  let Q := M * ω.level
  letI : NeZero Q := ⟨(Nat.mul_pos hM ω.positive).ne'⟩
  have hq : CompatibleLevel S Q := fun u hu => (hm u hu).trans (dvd_mul_right _ _)
  have he (j : Jet) (p : ℕ) :
      twistedRow ω b c (.inl j) p = ω.value p * rowCoeff b c (.inl j) p := rfl
  have hfirst : ∀ p : ℕ, p.Prime → (p : ZMod Q) = 1 →
      ∑ i ∈ S, a i * rowCoeff b c i p = 0 := by
    intro p hprime hres
    have hone := ω.on_one (show ω.level ∣ Q from dvd_mul_left _ _) hres
    refine Eq.trans ?_ (hp p hprime)
    refine Finset.sum_congr rfl ?_
    rintro (j | u) _
    · rw [he, hone, one_mul]
    · rfl
  have hmode := collect_modes_at hb hc hq (1 : (ZMod Q)ˣ) (a := a) hfirst
  have hj := jets_vanish hb hc (S := S) (a := a) hmode
  have hall : VanishesAtPrimes b c S a := by
    intro p hprime
    refine Eq.trans ?_ (hp p hprime)
    refine Finset.sum_congr rfl ?_
    rintro (j | u) hi
    · rw [hj j hi, zero_mul, zero_mul]
    · rfl
  have hfull := collect_modes hb hc hq hall
  rintro (j | u) hi
  · exact hj j hi
  · exact ordinary_vanish hq hfull hj u hi

private theorem shifted_right (h : ℂ) : ∀ᶠ s in rightHalf, 1 < (s+h).re := by
  filter_upwards [re_tendsto.eventually (eventually_gt_atTop (1 - h.re))] with s hs
  rw [Complex.add_re]
  exact sub_lt_iff_lt_add.mp hs

theorem rows_converge (hb : 2 ≤ b) (hc : Admissible b σ c) (i : Row) :
    ConvergesRight (twistedRow ω b c i) := by
  cases i with
  | inl j =>
    filter_upwards [shifted_right j.h] with s hs
    exact mixed_summable ω (weight_entire hb hc) j.h j.t j.m j.l hs
  | inr u =>
    filter_upwards [shifted_right u.h] with s hs
    exact ordinary_summable u hs

abbrev Generator := Jet ⊕ Option Ordinary

def baseGerm (v : Option Ordinary) : RightGerm :=
  v.elim argument (fun u => germ (ordinary u))

def jetGerm (b : ℕ) (c : ℕ → ℕ) (j : Jet) : RightGerm :=
  germ (jetValue ω (weightFunction b c) j)

def family (b : ℕ) (c : ℕ → ℕ) : Generator → RightGerm :=
  Sum.elim (jetGerm ω b c) baseGerm

private def reorder : Generator → Option Row
  | .inl j => some (.inl j)
  | .inr none => none
  | .inr (some u) => some (.inr u)

private theorem reorder_injective : Function.Injective reorder := by
  rintro (j | (_ | u)) (k | (_ | v)) <;> simp [reorder]

theorem family_independent (hb : 2 ≤ b) (hc : Admissible b σ c) :
    AlgebraicIndependent ℂ (family ω b c) := by
  have ha := algebraicIndependent_of_primeCoefficients (twistedRow ω b c)
    (prime_rows_independent ω hb hc)
  let f : Option Row → RightGerm := fun o => o.elim argument (series ∘ twistedRow ω b c)
  have he : family ω b c = f ∘ reorder := by
    funext j
    rcases j with j | (_ | u)
    · change germ (jetValue ω (weightFunction b c) j) =
        germ (LSeries (twistedCoeff ω (weightFunction b c) j.h j.t j.m j.l))
      apply (germ_eq_iff _ _).mpr
      filter_upwards [shifted_right j.h] with s hs
      exact mixed_eval ω (weight_entire hb hc) j.h j.t j.m j.l hs
    · rfl
    · change germ (ordinary u) = germ (LSeries (ordinaryCoeff u))
      apply (germ_eq_iff _ _).mpr
      filter_upwards [shifted_right u.h] with s hs
      exact ordinary_eval u hs
  rw [he]
  exact (series_with_argument (twistedRow ω b c) (rows_converge ω hb hc) ha).comp
    reorder reorder_injective

end NumberTheory.FrontdoorSpecialisation2.Hyper

end
