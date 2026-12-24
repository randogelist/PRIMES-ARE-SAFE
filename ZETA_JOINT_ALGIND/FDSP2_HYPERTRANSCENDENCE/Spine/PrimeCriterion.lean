import FDSP2_HYPERTRANSCENDENCE.Spine.PrimeLeibniz
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
# Prime coefficients detect algebraic independence

A polynomial relation among arithmetic functions can be differentiated in
every prime coordinate. At each coefficient, induction eliminates all terms
from proper divisors. Linear independence on the primes then forces every
evaluated partial derivative to vanish. Descent on degree finishes the proof.
-/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Hyper

open MvPolynomial

private abbrev PrimeAF := ArithmeticFunction ℂ

private def coeffAt (n : ℕ) : PrimeAF →+ ℂ where
  toFun a := a n
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem leading_mul (a b : PrimeAF) (n : ℕ) (hl : ∀ m < n, a m = 0) :
    (a * b) n = a n * b 1 := by
  by_cases hn : n = 0
  · simp [hn]
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal fun i j => a i * b j,
    Finset.sum_eq_single_of_mem n (Nat.mem_divisors_self n hn)]
  · rw [Nat.div_self (Nat.pos_of_ne_zero hn)]
  · intro i hi hne
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.dvd_of_mem_divisors hi)
    rw [hl i (lt_of_le_of_ne hle hne), zero_mul]

variable {ι : Type*}

private theorem prime_chain [Fintype ι] (f : ι → PrimeAF)
    (D : PrimeAF →ₗ[ℂ] PrimeAF) (hd : ∀ a b, D (a * b) = a * D b + b * D a)
    (P : MvPolynomial ι ℂ) :
    D (aeval f P) = ∑ i, aeval f (pderiv i P) * D (f i) := by
  classical
  have hone : D 1 = 0 := by
    have he : D 1 + 0 = D 1 + D 1 := by
      simpa only [one_mul, add_zero] using hd 1 1
    exact (add_left_cancel he).symm
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [aeval_C, Algebra.algebraMap_eq_smul_one, map_smul, hone,
      smul_zero, pderiv_C, map_zero, zero_mul, Finset.sum_const_zero]
  | add P Q ihP ihQ =>
    simp only [map_add, ihP, ihQ, add_mul, Finset.sum_add_distrib]
  | mul_X P j ih =>
    simp only [pderiv_mul, map_add, map_mul, aeval_X, add_mul, Finset.sum_add_distrib]
    rw [hd, ih, add_comm, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl ?_
      intro i _
      ac_rfl
    · rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
      · rw [pderiv_X_self, map_one, mul_one]
      · intro i _ hne
        rw [pderiv_X_of_ne (Ne.symm hne), map_zero, mul_zero, zero_mul]

private theorem vanish_partials [Fintype ι] (f : ι → PrimeAF)
    (h : LinearIndependent ℂ (fun i (p : Nat.Primes) => f i p.val))
    (P : MvPolynomial ι ℂ) (he : aeval f P = 0) :
    ∀ i, aeval f (pderiv i P) = 0 := by
  classical
  have hz : ∀ n : ℕ, ∀ i, aeval f (pderiv i P) n = 0 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      have hsum : ∑ i, aeval f (pderiv i P) n •
          (fun p : Nat.Primes => f i p.val) = 0 := by
        funext p
        obtain ⟨D, hd, h1⟩ := primeLeibniz p
        have hc := prime_chain f D hd P
        rw [he, map_zero] at hc
        have ht := congrArg (coeffAt n) hc.symm
        rw [map_sum, map_zero] at ht
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        refine Eq.trans (Finset.sum_congr rfl ?_) ht
        intro j _
        change _ = (aeval f (pderiv j P) * D (f j)) n
        rw [leading_mul (aeval f (pderiv j P)) (D (f j)) n
          (fun m hlt => ih m hlt j), h1]
      intro i
      exact (linearIndependent_iff'.mp h Finset.univ
        (fun j => aeval f (pderiv j P) n) hsum i (Finset.mem_univ i))
  intro i
  exact ArithmeticFunction.ext fun n => hz n i

private theorem constant_of_partials (P : MvPolynomial ι ℂ)
    (hp : ∀ i, pderiv i P = 0) : P = C (coeff 0 P) := by
  classical
  apply MvPolynomial.ext
  intro m
  by_cases hm : m = 0
  · simp [hm]
  have hex : ∃ i, m i ≠ 0 := by
    by_contra h
    apply hm
    exact Finsupp.ext fun i => by
      by_contra hi
      exact h ⟨i, hi⟩
  obtain ⟨i, hi⟩ := hex
  have hc := coeff_pderiv (i := i) P (m - Finsupp.single i 1)
  rw [hp i, coeff_zero, Finsupp.sub_add_single_one_cancel hi] at hc
  rw [coeff_C_of_ne_zero hm]
  refine (mul_eq_zero.mp hc.symm).resolve_right ?_
  rw [← Nat.cast_one (R := ℂ), ← Nat.cast_add]
  exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)

private theorem relation_degree [Fintype ι] (f : ι → PrimeAF)
    (h : LinearIndependent ℂ (fun i (p : Nat.Primes) => f i p.val))
    (d : ℕ) (P : MvPolynomial ι ℂ)
    (hb : ∀ m ∈ P.support, (m.sum fun _ e => e) < d)
    (he : aeval f P = 0) : P = 0 := by
  classical
  induction d generalizing P with
  | zero =>
    apply MvPolynomial.ext
    intro m
    rw [coeff_zero]
    by_contra hm
    exact (Nat.not_lt_zero _) (hb m (mem_support_iff.mpr hm))
  | succ d ih =>
    have hp : ∀ i, pderiv i P = 0 := by
      intro i
      refine ih (pderiv i P) ?_ (vanish_partials f h P he i)
      intro m hm
      have hm' : m + Finsupp.single i 1 ∈ P.support := by
        apply mem_support_iff.mpr
        intro hz
        apply mem_support_iff.mp hm
        rw [coeff_pderiv, hz, zero_mul]
      have hlt := hb _ hm'
      rw [Finsupp.sum_add_index' (h := fun (_ : ι) (e : ℕ) => e)
            (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index (h := fun (_ : ι) (e : ℕ) => e) rfl] at hlt
      exact Nat.lt_of_succ_lt_succ hlt
    have hc := constant_of_partials P hp
    rw [hc, aeval_C] at he
    have hz : coeff 0 P = 0 := by
      have h1 := congrArg (fun a : PrimeAF => a 1) he
      simpa [ArithmeticFunction.algebraMap_apply_one] using h1
    exact hc.trans (by rw [hz, map_zero])

/-- Linear independence of the prime coefficient functions implies algebraic
independence in the complex algebra of Dirichlet convolution, for any index type. -/
theorem algebraicIndependent_of_primeCoefficients (f : ι → ArithmeticFunction ℂ)
    (h : LinearIndependent ℂ (fun i (p : Nat.Primes) => f i p.val)) :
    AlgebraicIndependent ℂ f := by
  classical
  apply algebraicIndependent_of_finite_type
  intro t ht
  letI := ht.fintype
  apply algebraicIndependent_iff.mpr
  intro P he
  refine relation_degree (fun i : t => f i)
    (h.comp (fun i : t => i.val) Subtype.val_injective)
    (P.totalDegree + 1) P ?_ he
  intro m hm
  exact Nat.lt_succ_of_le (MvPolynomial.le_totalDegree hm)

end NumberTheory.FrontdoorSpecialisation2.Hyper

end
