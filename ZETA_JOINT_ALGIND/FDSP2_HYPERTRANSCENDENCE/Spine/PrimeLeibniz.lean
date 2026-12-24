import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Tactic.Ring

/-!
# A prime coordinate derivation for Dirichlet convolution

Multiplication by the point mass at a prime shifts the corresponding exponent
up by one. Factoring that point mass out of the Euler derivation gives the
ordinary partial derivative in this prime coordinate.
-/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Hyper

private def primeMass (p : Nat.Primes) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = p.val then 1 else 0, if_neg p.property.ne_zero.symm⟩

private theorem primeMass_apply (p : Nat.Primes) (n : ℕ) :
    primeMass p n = if n = p.val then 1 else 0 := rfl

private theorem primeMass_mul_at_mul (p : Nat.Primes) (f : ArithmeticFunction ℂ) (n : ℕ) :
    (primeMass p * f) (p.val * n) = f n := by
  by_cases hn : n = 0
  · simp [hn]
  have hp : p.val ∈ (p.val * n).divisors :=
    Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, mul_ne_zero p.property.ne_zero hn⟩
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal fun a b => primeMass p a * f b,
    Finset.sum_eq_single_of_mem p.val hp]
  · rw [primeMass_apply, if_pos rfl, one_mul, Nat.mul_div_cancel_left _ p.property.pos]
  · intro i _ hi
    rw [primeMass_apply, if_neg hi, zero_mul]

private theorem primeMass_mul_of_not_dvd (p : Nat.Primes) (f : ArithmeticFunction ℂ)
    {n : ℕ} (hn : ¬ p.val ∣ n) : (primeMass p * f) n = 0 := by
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal fun a b => primeMass p a * f b]
  refine Finset.sum_eq_zero ?_
  intro i hi
  have hne : i ≠ p.val := by
    intro he
    subst i
    exact hn (Nat.dvd_of_mem_divisors hi)
  rw [primeMass_apply, if_neg hne, zero_mul]

private theorem primeMass_cancel (p : Nat.Primes) {f g : ArithmeticFunction ℂ}
    (h : primeMass p * f = primeMass p * g) : f = g := by
  apply ArithmeticFunction.ext
  intro n
  rw [← primeMass_mul_at_mul p f n, h, primeMass_mul_at_mul]

private def primeEuler (p : Nat.Primes) (f : ArithmeticFunction ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => (n.factorization p.val : ℂ) * f n, by simp⟩

private theorem primeEuler_apply (p : Nat.Primes) (f : ArithmeticFunction ℂ) (n : ℕ) :
    primeEuler p f n = (n.factorization p.val : ℂ) * f n := rfl

private theorem primeEuler_mul (p : Nat.Primes) (f g : ArithmeticFunction ℂ) :
    primeEuler p (f * g) = f * primeEuler p g + primeEuler p f * g := by
  apply ArithmeticFunction.ext
  intro n
  simp only [primeEuler_apply, ArithmeticFunction.add_apply, ArithmeticFunction.mul_apply,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i hi
  obtain ⟨ha, hb⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal hi
  have he := (Nat.mem_divisorsAntidiagonal.mp hi).1
  rw [← he, Nat.factorization_mul ha hb, Finsupp.add_apply, Nat.cast_add]
  ring

private def primePartial (p : Nat.Primes) : ArithmeticFunction ℂ →ₗ[ℂ] ArithmeticFunction ℂ where
  toFun f := ⟨fun n => primeEuler p f (p.val * n), by simp⟩
  map_add' f g := by
    apply ArithmeticFunction.ext
    intro n
    change primeEuler p (f + g) (p.val * n) =
      primeEuler p f (p.val * n) + primeEuler p g (p.val * n)
    simp only [primeEuler_apply, ArithmeticFunction.add_apply, mul_add]
  map_smul' c f := by
    apply ArithmeticFunction.ext
    intro n
    change primeEuler p (c • f) (p.val * n) = c • primeEuler p f (p.val * n)
    simp only [primeEuler_apply, ArithmeticFunction.smul_map, smul_eq_mul]
    exact mul_left_comm _ _ _

private theorem primeMass_mul_primePartial (p : Nat.Primes) (f : ArithmeticFunction ℂ) :
    primeMass p * primePartial p f = primeEuler p f := by
  apply ArithmeticFunction.ext
  intro n
  by_cases hn : p.val ∣ n
  · obtain ⟨k, rfl⟩ := hn
    change (primeMass p * primePartial p f) (p.val * k) = primePartial p f k
    exact primeMass_mul_at_mul p (primePartial p f) k
  · rw [primeMass_mul_of_not_dvd p _ hn, primeEuler_apply,
      Nat.factorization_eq_zero_of_not_dvd hn, Nat.cast_zero, zero_mul]

/-- Every prime coefficient is evaluation at one of a complex-linear
derivation of the Dirichlet convolution algebra. -/
theorem primeLeibniz (p : Nat.Primes) :
    ∃ D : ArithmeticFunction ℂ →ₗ[ℂ] ArithmeticFunction ℂ,
      (∀ f g, D (f * g) = f * D g + g * D f) ∧ (∀ f, D f 1 = f p.val) := by
  refine ⟨primePartial p, ?_, ?_⟩
  · intro f g
    apply primeMass_cancel p
    rw [primeMass_mul_primePartial, primeEuler_mul, mul_add,
      mul_left_comm (primeMass p) f, mul_left_comm (primeMass p) g,
      primeMass_mul_primePartial, primeMass_mul_primePartial,
      mul_comm (primeEuler p f) g]
  · intro f
    change primeEuler p f (p.val * 1) = f p.val
    rw [primeEuler_apply, mul_one, p.property.factorization_self, Nat.cast_one, one_mul]

end NumberTheory.FrontdoorSpecialisation2.Hyper

end
