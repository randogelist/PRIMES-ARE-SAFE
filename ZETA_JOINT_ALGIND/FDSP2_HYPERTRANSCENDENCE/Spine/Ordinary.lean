import FRONTDOOR_SPECIALISATION_2.Endpoint_uncompiled
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Linearity

/-!
# Ordinary shifted Dirichlet series and their derivatives

The coefficient representation absorbs the complex shift and the
derivative order. The zero entry vanishes by convention, including for
the trivial character of conductor one.
-/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Hyper

/-- Data for a generator of the ordinary differential field. -/
structure Ordinary where
  χ : PrimitiveDirichletCharacter
  h : ℂ
  m : ℕ

/-- The derivative of the ordinary L-series evaluated at the shifted argument. -/
def ordinary (u : Ordinary) (s : ℂ) : ℂ :=
  iteratedDeriv u.m (LSeries (fun n : ℕ => u.χ.character n)) (s + u.h)

/-- Coefficients of an ordinary row, with the shift incorporated into the weight. -/
def ordinaryCoeff (u : Ordinary) (n : ℕ) : ℂ :=
  if n = 0 then 0 else
    (-Complex.log n) ^ u.m * u.χ.character n * (n : ℂ) ^ (-u.h)

@[simp] theorem ordinaryCoeff_zero (u : Ordinary) : ordinaryCoeff u 0 = 0 := by
  simp [ordinaryCoeff]

theorem ordinaryCoeff_of_ne_zero (u : Ordinary) {n : ℕ} (hn : n ≠ 0) :
    ordinaryCoeff u n =
      (-Complex.log n) ^ u.m * u.χ.character n * (n : ℂ) ^ (-u.h) :=
  if_neg hn

private theorem ordinary_abscissa (u : Ordinary) {s : ℂ} (hs : 1 < (s + u.h).re) :
    LSeries.abscissaOfAbsConv (fun n : ℕ => u.χ.character n) < (s + u.h).re := by
  rw [DirichletCharacter.absicssaOfAbsConv_eq_one u.χ.modulus_pos.ne' u.χ.character]
  simpa only [EReal.coe_one] using (EReal.coe_lt_coe_iff.mpr hs)

private theorem ordinary_log_weight (f : ℕ → ℂ) (m n : ℕ) :
    (LSeries.logMul^[m] f) n = Complex.log n ^ m * f n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', LSeries.logMul, ih, pow_succ', mul_assoc]

private theorem ordinary_term_eq (u : Ordinary) (s : ℂ) :
    LSeries.term (ordinaryCoeff u) s =
      LSeries.term (((-1 : ℂ) ^ u.m) •
        (LSeries.logMul^[u.m] (fun n : ℕ => u.χ.character n))) (s + u.h) := by
  funext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [LSeries.term_zero]
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn,
    ordinaryCoeff_of_ne_zero u hn, Pi.smul_apply, smul_eq_mul, ordinary_log_weight,
    Complex.cpow_add s u.h (Nat.cast_ne_zero.mpr hn), Complex.cpow_neg,
    ← neg_one_mul (Complex.log (n : ℂ)), mul_pow]
  simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm, mul_left_comm]

/-- Absolute convergence on the shifted right half-plane. -/
theorem ordinary_summable (u : Ordinary) {s : ℂ} (hs : 1 < (s + u.h).re) :
    LSeriesSummable (ordinaryCoeff u) s := by
  have ha : LSeries.abscissaOfAbsConv
      (LSeries.logMul^[u.m] (fun n : ℕ => u.χ.character n)) < (s + u.h).re := by
    rw [LSeries.absicssaOfAbsConv_logPowMul]
    exact ordinary_abscissa u hs
  unfold LSeriesSummable
  rw [ordinary_term_eq]
  exact (LSeriesSummable_of_abscissaOfAbsConv_lt_re ha).smul ((-1 : ℂ) ^ u.m)

/-- Each ordinary row is its normalized L-series on that half-plane. -/
theorem ordinary_eval (u : Ordinary) {s : ℂ} (hs : 1 < (s + u.h).re) :
    ordinary u s = LSeries (ordinaryCoeff u) s := by
  rw [ordinary, LSeries_iteratedDeriv u.m (ordinary_abscissa u hs), ← LSeries_smul]
  exact congrArg (fun f : ℕ → ℂ => ∑' n, f n) (ordinary_term_eq u s).symm

end NumberTheory.FrontdoorSpecialisation2.Hyper

end
