import UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.CORE.supplication_01.Field

set_option autoImplicit false
noncomputable section

open Polynomial
open scoped BigOperators

namespace UniversalPrimeMonsterTheorem

/-!
Generic donor models and degree proofs isolated from attack-on-primes/
MonsterTheorem.lean and MonsterTheoremStraightLine.lean at ef1d941149a6a30f3e43a72268bebd41f56a86cb.
No Mersenne or torus imports; original constructors and semantics preserved.
-/

inductive Circuit (K : Type*) where
  | input : Circuit K
  | constant : K → Circuit K
  | add : Circuit K → Circuit K → Circuit K
  | sub : Circuit K → Circuit K → Circuit K
  | mul : Circuit K → Circuit K → Circuit K

namespace Circuit

def polynomial {K : Type*} [Field K] : Circuit K → K[X]
  | input => X
  | constant a => C a
  | add a b => polynomial a + polynomial b
  | sub a b => polynomial a - polynomial b
  | mul a b => polynomial a * polynomial b

def mulDepth {K : Type*} : Circuit K → ℕ
  | input => 0
  | constant _ => 0
  | add a b => max (mulDepth a) (mulDepth b)
  | sub a b => max (mulDepth a) (mulDepth b)
  | mul a b => max (mulDepth a) (mulDepth b) + 1

private theorem pow_mono {a b : ℕ} (h : a ≤ b) :
    (2 : ℕ) ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) h

theorem degree_le {K : Type*} [Field K] (c : Circuit K) :
    c.polynomial.natDegree ≤ 2 ^ c.mulDepth := by
  induction c with
  | input => simp [polynomial, mulDepth]
  | constant a => simp [polynomial, mulDepth]
  | add a b ha hb =>
    change (a.polynomial + b.polynomial).natDegree ≤ 2 ^ max a.mulDepth b.mulDepth
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (ha.trans (pow_mono (le_max_left _ _)))
        (hb.trans (pow_mono (le_max_right _ _))))
  | sub a b ha hb =>
    change (a.polynomial - b.polynomial).natDegree ≤ 2 ^ max a.mulDepth b.mulDepth
    exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le (ha.trans (pow_mono (le_max_left _ _)))
        (hb.trans (pow_mono (le_max_right _ _))))
  | mul a b ha hb =>
    change (a.polynomial * b.polynomial).natDegree ≤ 2 ^ (max a.mulDepth b.mulDepth + 1)
    have h1 := ha.trans (pow_mono (le_max_left a.mulDepth b.mulDepth))
    have h2 := hb.trans (pow_mono (le_max_right a.mulDepth b.mulDepth))
    have h3 := Polynomial.natDegree_mul_le (p := a.polynomial) (q := b.polynomial)
    rw [Nat.pow_succ]
    omega

end Circuit

namespace StraightLine

universe u

inductive Program (K : Type u) : ℕ → Type u
  | input : Program K 1
  | constant {n : ℕ} (prior : Program K n) (a : K) : Program K (n + 1)
  | add {n : ℕ} (prior : Program K n) (i j : Fin n) : Program K (n + 1)
  | sub {n : ℕ} (prior : Program K n) (i j : Fin n) : Program K (n + 1)
  | mul {n : ℕ} (prior : Program K n) (i j : Fin n) : Program K (n + 1)
  | squareSubTwo {n : ℕ} (prior : Program K n) (i : Fin n) : Program K (n + 1)

namespace Program

/-- Polynomial stored in a selected register.  Register zero is always the
newest register. -/
def polynomial {K : Type*} [Field K] :
    {n : ℕ} → Program K n → Fin n → K[X]
  | _, .input, _ => X
  | _, .constant prior a, index =>
      Fin.cases (C a) (fun i => polynomial prior i) index
  | _, .add prior i j, index =>
      Fin.cases (polynomial prior i + polynomial prior j)
        (fun k => polynomial prior k) index
  | _, .sub prior i j, index =>
      Fin.cases (polynomial prior i - polynomial prior j)
        (fun k => polynomial prior k) index
  | _, .mul prior i j, index =>
      Fin.cases (polynomial prior i * polynomial prior j)
        (fun k => polynomial prior k) index
  | _, .squareSubTwo prior i, index =>
      Fin.cases (polynomial prior i * polynomial prior i - C 2)
        (fun k => polynomial prior k) index

/-- Polynomial stored in the newest register. -/
def output {K : Type*} [Field K] : {n : ℕ} → Program K n → K[X]
  | _, .input => X
  | _, .constant _ a => C a
  | _, .add prior i j => polynomial prior i + polynomial prior j
  | _, .sub prior i j => polynomial prior i - polynomial prior j
  | _, .mul prior i j => polynomial prior i * polynomial prior j
  | _, .squareSubTwo prior i =>
      polynomial prior i * polynomial prior i - C 2

/-- Number of multiplication instructions. -/
def mulCount {K : Type*} : {n : ℕ} → Program K n → ℕ
  | _, .input => 0
  | _, .constant prior _ => mulCount prior
  | _, .add prior _ _ => mulCount prior
  | _, .sub prior _ _ => mulCount prior
  | _, .mul prior _ _ => mulCount prior + 1
  | _, .squareSubTwo prior _ => mulCount prior + 1

/-- Every well-typed program contains at least its input register. -/
theorem size_pos {K : Type*} {n : ℕ} (program : Program K n) : 0 < n := by
  cases program <;> omega

/-- Register zero agrees definitionally with `output`. -/
theorem polynomial_zero_eq_output {K : Type*} [Field K]
    {n : ℕ} (program : Program K n) :
    polynomial program ⟨0, size_pos program⟩ = output program := by
  cases program <;> rfl

private theorem two_pow_mono {a b : ℕ} (h : a ≤ b) :
    (2 : ℕ) ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by decide) h

/-- Each multiplication can at most double the largest polynomial degree
already present.  Consequently every register has degree at most `2^m` after
`m` multiplication instructions. -/
theorem polynomial_degree_le {K : Type*} [Field K]
    {n : ℕ} (program : Program K n) (index : Fin n) :
    (polynomial program index).natDegree ≤ 2 ^ mulCount program := by
  induction program with
  | input =>
      have hindex : index = 0 := Fin.eq_zero index
      subst index
      simp [polynomial, mulCount]
  | constant prior a ih =>
      refine Fin.cases ?_ (fun i => ?_) index
      · simp [polynomial, mulCount]
      · simpa [polynomial, mulCount] using ih i
  | add prior i j ih =>
      refine Fin.cases ?_ (fun k => ?_) index
      · change (polynomial prior i + polynomial prior j).natDegree ≤
          2 ^ mulCount prior
        exact (Polynomial.natDegree_add_le _ _).trans
          (max_le (ih i) (ih j))
      · simpa [polynomial, mulCount] using ih k
  | sub prior i j ih =>
      refine Fin.cases ?_ (fun k => ?_) index
      · change (polynomial prior i - polynomial prior j).natDegree ≤
          2 ^ mulCount prior
        exact (Polynomial.natDegree_sub_le _ _).trans
          (max_le (ih i) (ih j))
      · simpa [polynomial, mulCount] using ih k
  | mul prior i j ih =>
      refine Fin.cases ?_ (fun k => ?_) index
      · change (polynomial prior i * polynomial prior j).natDegree ≤
          2 ^ (mulCount prior + 1)
        calc
          (polynomial prior i * polynomial prior j).natDegree ≤
              (polynomial prior i).natDegree +
                (polynomial prior j).natDegree :=
            Polynomial.natDegree_mul_le
          _ ≤ 2 ^ mulCount prior + 2 ^ mulCount prior :=
            Nat.add_le_add (ih i) (ih j)
          _ = 2 ^ (mulCount prior + 1) := by
            rw [Nat.pow_succ]
            omega
      · change (polynomial prior k).natDegree ≤
          2 ^ (mulCount prior + 1)
        exact (ih k).trans (two_pow_mono (Nat.le_succ _))
  | squareSubTwo prior i ih =>
      refine Fin.cases ?_ (fun k => ?_) index
      · change (polynomial prior i * polynomial prior i - C 2).natDegree ≤
          2 ^ (mulCount prior + 1)
        have hmul :
            (polynomial prior i * polynomial prior i).natDegree ≤
              2 ^ (mulCount prior + 1) := by
          calc
            (polynomial prior i * polynomial prior i).natDegree ≤
                (polynomial prior i).natDegree +
                  (polynomial prior i).natDegree :=
              Polynomial.natDegree_mul_le
            _ ≤ 2 ^ mulCount prior + 2 ^ mulCount prior :=
              Nat.add_le_add (ih i) (ih i)
            _ = 2 ^ (mulCount prior + 1) := by
              rw [Nat.pow_succ]
              omega
        exact (Polynomial.natDegree_sub_le _ _).trans
          (max_le hmul (by simp))
      · change (polynomial prior k).natDegree ≤
          2 ^ (mulCount prior + 1)
        exact (ih k).trans (two_pow_mono (Nat.le_succ _))

/-- Degree bound for the program output. -/
theorem output_degree_le {K : Type*} [Field K]
    {n : ℕ} (program : Program K n) :
    (output program).natDegree ≤ 2 ^ mulCount program := by
  rw [← polynomial_zero_eq_output program]
  exact polynomial_degree_le program ⟨0, size_pos program⟩

end Program

end StraightLine

end UniversalPrimeMonsterTheorem
