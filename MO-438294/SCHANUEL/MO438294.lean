import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic
/-!
MO-438294: native specialization receiver.  The Schanuel inequality is a
theorem argument until the public 4.34.1 donor can be imported.  This file
must not be advertised as an unconditional proof of the public problem.
Public target: https://lefttosolve.com/p/mo-438294
Donor: OAI.NumberTheory.Transcendence.schanuel, commit 0a7d702ba75d,
independent verification https://math.mit.edu/~drew/schanuel/
-/
noncomputable section
namespace MO438294
open IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

def SchanuelInput : Prop :=
  ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
    (n : Cardinal) ≤ Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)))

def endpoint : Prop :=
  ∀ d : ℕ, 2 ≤ d → Squarefree d →
    AlgebraicIndependent ℚ
      ![(Real.pi : ℂ), Complex.exp ((Real.pi : ℂ) * Complex.I * (Real.sqrt d : ℂ))]

theorem squarefree_sqrt_irrational (d : ℕ) (hd : 2 ≤ d) (hs : Squarefree d) :
    Irrational (Real.sqrt d) := by
  apply irrational_sqrt_natCast_iff.mpr
  rintro ⟨k, hk⟩
  have hdiv : k * k ∣ d := by rw [hk]
  have hu : IsUnit k := hs k hdiv
  have hk1 : k = 1 := Nat.isUnit_iff.mp hu
  simp [hk1] at hk
  omega

def exponents (d : ℕ) : Fin 2 → ℂ :=
  ![(Real.pi : ℂ) * Complex.I * (Real.sqrt d : ℂ), (Real.pi : ℂ) * Complex.I]

def observations (d : ℕ) : Fin 2 → ℂ :=
  ![(Real.pi : ℂ), Complex.exp ((Real.pi : ℂ) * Complex.I * (Real.sqrt d : ℂ))]

theorem exponents_independent (d : ℕ) (hd : 2 ≤ d) (hs : Squarefree d) :
    LinearIndependent ℚ (exponents d) := by
  have hirr := squarefree_sqrt_irrational d hd hs
  have hp : (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
  rw [linearIndependent_fin2]
  refine ⟨?_, ?_⟩
  · simpa [exponents] using hp
  · intro a ha
    have hh : (a : ℂ) * ((Real.pi : ℂ) * Complex.I) =
        ((Real.pi : ℂ) * Complex.I) * (Real.sqrt d : ℂ) := by
      simpa [exponents, Algebra.smul_def] using ha
    have hcast : (a : ℂ) = (Real.sqrt d : ℂ) := by
      apply mul_right_cancel₀ hp
      simpa [mul_comm] using hh
    have hreal : (a : ℝ) = Real.sqrt d := by
      exact_mod_cast hcast
    exact hirr.ne_rat a hreal.symm

theorem sqrt_algebraic (d : ℕ) : IsAlgebraic ℚ (Real.sqrt d : ℂ) := by
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  have hsq : (Real.sqrt d : ℂ) ^ 2 = (d : ℂ) := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ d by positivity)
  rw [hsq]
  exact isAlgebraic_natCast d

theorem I_algebraic : IsAlgebraic ℚ Complex.I := by
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  rw [Complex.I_sq]
  exact (isAlgebraic_one (R := ℚ) (A := ℂ)).neg

/-- Trdeg is unchanged by an algebraic extension. -/
theorem algebraic_trdeg_zero (K L : Type) [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] : Algebra.trdeg K L = 0 := by
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' K L
  letI : IsEmpty ι := hx.isEmpty_iff_isAlgebraic.mpr inferInstance
  rw [← hx.cardinalMk_eq_trdeg]
  simp

/-- A finite family generating a field of full possible transcendence
degree is algebraically independent. -/
theorem independent_of_adjoin_trdeg (v : Fin 2 → ℂ)
    (hv : (2 : Cardinal) ≤ Algebra.trdeg ℚ (adjoin ℚ (Set.range v))) :
    AlgebraicIndependent ℚ v := by
  let K := adjoin ℚ (Set.range v)
  let w : Fin 2 → K := fun i => ⟨v i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  let L := adjoin ℚ (Set.range w)
  have himg : K.val '' Set.range w = Set.range v := by
    ext x
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨w i, ⟨i, rfl⟩, rfl⟩
  have hmap : L.map K.val = K := by
    change (adjoin ℚ (Set.range w)).map K.val = K
    calc
      (adjoin ℚ (Set.range w)).map K.val =
          adjoin ℚ (K.val '' Set.range w) :=
        IntermediateField.adjoin_map ℚ (Set.range w) K.val
      _ = K := congrArg (adjoin ℚ) himg
  have htop : L = ⊤ := by
    apply top_unique
    intro x _
    have hx : (x : ℂ) ∈ L.map K.val := by rw [hmap]; exact x.property
    change ∃ y ∈ L, K.val y = (x : ℂ) at hx
    obtain ⟨y, hy, hyx⟩ := hx
    have he : y = x := Subtype.ext hyx
    simpa [he] using hy
  let A := Algebra.adjoin ℚ (Set.range w)
  letI : Algebra.IsAlgebraic A K := by
    constructor
    intro x
    have hx : x ∈ L := by rw [htop]; trivial
    let y : L := ⟨x, hx⟩
    have hy : IsAlgebraic A y := Algebra.IsAlgebraic.isAlgebraic y
    have hy' := IsAlgebraic.algebraMap (A := K) (S := L) hy
    exact hy'
  have hcard : Cardinal.mk (Fin 2) ≤ Algebra.trdeg ℚ K := by
    simpa [K] using hv
  have hw := (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℚ w hcard)
  have hi := (isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mp hw).1
  have hm := hi.map' (f := K.val) K.val.injective
  change AlgebraicIndependent ℚ v at hm
  exact hm

/-- Exact reduction to the rank-two input, with no numerical approximation. -/
theorem MO_438294_from_schanuel (hS : SchanuelInput) : endpoint := by
  intro d hd hs
  let v := observations d
  let z := exponents d
  let K := adjoin ℚ (Set.range v)
  let E := algebraicClosure K ℂ
  let F := adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z))
  have hp : (Real.pi : ℂ) ∈ K := subset_adjoin ℚ _ ⟨0, rfl⟩
  have he : Complex.exp ((Real.pi : ℂ) * Complex.I * (Real.sqrt d : ℂ)) ∈ K :=
    subset_adjoin ℚ _ ⟨1, rfl⟩
  have hpE : (Real.pi : ℂ) ∈ E := by
    apply mem_algebraicClosure_iff.mpr
    exact isAlgebraic_algebraMap (R := K) (A := ℂ) ⟨_, hp⟩
  have heE : Complex.exp ((Real.pi : ℂ) * Complex.I * (Real.sqrt d : ℂ)) ∈ E := by
    apply mem_algebraicClosure_iff.mpr
    exact isAlgebraic_algebraMap (R := K) (A := ℂ) ⟨_, he⟩
  have hiE : Complex.I ∈ E := mem_algebraicClosure_iff.mpr (I_algebraic.tower_top K)
  have hsE : (Real.sqrt d : ℂ) ∈ E :=
    mem_algebraicClosure_iff.mpr ((sqrt_algebraic d).tower_top K)
  have hle : F ≤ E.restrictScalars ℚ := by
    apply adjoin_le_iff.mpr
    rintro x (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · fin_cases j
      · exact E.mul_mem (E.mul_mem hpE hiE) hsE
      · exact E.mul_mem hpE hiE
    · fin_cases j
      · exact heE
      · change Complex.exp ((Real.pi : ℂ) * Complex.I) ∈ E
        rw [Complex.exp_pi_mul_I]
        exact E.neg_mem E.one_mem
  have hrank : (2 : Cardinal) ≤ Algebra.trdeg ℚ F := hS 2 z (exponents_independent d hd hs)
  have hinj := trdeg_le_of_injective (IntermediateField.inclusion hle)
      (IntermediateField.inclusion hle).injective
  have hzero : Algebra.trdeg K E = 0 := algebraic_trdeg_zero K E
  have htower := trdeg_add_eq ℚ K (A := E)
  rw [hzero, add_zero] at htower
  have hK : (2 : Cardinal) ≤ Algebra.trdeg ℚ K := by
    rw [htower]
    exact hrank.trans hinj
  exact independent_of_adjoin_trdeg v hK

#print axioms squarefree_sqrt_irrational
#print axioms exponents_independent
#print axioms independent_of_adjoin_trdeg
#print axioms MO_438294_from_schanuel
end MO438294
