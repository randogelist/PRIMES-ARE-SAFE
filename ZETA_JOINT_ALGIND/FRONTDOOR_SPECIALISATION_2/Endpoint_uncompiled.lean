import Frontdoor.Definitions
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Set.Countable

/-!
# FRONTDOOR_SPECIALISATION_2: Dirichlet L-series linear independence

This file declares the exact specialization target and proves the countable
exceptional-set assembly from a finite-relation-fiber theorem.

The two analytic inputs remain explicit:
* summability of the FRONTDOOR-deformed Dirichlet L-series;
* finiteness of every nontrivial finite-relation fiber.

The second input is the main research obligation. It is intended to follow
from prime-support nondegeneracy, the first nonzero Dirichlet coefficient
asymptotic, and the FRONTDOOR late-digit tail bound.

All declarations in this file are prepared source and are deliberately
uncompiled. No external theorem assumptions are hidden in the source.
-/

noncomputable section

open scoped BigOperators LSeries.notation

namespace NumberTheory.FrontdoorSpecialisation2

/-- A primitive Dirichlet character with its positive modulus retained. -/
structure PrimitiveDirichletCharacter where
  modulus : ℕ
  modulus_pos : 0 < modulus
  character : DirichletCharacter ℂ modulus
  isPrimitive : character.IsPrimitive

instance : Countable PrimitiveDirichletCharacter := by
  classical
  let f : PrimitiveDirichletCharacter → Σ n : ℕ, DirichletCharacter ℂ n :=
    fun χ => ⟨χ.modulus, χ.character⟩
  have hf : Function.Injective f := by
    intro x y h
    cases x
    cases y
    cases h
    rfl
  exact hf.countable

/-- The odd-weight index: a primitive character and an odd argument 2k+1,
with k ≥ 1. -/
structure DirichletLIndex where
  primitive : PrimitiveDirichletCharacter
  weight : ℕ
  weight_pos : 1 ≤ weight

instance : Countable DirichletLIndex := by
  classical
  let f : DirichletLIndex → PrimitiveDirichletCharacter × ℕ :=
    fun i => (i.primitive, i.weight)
  have hf : Function.Injective f := by
    intro x y h
    cases x
    cases y
    cases h
    rfl
  exact hf.countable

/-- The Dirichlet L-value at the odd argument 2k+1+2j. -/
noncomputable def dirichletLValue (i : DirichletLIndex) (j : ℕ) : ℂ :=
  L ↗(i.primitive.character)
    ((2 * i.weight + 1 + 2 * j : ℕ) : ℂ)

/-- Lean's zero-indexed FRONTDOOR digit c j is the mathematical digit c_(j+1),
paired with denominator denom b (j+1). -/
abbrev FrontdoorCode (b : ℕ) (σ : ℝ) :=
  {c : ℕ → ℕ // NumberTheory.Frontdoor.Admissible b σ c}

/-- The jth deformed Dirichlet L-term. The L-value shift is j+1, so the
first variable digit multiplies L(2k+3, chi). -/
noncomputable def dirichletLTerm
    (b : ℕ) (σ : ℝ) (c : FrontdoorCode b σ)
    (i : DirichletLIndex) (j : ℕ) : ℂ :=
  ((c.1 j : ℂ) / (NumberTheory.Frontdoor.denom b (j + 1) : ℂ)) *
    dirichletLValue i (j + 1)

/-- The FRONTDOOR-deformed Dirichlet L-series. -/
noncomputable def dirichletLSeries
    (b : ℕ) (σ : ℝ) (c : FrontdoorCode b σ)
    (i : DirichletLIndex) : ℂ :=
  dirichletLValue i 0 + ∑' j : ℕ, dirichletLTerm b σ c i j

/-- Absolute convergence of every deformed series in one FRONTDOOR family. -/
def DirichletLSeriesSummable (b : ℕ) (σ : ℝ) : Prop :=
  ∀ c : FrontdoorCode b σ, ∀ i : DirichletLIndex,
    Summable (fun j : ℕ => dirichletLTerm b σ c i j)

/-- Add the constant vector 1 to the family of deformed L-series. -/
def dirichletLWithOne
    (b : ℕ) (σ : ℝ) (c : FrontdoorCode b σ) :
    Option DirichletLIndex → ℂ
  | none => 1
  | some i => dirichletLSeries b σ c i

/-- Every nonzero finite linear relation among 1 and the deformed
Dirichlet L-series has only finitely many FRONTDOOR codes as zeros.

This is the principal analytic/arithmetic obligation of the specialization. -/
def DirichletFiniteRelationFibers
    (b : ℕ) (σ : ℝ) (K : Type*)
    [Field K] [Algebra K ℂ] : Prop :=
  ∀ g : Option DirichletLIndex →₀ K, g ≠ 0 →
    {c : FrontdoorCode b σ |
      Finsupp.linearCombination K (dirichletLWithOne b σ c) g = 0}.Finite

/-- Countable exclusion: finite fibers for all nonzero finite relations imply
a co-countable set on which the family, including 1, is linearly independent. -/
theorem exists_coCountable_codes_of_finite_relation_fibers
    (b : ℕ) (σ : ℝ) (K : Type*)
    [Field K] [Algebra K ℂ] [Countable K]
    (hfinite : DirichletFiniteRelationFibers b σ K) :
    ∃ G : Set (FrontdoorCode b σ),
      Set.Countable Gᶜ ∧
      ∀ c ∈ G,
        LinearIndependent K (dirichletLWithOne b σ c) := by
  classical
  let Bad : Set (FrontdoorCode b σ) :=
    ⋃ g : {g : Option DirichletLIndex →₀ K // g ≠ 0},
      {c | Finsupp.linearCombination K (dirichletLWithOne b σ c) g.1 = 0}
  have hBad : Set.Countable Bad := by
    dsimp [Bad]
    exact Set.countable_iUnion (fun g => (hfinite g.1 g.2).countable)
  refine ⟨Badᶜ, ?_, ?_⟩
  · simpa using hBad
  · intro c hc
    rw [linearIndependent_iff]
    intro g hg
    by_contra hne
    have hmem : c ∈ Bad := by
      exact Set.mem_iUnion.mpr ⟨⟨g, hne⟩, hg⟩
    change c ∉ Bad at hc
    exact hc hmem

/-- Exact universal target. It is stated for an arbitrary countable field
embedded in the complex numbers; in particular it can be instantiated with
the countable algebraic closure of the field generated by the original
Dirichlet L-values. -/
def FRONTDOOR_DIRICHLET_L_LINEAR_INDEPENDENCE_TARGET
    (K : Type*) [Field K] [Algebra K ℂ] [Countable K] : Prop :=
  ∀ b σ, 2 ≤ b → 0 < σ → σ < 1 →
    DirichletLSeriesSummable b σ ∧
      ∃ G : Set (FrontdoorCode b σ),
        Set.Countable Gᶜ ∧
        ∀ c ∈ G,
          LinearIndependent K (dirichletLWithOne b σ c)

/-- The public Lean endpoint. The remaining inputs are exactly:
WX_FRONTDOOR_DIRICHLET_L_SERIES_SUMMABILITY and
WX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS.

The finite-fiber input is to be derived from the prime-support lemma, the
first-nonzero Dirichlet coefficient asymptotic, and the FRONTDOOR
late-digit tail estimate. -/
theorem FRONTDOOR_DIRICHLET_L_LINEAR_INDEPENDENCE
    (K : Type*) [Field K] [Algebra K ℂ] [Countable K]
    (hsummable :
      ∀ b σ, 2 ≤ b → 0 < σ → σ < 1 →
        DirichletLSeriesSummable b σ)
    (hfinite :
      ∀ b σ, 2 ≤ b → 0 < σ → σ < 1 →
        DirichletFiniteRelationFibers b σ K) :
    FRONTDOOR_DIRICHLET_L_LINEAR_INDEPENDENCE_TARGET K := by
  intro b σ hb hs ht
  exact
    ⟨hsummable b σ hb hs ht,
      exists_coCountable_codes_of_finite_relation_fibers
        b σ K (hfinite b σ hb hs ht)⟩

end NumberTheory.FrontdoorSpecialisation2
