import FDSP2_HYPERTRANSCENDENCE.Spine.Field
import FRONTDOOR_SPECIALISATION_2.Endpoint_uncompiled
import Mathlib.Analysis.Real.Cardinality

/-!
# FDSP₂ hypertranscendence

This file is a source candidate for the Irrationality-operator project.
It has not been submitted to a worker.

Fix a single admissible digit sequence. Let A(z) = 1 + ∑ⱼ cⱼ z^(j+1)/q_(j+1)
with the zero-based Lean digit convention. For fixed χ put
F(s,t) = ∑ₙ χ(n) A(t/n²) n^(-s). The zeta case has multiplier one.
A Jet indexes ∂s^m ∂t^l F(s+h,t) at t > 0. The coefficient field is generated
over ℂ by s and every derivative of every complex translate of a primitive
Dirichlet L-function. See Spine.Labels, Spine.Family and Spine.Field.

The domain witness in the statement is derived from admissibility. It is not
an input to the theorem. No numerical specialization in s is asserted.
-/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Hyper
open NumberTheory.Frontdoor

/-- A fixed multiplier satisfying the explicit bound and residue condition
in Twist suffices. The two specializations below construct it directly. -/
theorem FDSP2_HYPERTRANSCENDENCE_TWIST
    (ω : Twist) (b : ℕ) (σ : ℝ) (c : FrontdoorCode b σ) (hb : 2 ≤ b) :
    letI : IsDomain (Generated ω b c.val) := generated_domain ω hb c.property
    AlgebraicIndependent (coefficientField ω b c.val) (jetInField ω b c.val) := by
  letI : IsDomain (Generated ω b c.val) := generated_domain ω hb c.property
  exact fraction_independent ω (family_independent ω hb c.property)

/-- One fixed primitive character in the deformed series. All primitive
characters are included in the ordinary coefficient field. -/
theorem FDSP2_HYPERTRANSCENDENCE_CHARACTER
    (χ : PrimitiveDirichletCharacter)
    (b : ℕ) (σ : ℝ) (c : FrontdoorCode b σ) (hb : 2 ≤ b) :
    letI : IsDomain (Generated (characterTwist χ) b c.val) :=
      generated_domain (characterTwist χ) hb c.property
    AlgebraicIndependent (coefficientField (characterTwist χ) b c.val)
      (jetInField (characterTwist χ) b c.val) :=
  FDSP2_HYPERTRANSCENDENCE_TWIST (characterTwist χ) b σ c hb

/-- All indexed mixed derivatives of the zeta deformation are algebraically
independent over the ordinary shifted L-function field. -/
theorem FDSP2_HYPERTRANSCENDENCE
    (b : ℕ) (σ : ℝ) (c : FrontdoorCode b σ) (hb : 2 ≤ b) :
    letI : IsDomain (Generated untwisted b c.val) := generated_domain untwisted hb c.property
    AlgebraicIndependent (coefficientField untwisted b c.val) (jetInField untwisted b c.val) :=
  FDSP2_HYPERTRANSCENDENCE_TWIST untwisted b σ c hb

/-- Right-half-plane formulation before taking fractions. -/
theorem FDSP2_HYPERTRANSCENDENCE_GERMS
    (b : ℕ) (σ : ℝ) (c : FrontdoorCode b σ) (hb : 2 ≤ b) :
    AlgebraicIndependent ℂ
      (Sum.elim (fun j => germ (jetValue untwisted (weightFunction b c.val) j)) baseGerm) :=
  family_independent untwisted hb c.property

/-- The coordinate and the ordinary shifted L-derivatives as a subfamily.
The option label none is the coordinate, and some u is the derivative
with character, shift and order recorded in u. -/
theorem FDSP2_ORDINARY_DERIVATIVES_WITH_ARGUMENT
    (b : ℕ) (σ : ℝ) (c : FrontdoorCode b σ) (hb : 2 ≤ b) :
    AlgebraicIndependent ℂ baseGerm :=
  (family_independent untwisted hb c.property).comp
    (Sum.inr : Option Ordinary → Generator) Sum.inr_injective

/-- Every allowed base and parameter has an admissible code. This uses the
same alphabet and code type as the original FDSP₂ endpoint. -/
def onesCode (b : ℕ) (σ : ℝ) (hb : 2 ≤ b) : FrontdoorCode b σ :=
  ⟨fun _ => 1, fun j => ⟨le_rfl, (show (1 : ℕ) ≤ 2 by decide).trans
    (alphabet_ge_two_of_cutoff b σ j (cubic_cutoff b hb j))⟩⟩

/-- Concrete instantiation of the ordinary subfamily with no free premises. -/
theorem ordinary_with_argument : AlgebraicIndependent ℂ baseGerm :=
  FDSP2_ORDINARY_DERIVATIVES_WITH_ARGUMENT 2 1 (onesCode 2 1 le_rfl) le_rfl

/-- Already the unshifted positive dilations, with all of their argument
derivatives, give a family indexed by a continuum of parameters. -/
def dilationJet (x : Set.Ioi (0 : ℝ) × ℕ) : Jet :=
  ⟨0, x.1.val, x.1.property, x.2, 0⟩

theorem dilationJet_injective : Function.Injective dilationJet := by
  intro x y he
  exact Prod.ext (Subtype.ext (congrArg Jet.t he)) (congrArg Jet.m he)

theorem FDSP2_CONTINUUM_DILATIONS
    (b : ℕ) (σ : ℝ) (c : FrontdoorCode b σ) (hb : 2 ≤ b) :
    letI : IsDomain (Generated untwisted b c.val) := generated_domain untwisted hb c.property
    Cardinal.mk (Set.Ioi (0 : ℝ)) = Cardinal.continuum ∧
    AlgebraicIndependent (coefficientField untwisted b c.val)
      (jetInField untwisted b c.val ∘ dilationJet) := by
  letI : IsDomain (Generated untwisted b c.val) := generated_domain untwisted hb c.property
  exact ⟨Cardinal.mk_Ioi_real 0,
    (FDSP2_HYPERTRANSCENDENCE b σ c hb).comp dilationJet dilationJet_injective⟩

end NumberTheory.FrontdoorSpecialisation2.Hyper

end
