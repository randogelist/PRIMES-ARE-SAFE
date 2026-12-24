import FRONTDOOR_SPECIALISATION_2.Endpoint_uncompiled
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Separating primitive characters at a common level

The conductor of the lift recovers the original level. Injectivity at that
level then lets us use Dedekind's independence of distinct monoid characters
on the unit group. All calculations with natural representatives include
the case of the trivial character of conductor one.
-/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Hyper

def charValue (χ : PrimitiveDirichletCharacter) (n : ℕ) : ℂ :=
  χ.character (n : ZMod χ.modulus)

/-- Every finite list of conductors divides a common positive level. -/
theorem exists_character_level (S : Finset PrimitiveDirichletCharacter) :
    ∃ Q : ℕ, 0 < Q ∧ ∀ χ ∈ S, χ.modulus ∣ Q := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, Nat.one_pos, by simp⟩
  | @insert χ S _ ih =>
    obtain ⟨Q, hQ, hd⟩ := ih
    refine ⟨χ.modulus * Q, Nat.mul_pos χ.modulus_pos hQ, ?_⟩
    intro ψ hψ
    rcases Finset.mem_insert.mp hψ with rfl | hs
    · exact dvd_mul_right _ _
    · exact (hd ψ hs).trans (dvd_mul_left _ _)

abbrev PrimitiveAt (Q : ℕ) :=
  {χ : PrimitiveDirichletCharacter // χ.modulus ∣ Q}

variable {Q : ℕ}

def charLift (χ : PrimitiveAt Q) : DirichletCharacter ℂ Q :=
  DirichletCharacter.changeLevel χ.property χ.val.character

theorem charLift_injective (Q : ℕ) [NeZero Q] :
    Function.Injective (charLift (Q := Q)) := by
  intro χ ψ he
  have hc : χ.val.modulus = ψ.val.modulus := by
    calc
      χ.val.modulus = χ.val.character.conductor :=
        ((DirichletCharacter.isPrimitive_def _).mp χ.val.isPrimitive).symm
      _ = (charLift χ).conductor :=
        (DirichletCharacter.conductor_changeLevel χ.val.character χ.property).symm
      _ = (charLift ψ).conductor := by rw [he]
      _ = ψ.val.character.conductor :=
        DirichletCharacter.conductor_changeLevel ψ.val.character ψ.property
      _ = ψ.val.modulus := ψ.val.isPrimitive
  rcases χ with ⟨⟨m, hm, ρ, hρ⟩, hd⟩
  rcases ψ with ⟨⟨n, hn, σ, hσ⟩, hd'⟩
  change m = n at hc
  subst n
  change DirichletCharacter.changeLevel hd ρ = DirichletCharacter.changeLevel hd σ at he
  have h : ρ = σ := DirichletCharacter.changeLevel_injective hd he
  subst σ
  rfl

private def unitAsMonoidHom (χ : PrimitiveAt Q) : (ZMod Q)ˣ →* ℂ :=
  (charLift χ).toMonoidHom.comp (Units.coeHom (ZMod Q))

/-- The lifted characters are linearly independent on the units at level Q. -/
theorem linearIndependent_changeLevel (Q : ℕ) [NeZero Q] :
    LinearIndependent ℂ (fun χ : PrimitiveAt Q =>
      fun a : (ZMod Q)ˣ => charLift χ (a : ZMod Q)) := by
  have hi : Function.Injective (unitAsMonoidHom (Q := Q)) := by
    intro χ ψ he
    apply charLift_injective Q
    apply MulChar.ext
    intro a
    exact DFunLike.congr_fun he a
  exact (linearIndependent_monoidHom (ZMod Q)ˣ ℂ).comp unitAsMonoidHom hi

theorem charLift_apply [NeZero Q] (χ : PrimitiveAt Q) (a : (ZMod Q)ˣ) :
    charLift χ (a : ZMod Q) = charValue χ.val (a : ZMod Q).val := by
  unfold charLift charValue
  rw [DirichletCharacter.changeLevel_eq_cast_of_dvd, ZMod.cast_eq_val]

/-- Evaluating the primitive character at a natural representative of a unit
of the common level depends only on that residue class. -/
theorem charValue_eq_unit [NeZero Q] (χ : PrimitiveDirichletCharacter)
    (hd : χ.modulus ∣ Q) (a : (ZMod Q)ˣ) {n : ℕ} (hn : (n : ZMod Q) = (a : ZMod Q)) :
    charValue χ n = charValue χ (a : ZMod Q).val := by
  unfold charValue
  rw [← ZMod.cast_natCast (R := ZMod χ.modulus) hd n, hn, ZMod.cast_eq_val]

theorem linearIndependent_units (Q : ℕ) [NeZero Q] :
    LinearIndependent ℂ (fun χ : PrimitiveAt Q =>
      fun a : (ZMod Q)ˣ => charValue χ.val (a : ZMod Q).val) := by
  simpa only [charLift_apply] using linearIndependent_changeLevel Q

/-- A finite relation on every unit forces each distinct character's
coefficient to vanish. -/
theorem character_relation [NeZero Q] {ι : Type*} [Fintype ι]
    (χ : ι → PrimitiveDirichletCharacter) (hi : Function.Injective χ)
    (hd : ∀ i, (χ i).modulus ∣ Q) (c : ι → ℂ)
    (h : ∀ a : (ZMod Q)ˣ, ∑ i, c i * charValue (χ i) (a : ZMod Q).val = 0) :
    ∀ i, c i = 0 := by
  let e : ι → PrimitiveAt Q := fun i => ⟨χ i, hd i⟩
  have he : Function.Injective e := by
    intro i j hij
    exact hi (congrArg Subtype.val hij)
  have hlin := (linearIndependent_units Q).comp e he
  apply Fintype.linearIndependent_iff.mp hlin c
  funext a
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
    Pi.zero_apply, e] using h a

end NumberTheory.FrontdoorSpecialisation2.Hyper

end
