import FDSP2_HYPERTRANSCENDENCE.main
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# ZETA_JOINT_ALGIND — proposed A-tier endpoint

The conductor-one character is identified with the actual Riemann zeta
function on the common right half-plane, including every derivative order.
Then the existing ordinary_with_argument theorem is partitioned into zeta
jets and the coordinate plus all nontrivial primitive Dirichlet L jets.
The coefficient field is constructed from these actual germs, not from
formal independent indeterminates. No conjectural hypothesis is introduced.
This source is pending native elaboration and the printed axiom audit.
-/

noncomputable section
open Filter

namespace NumberTheory.FrontdoorSpecialisation2.Hyper

abbrev ZetaJointIndex := ℂ × ℕ
abbrev NonZetaOrdinary := {u : Ordinary // u.χ.modulus ≠ 1}
abbrev ZetaJointGenerator := ZetaJointIndex ⊕ Option NonZetaOrdinary

def zetaCharacter : PrimitiveDirichletCharacter :=
  ⟨1, Nat.one_pos, 1, DirichletCharacter.isPrimitive_one_level_one⟩

private theorem zeta_character_coeff :
    (fun n : ℕ => zetaCharacter.character n) = (1 : ℕ → ℂ) := by
  funext n
  change (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1
  rw [Subsingleton.elim (n : ZMod 1) 1, map_one]

def zetaOrdinary (j : ZetaJointIndex) : Ordinary :=
  ⟨zetaCharacter, j.1, j.2⟩

def zetaJetGerm (j : ZetaJointIndex) : RightGerm :=
  germ (fun s => iteratedDeriv j.2 riemannZeta (s + j.1))

def nonZetaIndex : Option NonZetaOrdinary → Option Ordinary :=
  Option.map Subtype.val

def zetaJointIndex : ZetaJointGenerator → Option Ordinary
  | .inl j => some (zetaOrdinary j)
  | .inr u => nonZetaIndex u

theorem zetaJointIndex_injective : Function.Injective zetaJointIndex := by
  rintro (j | (_ | u)) (k | (_ | v)) e
  · have h : zetaOrdinary j = zetaOrdinary k := Option.some.inj e
    have hh : j.1 = k.1 := congrArg Ordinary.h h
    have hm : j.2 = k.2 := congrArg Ordinary.m h
    exact congrArg Sum.inl (Prod.ext hh hm)
  · simp [zetaJointIndex, nonZetaIndex] at e
  · have h : zetaOrdinary j = v.val := Option.some.inj e
    have hd : 1 = v.val.χ.modulus :=
      congrArg (fun w : Ordinary => w.χ.modulus) h
    exact (v.property hd.symm).elim
  · simp [zetaJointIndex, nonZetaIndex] at e
  · rfl
  · simp [zetaJointIndex, nonZetaIndex] at e
  · have h : u.val = zetaOrdinary k := Option.some.inj e
    have hd : u.val.χ.modulus = 1 :=
      congrArg (fun w : Ordinary => w.χ.modulus) h
    exact (u.property hd).elim
  · simp [zetaJointIndex, nonZetaIndex] at e
  · have h : u.val = v.val := Option.some.inj e
    exact congrArg Sum.inr (congrArg some (Subtype.ext h))

/-- The conductor-one ordinary row is the actual shifted zeta derivative germ. -/
theorem zeta_ordinary_germ (j : ZetaJointIndex) :
    baseGerm (some (zetaOrdinary j)) = zetaJetGerm j := by
  change germ (ordinary (zetaOrdinary j)) =
    germ (fun s => iteratedDeriv j.2 riemannZeta (s + j.1))
  apply (germ_eq_iff _ _).mpr
  have hopen : IsOpen {z : ℂ | 1 < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hL : Set.EqOn (LSeries (1 : ℕ → ℂ)) riemannZeta {z : ℂ | 1 < z.re} :=
    fun _ hz => LSeries_one_eq_riemannZeta hz
  have hd := hL.iteratedDeriv_of_isOpen hopen j.2
  filter_upwards [re_tendsto.eventually (eventually_gt_atTop (1 - j.1.re))] with s hs
  have hs' : 1 < (s + j.1).re := by
    rw [Complex.add_re]
    exact sub_lt_iff_lt_add.mp hs
  change iteratedDeriv j.2 (LSeries (fun n : ℕ => zetaCharacter.character n))
      (s + j.1) = iteratedDeriv j.2 riemannZeta (s + j.1)
  rw [zeta_character_coeff]
  exact hd hs'

def zetaJointFamily : ZetaJointGenerator → RightGerm :=
  Sum.elim zetaJetGerm (baseGerm ∘ nonZetaIndex)

/-- All zeta jets together with the coordinate and nontrivial L jets
are algebraically independent over the constants, as actual germs. -/
theorem ZETA_JOINT_ALGIND_GERMS :
    AlgebraicIndependent ℂ zetaJointFamily := by
  have he : zetaJointFamily = baseGerm ∘ zetaJointIndex := by
    funext j
    rcases j with j | u
    · exact (zeta_ordinary_germ j).symm
    · rfl
  rw [he]
  exact ordinary_with_argument.comp zetaJointIndex zetaJointIndex_injective

abbrev ZetaJointGenerated :=
  ↥(Algebra.adjoin ℂ (Set.range zetaJointFamily))

instance zetaJointGenerated_domain : IsDomain ZetaJointGenerated := by
  let e := ZETA_JOINT_ALGIND_GERMS.aevalEquiv.symm
  exact Function.Injective.isDomain e e.injective

abbrev ZetaJointAmbient := FractionRing ZetaJointGenerated

def zetaJointGenerator (i : ZetaJointGenerator) : ZetaJointGenerated :=
  ⟨zetaJointFamily i, Algebra.subset_adjoin (Set.mem_range_self i)⟩

def zetaJointInField (i : ZetaJointGenerator) : ZetaJointAmbient :=
  algebraMap ZetaJointGenerated ZetaJointAmbient (zetaJointGenerator i)

def zetaJointValue (j : ZetaJointIndex) : ZetaJointAmbient :=
  zetaJointInField (.inl j)

def nonZetaValue (u : Option NonZetaOrdinary) : ZetaJointAmbient :=
  zetaJointInField (.inr u)

/-- K = ℂ(s, L^(m)(s+h,χ) for every nontrivial primitive χ, h, m). -/
def zetaJointCoefficientField : IntermediateField ℂ ZetaJointAmbient :=
  IntermediateField.adjoin ℂ (Set.range nonZetaValue)

/-- Exact unconditional target: joint algebraic independence of all
complex shifts and derivatives of Riemann zeta over the field of the
coordinate and all nontrivial primitive L-function derivatives. -/
theorem ZETA_JOINT_ALGIND :
    AlgebraicIndependent zetaJointCoefficientField zetaJointValue := by
  have ha : AlgebraicIndependent ℂ zetaJointGenerator :=
    algebraicIndependent_adjoin ZETA_JOINT_ALGIND_GERMS
  let ι := IsScalarTower.toAlgHom ℂ ZetaJointGenerated ZetaJointAmbient
  have hi : Function.Injective ι :=
    IsFractionRing.injective ZetaJointGenerated ZetaJointAmbient
  have hf : AlgebraicIndependent ℂ zetaJointInField :=
    ha.map' (f := ι) hi
  have he : zetaJointInField = Sum.elim zetaJointValue nonZetaValue := by
    funext i
    cases i <;> rfl
  rw [he] at hf
  exact (IntermediateField.algebraicIndependent_adjoin_iff
    (F := ℂ) (s := Set.range nonZetaValue) (x := zetaJointValue)).mpr
      (AlgebraicIndependent.sumElim_iff.mp hf).2

#print axioms ordinary_with_argument
#print axioms zeta_ordinary_germ
#print axioms ZETA_JOINT_ALGIND_GERMS
#print axioms ZETA_JOINT_ALGIND

end NumberTheory.FrontdoorSpecialisation2.Hyper
end
