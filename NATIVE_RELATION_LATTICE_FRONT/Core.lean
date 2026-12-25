import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Determinant
import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

/-!
Native finite-index counterpart of NATIVE_FRONT and the exact
MO-512051 Euler totient divisibility theorem.
All mathematical inputs are explicit public problem hypotheses.
-/
namespace NativeRelationLattice
noncomputable section

open scoped BigOperators Matrix

/-- The multiplicative torsion frontier. This is the index analogue
of the rank creation/collapse/transport law. -/
theorem native_index_front {L : Type*} [AddCommGroup L]
    (D D' W W' : AddSubgroup L)
    (hD : D ≤ D') (hW : W ≤ D) (hWW : W ≤ W') (hW' : W' ≤ D') :
    W.relIndex D =
      W'.relIndex (D ⊔ W') * W.relIndex (D ⊓ W') ∧
    W'.relIndex D' =
      W'.relIndex (D ⊔ W') * (D ⊔ W').relIndex D' ∧
    W'.relIndex D' * W.relIndex (D ⊓ W') =
      W.relIndex D * (D ⊔ W').relIndex D' := by
  have ht : (D ⊓ W').relIndex D = W'.relIndex (D ⊔ W') := by
    rw [AddSubgroup.inf_relIndex_left, AddSubgroup.relIndex_sup_right]
  have h1 := AddSubgroup.relIndex_mul_relIndex W (D ⊓ W') D (le_inf hW hWW)
    (inf_le_left : D ⊓ W' ≤ D)
  rw [ht] at h1
  have h2 := AddSubgroup.relIndex_mul_relIndex W' (D ⊔ W') D' (le_sup_right : W' ≤ D ⊔ W')
    (sup_le hD hW')
  refine ⟨?_, h2.symm, ?_⟩
  · rw [← h1, mul_comm]
  · rw [← h1, ← h2]
    ring

variable {N : ℕ} {G : Type*} [CommGroup G]

/-- The additive exponent map onto a finite abelian multiplicative group. -/
def exponentMap (r : Fin N → G) : (Fin N → ℤ) →+ Additive G where
  toFun x := Additive.ofMul (∏ i, r i ^ x i)
  map_zero' := by
    change (∏ i : Fin N, r i ^ (0 : ℤ)) = 1
    simp
  map_add' x y := by
    change (∏ i, r i ^ (x i + y i)) = (∏ i, r i ^ x i) * (∏ i, r i ^ y i)
    simp only [zpow_add, Finset.prod_mul_distrib]

theorem exponentMap_surjective (r : Fin N → G)
    (h : ∀ g : G, ∃ e : Fin N → ℤ, ∏ i, r i ^ e i = g) :
    Function.Surjective (exponentMap r) := by
  intro g
  obtain ⟨e,he⟩ := h g.toMul
  exact ⟨e,he⟩

theorem kernel_index (r : Fin N → G)
    (h : ∀ g : G, ∃ e : Fin N → ℤ, ∏ i, r i ^ e i = g) :
    (exponentMap r).ker.index = Nat.card G := by
  change (exponentMap r).ker.index = Nat.card (Additive G)
  rw [← AddMonoidHom.comap_bot,
    AddSubgroup.index_comap_of_surjective _ (exponentMap_surjective r h),
    AddSubgroup.index_bot]

/-- The row relation lattice is the range of the transpose operator. -/
abbrev rowLattice (M : Matrix (Fin N) (Fin N) ℤ) :
    AddSubgroup (Fin N → ℤ) :=
  M.transpose.toLin'.range.toAddSubgroup

theorem rowLattice_le_ker (r : Fin N → G)
    (M : Matrix (Fin N) (Fin N) ℤ)
    (h : ∀ j, ∏ i, r i ^ M j i = 1) :
    rowLattice M ≤ (exponentMap r).ker := by
  rintro x ⟨v,rfl⟩
  change exponentMap r (M.transpose.toLin' v) = 0
  have hv : M.transpose.toLin' v = ∑ j : Fin N, v j • M j := by
    funext i
    simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, mul_comm, zsmul_eq_mul]
  rw [hv, map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [map_zsmul]
  have hr : exponentMap r (M j) = 0 := h j
  rw [hr, smul_zero]

/-- Smith-normal-form index formula specialized to a square integer matrix. -/
theorem matrix_range_index (M : Matrix (Fin N) (Fin N) ℤ)
    (hM : M.det ≠ 0) : M.toLin'.range.toAddSubgroup.index = M.det.natAbs := by
  let f := M.toLin'
  have hf : Function.Injective f := M.mulVec_injective_of_det_ne_zero hM
  let e := LinearEquiv.ofInjective f hf
  have he : f.range.subtype ∘ₗ
      AddMonoidHom.toIntLinearMap (e : (Fin N → ℤ) →+ f.range) = f := by
    apply LinearMap.ext
    intro x
    rfl
  have hcard := Submodule.natAbs_det_equiv f.range e
  rw [he] at hcard
  change Nat.card ((Fin N → ℤ) ⧸ f.range) = M.det.natAbs
  rw [← hcard]
  change (LinearMap.det M.toLin').natAbs = M.det.natAbs
  rw [LinearMap.det_toLin']

theorem rowLattice_index (M : Matrix (Fin N) (Fin N) ℤ)
    (hM : M.det ≠ 0) : (rowLattice M).index = M.det.natAbs := by
  have ht : M.transpose.det ≠ 0 := by simpa using hM
  simpa using matrix_range_index M.transpose ht

/-- Stronger exact finite-index factorization. The extra factor is the
index of the supplied relation lattice inside the full kernel. -/
theorem determinant_eq_card_mul_defect (r : Fin N → G)
    (M : Matrix (Fin N) (Fin N) ℤ)
    (hG : ∀ g : G, ∃ e : Fin N → ℤ, ∏ i, r i ^ e i = g)
    (hrel : ∀ j, ∏ i, r i ^ M j i = 1)
    (hM : M.det ≠ 0) :
    M.det.natAbs = Nat.card G * (rowLattice M).relIndex (exponentMap r).ker := by
  have hi := AddSubgroup.relIndex_mul_index (rowLattice_le_ker r M hrel)
  rw [kernel_index r hG, rowLattice_index M hM] at hi
  simpa [mul_comm] using hi.symm

theorem card_dvd_relation_det (r : Fin N → G)
    (M : Matrix (Fin N) (Fin N) ℤ)
    (hG : ∀ g : G, ∃ e : Fin N → ℤ, ∏ i, r i ^ e i = g)
    (hrel : ∀ j, ∏ i, r i ^ M j i = 1)
    (hM : M.det ≠ 0) :
    (Nat.card G : ℤ) ∣ M.det := by
  apply Int.dvd_natAbs.mp
  apply Int.natCast_dvd_natCast.mpr
  rw [determinant_eq_card_mul_defect r M hG hrel hM]
  exact dvd_mul_right _ _

/-- Exact public statement, with only the stated generator, relation
and nonsingularity hypotheses. -/
theorem MO_512051 :
    ∀ (n N : ℕ) [NeZero n] (r : Fin N → (ZMod n)ˣ)
      (M : Matrix (Fin N) (Fin N) ℤ),
      (∀ g : (ZMod n)ˣ, ∃ e : Fin N → ℤ, ∏ i, r i ^ e i = g) →
      (∀ j, ∏ i, r i ^ M j i = 1) →
      M.det ≠ 0 → (n.totient : ℤ) ∣ M.det := by
  intro n N _ r M hG hrel hM
  have hc := card_dvd_relation_det r M hG hrel hM
  simpa [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] using hc

#print axioms native_index_front
#print axioms exponentMap_surjective
#print axioms kernel_index
#print axioms rowLattice_le_ker
#print axioms matrix_range_index
#print axioms determinant_eq_card_mul_defect
#print axioms MO_512051

end
end NativeRelationLattice
