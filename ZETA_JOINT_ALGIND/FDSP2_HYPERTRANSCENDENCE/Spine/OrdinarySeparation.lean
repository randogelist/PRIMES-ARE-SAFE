import FDSP2_HYPERTRANSCENDENCE.Spine.Labels
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Sum

/-!
# Separating the ordinary rows

After the jet coefficients vanish, only Taylor index zero can contribute
to an ordinary row. Fixing both its shift and its derivative order leaves
a relation between distinct primitive characters on a common unit group.
-/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Hyper

/-- Choose one positive level for all ordinary rows of a finite relation. -/
theorem commonLevel (S : Finset Row) : ∃ Q : ℕ, 0 < Q ∧ CompatibleLevel S Q := by
  classical
  obtain ⟨Q, hQ, hd⟩ := exists_character_level (S.toRight.image Ordinary.χ)
  refine ⟨Q, hQ, ?_⟩
  intro u hu
  exact hd u.χ (Finset.mem_image_of_mem Ordinary.χ (Finset.mem_toRight.mpr hu))

open scoped Classical in
private theorem ordinary_atExponent (b : ℕ) (c : ℕ → ℕ) (r : ℕ)
    (z : ℂ) (m : ℕ) (v : Ordinary) :
    atExponent b c r z m (.inr v) =
      if v.h = z ∧ v.m = m then charValue v.χ r else 0 := by
  unfold atExponent
  rw [tsum_eq_single 0]
  · simp [exponentAt, rowShift, rowOrder, amplitude]
  · intro k hk
    simp [amplitude, hk]

private theorem ordinary_eq_of_fields {v w : Ordinary}
    (hχ : v.χ = w.χ) (hh : v.h = w.h) (hm : v.m = w.m) : v = w := by
  rcases v with ⟨χ, h, m⟩
  rcases w with ⟨ψ, z, n⟩
  change χ = ψ at hχ
  change h = z at hh
  change m = n at hm
  subst ψ
  subst z
  subst n
  rfl

/-- In a vanishing relation by modes, vanishing of the jet coefficients
forces every ordinary coefficient to vanish. -/
theorem ordinary_vanish {b : ℕ} {c : ℕ → ℕ} {S : Finset Row} {a : Row → ℂ}
    {Q : ℕ} [NeZero Q] (hq : CompatibleLevel S Q) (hm : VanishesByMode b c S a Q)
    (hj : ∀ j : Jet, Sum.inl j ∈ S → a (.inl j) = 0)
    (u : Ordinary) (hu : Sum.inr u ∈ S) : a (.inr u) = 0 := by
  classical
  let T := S.toRight.filter (fun v => v.h = u.h ∧ v.m = u.m)
  have ht (v : T) : v.val ∈ S.toRight ∧ v.val.h = u.h ∧ v.val.m = u.m :=
    Finset.mem_filter.mp v.property
  let χ : T → PrimitiveDirichletCharacter := fun v => v.val.χ
  have hi : Function.Injective χ := by
    intro v w he
    apply Subtype.ext
    change v.val.χ = w.val.χ at he
    exact ordinary_eq_of_fields he ((ht v).2.1.trans (ht w).2.1.symm)
      ((ht v).2.2.trans (ht w).2.2.symm)
  have hd (v : T) : (χ v).modulus ∣ Q :=
    hq v.val (Finset.mem_toRight.mp (ht v).1)
  have hrel : ∀ r : (ZMod Q)ˣ,
      ∑ v : T, a (.inr v.val) * charValue (χ v) (r : ZMod Q).val = 0 := by
    intro r
    have h := hm r u.h u.m
    have hz : ∑ j ∈ S.toLeft,
        a (.inl j) * atExponent b c (r : ZMod Q).val u.h u.m (.inl j) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro j hj'
      rw [hj j (Finset.mem_toLeft.mp hj'), zero_mul]
    rw [← Finset.toLeft_disjSum_toRight (u := S), Finset.sum_disjSum, hz, zero_add] at h
    calc
      _ = ∑ v ∈ T, a (.inr v) * charValue v.χ (r : ZMod Q).val :=
        Finset.sum_coe_sort T (fun v => a (.inr v) * charValue v.χ (r : ZMod Q).val)
      _ = ∑ v ∈ S.toRight,
            a (.inr v) * atExponent b c (r : ZMod Q).val u.h u.m (.inr v) := by
        unfold T
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl ?_
        intro v _
        rw [ordinary_atExponent]
        by_cases hv : v.h = u.h ∧ v.m = u.m
        · simp only [if_pos hv]
        · simp only [if_neg hv, mul_zero]
      _ = 0 := h
  have huT : u ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_toRight.mpr hu, rfl, rfl⟩
  exact character_relation χ hi hd (fun v => a (.inr v.val)) hrel ⟨u, huT⟩

end NumberTheory.FrontdoorSpecialisation2.Hyper

end
