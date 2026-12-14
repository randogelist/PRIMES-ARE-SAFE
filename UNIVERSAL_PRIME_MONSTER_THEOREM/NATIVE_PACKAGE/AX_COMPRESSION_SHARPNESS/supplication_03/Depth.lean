import UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.AX_COMPRESSION_SHARPNESS.supplication_02.Degree
import UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.AX_EXPRESSION_CIRCUIT_DEPTH.SUB_PACKAGE_MAIN

set_option autoImplicit false
noncomputable section

open Polynomial
open scoped BigOperators

namespace UniversalPrimeMonsterTheorem

def DivisorDepthSharp (q : ℕ) [Fact q.Prime] : Prop :=
  ∀ m d : ℕ, 0 < m → 0 < d → m * d = q - 1 →
    ∃ c : Circuit (ZMod q),
      c.polynomial = (X : (ZMod q)[X]) ^ d ∧
      imageCard q c.polynomial = m + 1 ∧
      DepthCeiling d c.mulDepth ∧
      ∀ e : Circuit (ZMod q), imageCard q e.polynomial = m + 1 →
        c.mulDepth ≤ e.mulDepth

theorem UNIVERSAL_PRIME_DIVISOR_DEPTH_SHARP
    (q : ℕ) [Fact q.Prime] (hdepth : ExpressionBound q)
    (himage : PowerImageWitness q) (hpower : BalancedPowerWitness q) :
    DivisorDepthSharp q := by
  intro m d hm hd hmd
  obtain ⟨c, hc, hceil⟩ := hpower d hd
  refine ⟨c, hc, ?_, hceil, ?_⟩
  · rw [hc]
    exact himage m d hm hd hmd
  · intro e he
    have hs : 2 ≤ imageCard q e.polynomial := by omega
    have h := hdepth e hs
    rw [he, Nat.add_sub_cancel, ← hmd] at h
    have hdle : d ≤ 2 ^ e.mulDepth := cancel_positive_factor hm h
    by_contra! hlt
    exact (not_lt_of_ge hdle) (hceil.2 e.mulDepth hlt)

/-- The divisor case m=1, with no restriction on the prime. -/
theorem UNIVERSAL_PRIME_BINARY_SHARP
    (q : ℕ) [Fact q.Prime] (hdeg : DivisorDegreeSharp q)
    (hdepth : DivisorDepthSharp q) :
    (imageCard q ((X : (ZMod q)[X]) ^ (q - 1)) = 2 ∧
      ((X : (ZMod q)[X]) ^ (q - 1)).natDegree = q - 1 ∧
      ∀ F : (ZMod q)[X], imageCard q F = 2 → q - 1 ≤ F.natDegree) ∧
    (∃ c : Circuit (ZMod q),
      c.polynomial = (X : (ZMod q)[X]) ^ (q - 1) ∧
      imageCard q c.polynomial = 2 ∧
      DepthCeiling (q - 1) c.mulDepth ∧
      ∀ e : Circuit (ZMod q), imageCard q e.polynomial = 2 →
        c.mulDepth ≤ e.mulDepth) := by
  have hp : q.Prime := Fact.out
  have hd : 0 < q - 1 := by have := hp.two_le; omega
  exact ⟨hdeg 1 (q - 1) (by decide) hd (by simp),
    hdepth 1 (q - 1) (by decide) hd (by simp)⟩

end UniversalPrimeMonsterTheorem
