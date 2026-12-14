import UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.AX_COMPRESSION_SHARPNESS.supplication_01.Contracts
import Mathlib.Data.Nat.Find

set_option autoImplicit false
noncomputable section

open Polynomial
open scoped BigOperators

namespace UniversalPrimeMonsterTheorem

/-- Prepared universal power-expression construction with depth at most t
whenever the exponent is at most 2^t. No shared gate-count optimality claim. -/
theorem powerCircuit_exists_le_native_candidate (K : Type*) [Field K]
    (t : ℕ) :
    ∀ d : ℕ, 0 < d → d ≤ 2 ^ t →
      ∃ c : Circuit K, c.polynomial = (X : K[X]) ^ d ∧ c.mulDepth ≤ t := by
  induction t with
  | zero =>
      intro d hd hle
      have h : d = 1 := by simp only [pow_zero] at hle; omega
      subst d
      exact ⟨Circuit.input, by simp [Circuit.polynomial],
        by simp [Circuit.mulDepth]⟩
  | succ t ih =>
      intro d hd hle
      by_cases hsmall : d ≤ 2 ^ t
      · obtain ⟨c, hc, hct⟩ := ih d hd hsmall
        exact ⟨c, hc, hct.trans (Nat.le_succ _)⟩
      · let a : ℕ := 2 ^ t
        let b : ℕ := d - a
        have ha : 0 < a := by dsimp [a]; positivity
        have had : a < d := by dsimp [a]; omega
        have hle' : d ≤ a + a := by
          dsimp [a]
          rw [Nat.pow_succ] at hle
          omega
        have hb : 0 < b := by dsimp [b]; omega
        have hba : b ≤ a := by dsimp [b]; omega
        have hab : a + b = d := by dsimp [b]; omega
        obtain ⟨c, hc, hct⟩ := ih a ha (by rfl)
        obtain ⟨e, he, het⟩ := ih b hb hba
        refine ⟨Circuit.mul c e, ?_, ?_⟩
        · simp only [Circuit.polynomial, hc, he, ← pow_add, hab]
        · change max c.mulDepth e.mulDepth + 1 ≤ t + 1
          exact Nat.add_le_add_right (max_le hct het) 1

/-- Prepared AX07 balanced-expression witness. Minimality is a consequence
of the already constructed generic circuit degree bound. -/
theorem balancedPowerWitness_native_candidate
    (q : ℕ) [Fact q.Prime] : BalancedPowerWitness q := by
  intro d hd
  have hex : ∃ t : ℕ, d ≤ 2 ^ t := ⟨d, Nat.lt_two_pow_self.le⟩
  let t := Nat.find hex
  have ht : d ≤ 2 ^ t := Nat.find_spec hex
  obtain ⟨c, hc, hct⟩ := powerCircuit_exists_le_native_candidate (ZMod q) t d hd ht
  have hdle : d ≤ 2 ^ c.mulDepth := by
    have h := Circuit.degree_le c
    rw [hc, Polynomial.natDegree_X_pow] at h
    exact h
  refine ⟨c, hc, hdle, ?_⟩
  intro u hu
  have hut : u < Nat.find hex := hu.trans_le hct
  exact lt_of_not_ge (Nat.find_min hex hut)

end UniversalPrimeMonsterTheorem
