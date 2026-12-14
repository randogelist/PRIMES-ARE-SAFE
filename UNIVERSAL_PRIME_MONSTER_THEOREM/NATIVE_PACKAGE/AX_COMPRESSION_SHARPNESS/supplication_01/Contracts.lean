import UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.CORE.SUB_PACKAGE_MAIN

set_option autoImplicit false
noncomputable section

open Polynomial
open scoped BigOperators

namespace UniversalPrimeMonsterTheorem

/-- Exact monomial image count, written using positive factors m*d=q-1.
This is the remaining arithmetic witness obligation, not a lower bound. -/
def PowerImageWitness (q : ℕ) [Fact q.Prime] : Prop :=
  ∀ m d : ℕ, 0 < m → 0 < d → m * d = q - 1 →
    imageCard q ((X : (ZMod q)[X]) ^ d) = m + 1

/-- The least natural t such that d ≤ 2^t, without a logarithm dependency. -/
def DepthCeiling (d t : ℕ) : Prop :=
  d ≤ 2 ^ t ∧ ∀ u : ℕ, u < t → 2 ^ u < d

/-- Balanced power expression witness, independent of prime-field compression. -/
def BalancedPowerWitness (q : ℕ) [Fact q.Prime] : Prop :=
  ∀ d : ℕ, 0 < d → ∃ c : Circuit (ZMod q),
    c.polynomial = (X : (ZMod q)[X]) ^ d ∧ DepthCeiling d c.mulDepth

end UniversalPrimeMonsterTheorem
