import UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.AX_COMPRESSION_SHARPNESS.«main-endpoints».Endpoint
import UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.AX_COMPRESSION_SHARPNESS.supplication_01.PowerImage_native_uncompiled
import UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.AX_COMPRESSION_SHARPNESS.supplication_03.BalancedPower_native_uncompiled
import UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.AX_UNIVERSAL_COMPRESSION_BOUND.NATIVE_SUB_PACKAGE_MAIN

set_option autoImplicit false
noncomputable section

open Polynomial

namespace UniversalPrimeMonsterTheorem

/-- The exact binary sharpness conclusion of the existing AX07 theorem. -/
def AX07BinarySharp (q : ℕ) [Fact q.Prime] : Prop :=
  (imageCard q ((X : (ZMod q)[X]) ^ (q - 1)) = 2 ∧
    ((X : (ZMod q)[X]) ^ (q - 1)).natDegree = q - 1 ∧
    ∀ F : (ZMod q)[X], imageCard q F = 2 → q - 1 ≤ F.natDegree) ∧
  (∃ c : Circuit (ZMod q),
    c.polynomial = (X : (ZMod q)[X]) ^ (q - 1) ∧
    imageCard q c.polynomial = 2 ∧
    DepthCeiling (q - 1) c.mulDepth ∧
    ∀ e : Circuit (ZMod q), imageCard q e.polynomial = 2 →
      c.mulDepth ≤ e.mulDepth)

/-- AX07's independent public native interface. The witness contracts are
conclusions here, together with the existing divisor and binary sharpness
statements. No shared-gate-count optimality is asserted. -/
structure AX07SharpnessPackage (q : ℕ) [Fact q.Prime] : Prop where
  power_image : PowerImageWitness q
  balanced_power : BalancedPowerWitness q
  divisor_degree_sharp : DivisorDegreeSharp q
  divisor_depth_sharp : DivisorDepthSharp q
  binary_sharp : AX07BinarySharp q

/-- Local assembly from the upstream AX04 endpoint. AX05 follows from AX04;
the two AX07 witness providers are the existing theorem-backed constructions. -/
theorem ax07_of_polynomial_bound
    (q : ℕ) [Fact q.Prime] (h04 : PolynomialBound q) :
    AX07SharpnessPackage q := by
  have h05 : ExpressionBound q := UNIVERSAL_PRIME_EXPRESSION_DEPTH q h04
  have hImage : PowerImageWitness q := powerImageWitness_native_candidate q h04
  have hPower : BalancedPowerWitness q := balancedPowerWitness_native_candidate q
  have hDegree : DivisorDegreeSharp q :=
    UNIVERSAL_PRIME_DIVISOR_DEGREE_SHARP q h04 hImage
  have hDepth : DivisorDepthSharp q :=
    UNIVERSAL_PRIME_DIVISOR_DEPTH_SHARP q h05 hImage hPower
  exact ⟨hImage, hPower, hDegree, hDepth,
    UNIVERSAL_PRIME_BINARY_SHARP q hDegree hDepth⟩

/-- Unconditional AX07 candidate. Consumes the public AX04 native facade,
which supplies AX01–AX03 transitively. No duplicated AX04 assembly and
no import of Target_Theorem or MonsterPackage. The combined import closure
and new declaration require their own native work check. -/
theorem ax07_native (q : ℕ) [Fact q.Prime] : AX07SharpnessPackage q :=
  ax07_of_polynomial_bound q (ax04_native q)

/-- Direct binary endpoint, without an external compression premise. -/
theorem ax07_binary_native (q : ℕ) [Fact q.Prime] : AX07BinarySharp q :=
  (ax07_native q).binary_sharp

end UniversalPrimeMonsterTheorem
