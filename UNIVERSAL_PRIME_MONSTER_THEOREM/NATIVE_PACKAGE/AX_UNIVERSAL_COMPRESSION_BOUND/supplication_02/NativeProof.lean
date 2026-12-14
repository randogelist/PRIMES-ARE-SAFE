import UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.AX_UNIVERSAL_COMPRESSION_BOUND.supplication_01.Proof
import UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.AX_POLYNOMIAL_EVALUATION_SUM.SUB_PACKAGE_MAIN
import UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.AX_FIBRE_INDICATOR.supplication_03.NativeProvider_uncompiled

set_option autoImplicit false
noncomputable section

open Polynomial

namespace UniversalPrimeMonsterTheorem

/-- AX04 native assembly using the canonical AX02 supplier (which consumes
AX01) and the original modular AX03 theorem-backed provider. No dependency
on AX05–AX07 or the Monster root. The revised path needs its own work check. -/
theorem UNIVERSAL_PRIME_POLYNOMIAL_COMPRESSION_native
    (q : ℕ) [Fact q.Prime] : PolynomialBound q := by
  have h02 : PolynomialCancellation q := ax02_native q
  have h03 := fibreIndicatorWitness_native_candidate q
  exact UNIVERSAL_PRIME_POLYNOMIAL_COMPRESSION q h02 h03

end UniversalPrimeMonsterTheorem
