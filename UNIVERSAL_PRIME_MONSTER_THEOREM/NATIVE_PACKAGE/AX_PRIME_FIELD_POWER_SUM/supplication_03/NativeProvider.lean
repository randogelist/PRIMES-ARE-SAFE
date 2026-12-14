import UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.AX_PRIME_FIELD_POWER_SUM.«main-endpoints».Contract

set_option autoImplicit false
noncomputable section

open Polynomial
open scoped BigOperators

namespace UniversalPrimeMonsterTheorem

/-- Direct AX01 supplier via the pinned finite-field power-sum theorem.
Proof body retained from the exact previous passing revision. The new
module and facade require their own native work check. -/
theorem powerSumCancellation_native
    (q : ℕ) [Fact q.Prime] : PowerSumCancellation q := by
  intro k hk
  exact FiniteField.sum_pow_lt_card_sub_one (ZMod q) k
    (by simpa only [ZMod.card] using hk)

end UniversalPrimeMonsterTheorem
