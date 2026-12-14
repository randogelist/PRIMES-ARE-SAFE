import UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.AX_PRIME_FIELD_POWER_SUM.supplication_03.NativeProvider

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace UniversalPrimeMonsterTheorem

/-- AX01's unconditional contract supplier, for downstream theorem assembly. -/
theorem ax01_native (q : ℕ) [Fact q.Prime] :
    PowerSumCancellation q :=
  powerSumCancellation_native q

/-- Public expanded endpoint: every exponent below q-1 has zero power sum. -/
theorem prime_field_power_sum_zero (q : ℕ) [Fact q.Prime]
    (k : ℕ) (hk : k < q - 1) :
    (∑ x : ZMod q, x ^ k) = 0 :=
  ax01_native q k hk

end UniversalPrimeMonsterTheorem
