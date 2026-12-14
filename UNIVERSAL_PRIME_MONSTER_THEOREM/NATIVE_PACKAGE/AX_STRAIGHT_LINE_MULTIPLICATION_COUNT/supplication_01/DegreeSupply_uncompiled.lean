import UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.CORE.supplication_02.Circuits

set_option autoImplicit false
noncomputable section

open Polynomial

namespace UniversalPrimeMonsterTheorem

/-- AX06 supplier: every retained register respects the shared multiplication
budget. The actual degree proof is reused from CORE. -/
theorem ax06_register_degree_le {K : Type*} [Field K]
    {n : ℕ} (p : StraightLine.Program K n) (i : Fin n) :
    (p.polynomial i).natDegree ≤ 2 ^ p.mulCount :=
  StraightLine.Program.polynomial_degree_le p i

/-- AX06 supplier: the newest register, i.e. the program output. -/
theorem ax06_output_degree_le {K : Type*} [Field K]
    {n : ℕ} (p : StraightLine.Program K n) :
    p.output.natDegree ≤ 2 ^ p.mulCount :=
  StraightLine.Program.output_degree_le p

end UniversalPrimeMonsterTheorem
