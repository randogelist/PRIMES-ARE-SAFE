import UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.ReplacedAxiomsRoot_uncompiled

set_option autoImplicit false
noncomputable section

namespace UniversalPrimeMonsterTheorem

-- Test the replacement suppliers at arbitrary prime q.
example (q : ℕ) [Fact q.Prime] : PowerSumCancellation q := ax01_native q
example (q : ℕ) [Fact q.Prime] : PolynomialCancellation q := ax02_native q
example (q : ℕ) [Fact q.Prime] : FibreIndicatorWitness q :=
  fibreIndicatorWitness_native_candidate q
example (q : ℕ) [Fact q.Prime] : PolynomialBound q := ax04_native q
example (q : ℕ) [Fact q.Prime] : ExpressionBound q := ax05_native q
example (q : ℕ) [Fact q.Prime] : StraightLineBound q := ax06_native q
example (q : ℕ) [Fact q.Prime] : AX07SharpnessPackage q := ax07_native q

-- Consume each conclusion of the exact historical theorem statement.
example (q : ℕ) [Fact q.Prime] : MonsterPackage q :=
  UNIVERSAL_PRIME_MONSTER_THEOREM_replaced_axioms_native q
example (q : ℕ) [Fact q.Prime] : PolynomialBound q :=
  (UNIVERSAL_PRIME_MONSTER_THEOREM_replaced_axioms_native q).polynomial_bound
example (q : ℕ) [Fact q.Prime] : ExpressionBound q :=
  (UNIVERSAL_PRIME_MONSTER_THEOREM_replaced_axioms_native q).expression_bound
example (q : ℕ) [Fact q.Prime] : StraightLineBound q :=
  (UNIVERSAL_PRIME_MONSTER_THEOREM_replaced_axioms_native q).straight_line_bound
example (q : ℕ) [Fact q.Prime] : DivisorDegreeSharp q :=
  (UNIVERSAL_PRIME_MONSTER_THEOREM_replaced_axioms_native q).divisor_degree_sharp
example (q : ℕ) [Fact q.Prime] : DivisorDepthSharp q :=
  (UNIVERSAL_PRIME_MONSTER_THEOREM_replaced_axioms_native q).divisor_depth_sharp
example (q : ℕ) [Fact q.Prime] : AX07BinarySharp q :=
  (ax07_native q).binary_sharp

#check ax01_native
#print axioms ax01_native
#check ax02_native
#print axioms ax02_native
#check fibreIndicatorWitness_native_candidate
#print axioms fibreIndicatorWitness_native_candidate
#check ax04_native
#print axioms ax04_native
#check ax05_native
#print axioms ax05_native
#check ax06_native
#print axioms ax06_native
#check ax07_native
#print axioms ax07_native
#check UNIVERSAL_PRIME_MONSTER_THEOREM_replaced_axioms_native
#print axioms UNIVERSAL_PRIME_MONSTER_THEOREM_replaced_axioms_native

end UniversalPrimeMonsterTheorem
