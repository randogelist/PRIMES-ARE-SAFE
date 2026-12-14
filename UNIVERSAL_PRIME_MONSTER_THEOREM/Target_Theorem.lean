import UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.SUB_PACKAGE_MAIN

set_option autoImplicit false
noncomputable section

open Polynomial
open scoped BigOperators

namespace UniversalPrimeMonsterTheorem

/-- Exact theorem package for a prime q. All fields are actual mathematical
conclusions; no target field is an input to the public conditional root. -/
structure MonsterPackage (q : ℕ) [Fact q.Prime] : Prop where
  polynomial_bound : PolynomialBound q
  expression_bound : ExpressionBound q
  straight_line_bound : StraightLineBound q
  divisor_degree_sharp : DivisorDegreeSharp q
  divisor_depth_sharp : DivisorDepthSharp q

/-- Conditional formal assembly candidate. Four remaining proof obligations
are explicit binders, never global axioms. No unconditional closure claimed. -/
theorem UNIVERSAL_PRIME_MONSTER_THEOREM_of_subaxioms
    (q : ℕ) [Fact q.Prime]
    (h01 : PowerSumCancellation q)
    (h03 : FibreIndicatorWitness q)
    (h07image : PowerImageWitness q)
    (h07power : BalancedPowerWitness q) : MonsterPackage q := by
  have h02 := polynomial_eval_sum_zero_of_natDegree_lt q h01
  have h04 := UNIVERSAL_PRIME_POLYNOMIAL_COMPRESSION q h02 h03
  have h05 := UNIVERSAL_PRIME_EXPRESSION_DEPTH q h04
  have h06 : StraightLineBound q := by
    intro n p hp
    exact UNIVERSAL_PRIME_STRAIGHT_LINE_COUNT q h04 (n := n) p hp
  exact ⟨h04, h05, h06,
    UNIVERSAL_PRIME_DIVISOR_DEGREE_SHARP q h04 h07image,
    UNIVERSAL_PRIME_DIVISOR_DEPTH_SHARP q h05 h07image h07power⟩

end UniversalPrimeMonsterTheorem
