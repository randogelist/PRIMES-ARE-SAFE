import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section

open Polynomial
open scoped BigOperators

namespace UniversalPrimeMonsterTheorem

/-- Cardinality of the polynomial evaluation image, not its formal degree. -/
noncomputable def imageCard (q : ℕ) [Fact q.Prime]
    (F : (ZMod q)[X]) : ℕ := by
  classical
  exact (Finset.univ.image (fun x : ZMod q => F.eval x)).card

noncomputable def fibre (q : ℕ) [Fact q.Prime]
    (F : (ZMod q)[X]) (a : ZMod q) : Finset (ZMod q) := by
  classical
  exact Finset.univ.filter (fun x => F.eval x = a)

/-- The finite-field sum of evaluations. -/
noncomputable def evalSum (q : ℕ) [Fact q.Prime]
    (G : (ZMod q)[X]) : ZMod q :=
  ∑ x : ZMod q, G.eval x

end UniversalPrimeMonsterTheorem
