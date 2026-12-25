/-!
# Exact Left To Solve MO-438294 endpoint.

Toolchain-compatible replay required: Lean 4.34.1, Mathlib
d13f23b723b8a846827a245b89c10fc7d3f11612, openai/math 0a7d702ba75d.
The original public proof of Schanuel is the donor, not a result of this
repository. Independent audit: https://math.mit.edu/~drew/schanuel/
This file is intentionally not registered in the Lean 4.33 Lake project.
-/
import SCHANUEL.MO438294
import OAI.NumberTheory.Transcendence.Schanuel

noncomputable section

theorem MO_438294 : ∀ d : ℕ, 2 ≤ d → Squarefree d →
    AlgebraicIndependent ℚ
      ![(Real.pi : ℂ), Complex.exp ((Real.pi : ℂ) * Complex.I * (Real.sqrt d : ℂ))] :=
  MO438294.MO_438294_from_schanuel
    OAI.NumberTheory.Transcendence.schanuel

#print axioms MO_438294
