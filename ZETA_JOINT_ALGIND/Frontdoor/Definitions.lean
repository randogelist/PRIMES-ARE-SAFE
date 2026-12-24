import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.MetricSpace.Perfect
import Mathlib.Analysis.Real.Cardinality

/-!
# FRONTDOOR: fixed definitions and public target

Fixed construction for Lean 4.33.0 with Mathlib
`db584cd6d46c92f209a44c0f1c829460d327499d`.
This module introduces the definitions and public proposition. The concrete
proof assembly is supplied in `ProjectAssembly`; native work-check status
is recorded separately in `FRONTDOOR_ADMISSION.json`.

The paper's variable digit c_(j+1) is `c j` here. Its denominator is
`denom b (j+1)`, and its weight uses `denom b j` and `(j+3)^2`.
The seed absorbs the two fixed summands at exponents 1 and 3.

`T`, `Hfull`, and `alpha` are independently defined. The endpoint identities
and common-anchor identity therefore remain actual proof obligations.
-/

noncomputable section

open scoped BigOperators

namespace NumberTheory.Frontdoor

def denom (b n : ℕ) : ℕ :=
  b ^ (3 ^ (n + 1)) + 1

/-- Polynomial quotient for adjacent cubic denominators when `2 ≤ b`. -/
def ratio (b n : ℕ) : ℕ :=
  let a := b ^ (3 ^ (n + 1))
  a * (a - 1) + 1

def seed (b : ℕ) : ℕ :=
  b ^ 2 - b + 2

def exponent (s : ℝ) : ℝ :=
  2 * (1 - s) / (1 + 2 * s)

def weight (b : ℕ) (s : ℝ) (j : ℕ) : ℕ :=
  min (ratio b j / 2)
    (max ((j + 3) ^ 2) (Nat.ceil ((denom b j : ℝ) ^ exponent s)))

def alphabet (b : ℕ) (s : ℝ) (j : ℕ) : ℕ :=
  ratio b j / weight b s j

def Admissible (b : ℕ) (s : ℝ) (c : ℕ → ℕ) : Prop :=
  ∀ j, 1 ≤ c j ∧ c j ≤ alphabet b s j

def value (b : ℕ) (c : ℕ → ℕ) : ℝ :=
  (seed b : ℝ) / (denom b 0 : ℝ) +
    ∑' j : ℕ, (c j : ℝ) / (denom b (j + 1) : ℝ)

def H (b : ℕ) (s : ℝ) : Set ℝ :=
  value b '' {c : ℕ → ℕ | Admissible b s c}

def T (b : ℕ) : Set ℝ :=
  value b '' {c : ℕ → ℕ | ∀ j, 1 ≤ c j ∧ c j ≤ 2}

def Hfull (b : ℕ) : Set ℝ :=
  value b ''
    {c : ℕ → ℕ | ∀ j, 1 ≤ c j ∧ c j ≤ ratio b j / (j + 3) ^ 2}

def alpha (b : ℕ) : ℝ :=
  ∑' k : ℕ, (1 : ℝ) / ((b ^ (3 ^ k) + 1 : ℕ) : ℝ)

/-- Numerator of the seed plus the first `n` variable digits. -/
def prefixNum (b : ℕ) (c : ℕ → ℕ) : ℕ → ℕ
  | 0 => seed b
  | n + 1 => ratio b n * prefixNum b c n + c n

/--
The exact FRONTDOOR target for a fixed base. The final theorem is intended
to have type `∀ b : ℕ, 2 ≤ b → Statement b`.

Hausdorff dimension has type `ℝ≥0∞`; Hausdorff measure takes the real
exponent `s`. Positive finite critical measure is asserted only for
`0 < s < 1`.
-/
structure Statement (b : ℕ) : Prop where
  endpoint_zero : H b 0 = T b
  endpoint_one : H b 1 = Hfull b
  strict_nested : ∀ s t : ℝ,
    0 ≤ s → s < t → t ≤ 1 → H b s ⊂ H b t
  anchor : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → alpha b ∈ H b s
  location_irrational : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
    ∀ x ∈ H b s,
      x ∈ Set.Ioo (1 / ((b : ℝ) + 1)) (1 / (b : ℝ)) ∧ Irrational x
  continuum : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
    Cardinal.mk {x : ℝ // x ∈ H b s} = Cardinal.continuum
  compact : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → IsCompact (H b s)
  perfect : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → Perfect (H b s)
  dimension : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
    dimH (H b s) = ENNReal.ofReal s
  interior_measure : ∀ s : ℝ, 0 < s → s < 1 →
    0 < MeasureTheory.Measure.hausdorffMeasure s (H b s) ∧
    MeasureTheory.Measure.hausdorffMeasure s (H b s) < ⊤

end NumberTheory.Frontdoor
