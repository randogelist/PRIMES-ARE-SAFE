import FDSP2_HYPERTRANSCENDENCE.Spine.Ordinary
import FDSP2_HYPERTRANSCENDENCE.Spine.Mixed
import FDSP2_HYPERTRANSCENDENCE.Spine.Weight
import FDSP2_HYPERTRANSCENDENCE.Spine.Characters
import FDSP2_HYPERTRANSCENDENCE.Spine.PrimeBoundary

noncomputable section
namespace NumberTheory.FrontdoorSpecialisation2.Hyper

/-- All the parameters are retained as labels, including derivative order zero. -/
structure Jet where
  h : ℂ
  t : ℝ
  ht : 0 < t
  m : ℕ
  l : ℕ

abbrev Row := Jet ⊕ Ordinary

def rowShift : Row → ℂ := Sum.elim Jet.h Ordinary.h
def rowOrder : Row → ℕ := Sum.elim Jet.m Ordinary.m

def jetValue (ω : Twist) (A : ℂ → ℂ) (j : Jet) (s : ℂ) : ℂ :=
  iteratedDeriv j.m (fun w => iteratedDeriv j.l (transform ω A (w + j.h)) j.t) s

def rowCoeff (b : ℕ) (c : ℕ → ℕ) : Row → ArithmeticFunction ℂ
  | .inl j => ⟨mixedCoeff (weightFunction b c) j.h j.t j.m j.l,
      mixedCoeff_zero (weightFunction b c) j.h j.t j.m j.l⟩
  | .inr u => ⟨ordinaryCoeff u, ordinaryCoeff_zero u⟩

/-- Taylor coefficient of the entire factor with the argument n⁻².
The natural argument r represents the residue used for the character. -/
def jetFactor (j : Jet) (k : ℕ) : ℂ :=
  (k.descFactorial j.l : ℂ) * (j.t : ℂ) ^ (k - j.l)

def amplitude (b : ℕ) (c : ℕ → ℕ) (r : ℕ) : Row → ℕ → ℂ
  | .inl j, k => (coeff b c k : ℂ) * jetFactor j k
  | .inr u, k => if k = 0 then charValue u.χ r else 0

def exponentAt (i : Row) (k : ℕ) : ℂ := rowShift i + 2 * (k : ℂ)

def mode (z : ℂ) (m n : ℕ) : ℂ :=
  (-Complex.log (n : ℂ)) ^ m * (n : ℂ) ^ (-z)

end NumberTheory.FrontdoorSpecialisation2.Hyper

namespace NumberTheory.FrontdoorSpecialisation2.Hyper
open Filter

def CompatibleLevel (S : Finset Row) (Q : ℕ) : Prop :=
  ∀ u : Ordinary, Sum.inr u ∈ S → u.χ.modulus ∣ Q

open scoped Classical in
def atExponent (b : ℕ) (c : ℕ → ℕ) (r : ℕ) (z : ℂ) (m : ℕ) (i : Row) : ℂ :=
  ∑' k : ℕ, if exponentAt i k = z ∧ rowOrder i = m then amplitude b c r i k else 0

def VanishesAtPrimes (b : ℕ) (c : ℕ → ℕ) (S : Finset Row) (a : Row → ℂ) : Prop :=
  ∀ p : ℕ, p.Prime → ∑ i ∈ S, a i * rowCoeff b c i p = 0

def VanishesByMode (b : ℕ) (c : ℕ → ℕ) (S : Finset Row) (a : Row → ℂ)
    (Q : ℕ) : Prop :=
  ∀ r : (ZMod Q)ˣ, ∀ z : ℂ, ∀ m : ℕ,
    ∑ i ∈ S, a i * atExponent b c (r : ZMod Q).val z m i = 0

end NumberTheory.FrontdoorSpecialisation2.Hyper

namespace NumberTheory.FrontdoorSpecialisation2.Hyper

def scale (R : ℝ) (l n : ℕ) : ℂ :=
  (((n : ℝ) ^ R : ℝ) : ℂ) / (-Complex.log (n : ℂ)) ^ l

def frozenCoeff (b : ℕ) (c : ℕ → ℕ) (r : ℕ) (i : Row) (n : ℕ) : ℂ :=
  match i with
  | .inl j => rowCoeff b c (.inl j) n
  | .inr u => charValue u.χ r * mode u.h u.m n

def truncation (b : ℕ) (c : ℕ → ℕ) (r : ℕ) (i : Row) (K n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range K, amplitude b c r i k * mode (exponentAt i k) (rowOrder i) n

end NumberTheory.FrontdoorSpecialisation2.Hyper

end
