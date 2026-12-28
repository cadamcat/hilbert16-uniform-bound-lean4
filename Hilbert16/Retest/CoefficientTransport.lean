import Mathlib.Algebra.Group.Pi.Basic
import Hilbert16.Retest.CoefficientFiber
import Hilbert16.Retest.PrefixSupport
/-!
# Transport by finite coefficient extraction

Each Taylor contribution acts additively on its raw ordinary coefficient.
Summing over the proved finite fiber therefore transports coefficient
identities, including zero, before any numerical realization is chosen.
-/

namespace Hilbert16.Retest

universe u v

variable {n : ℕ} {R : Type u} {S : Type v}
variable [AddCommMonoid R] [AddCommMonoid S]

/-- Coefficient transport with fixed additive Taylor-jet maps. The raw
support is specified independently of the coefficient array. -/
noncomputable def coefficientTransport {A B : Set (FlagExponent n)}
    (hA : PrefixLeftFinite A) (hB : PrefixLeftFinite B)
    (hpos : ∀ b ∈ B, 0 < b)
    (jet : FlagExponent n × List (FlagExponent n) → R →+ S) :
    (FlagExponent n → R) →+ (FlagExponent n → S) where
  toFun c g := extractTaylorCoefficient hA hB hpos (fun p => jet p (c p.1)) g
  map_zero' := by
    funext g
    simp [extractTaylorCoefficient]
  map_add' c d := by
    funext g
    simp [extractTaylorCoefficient, Finset.sum_add_distrib]

/-- Equality of raw ordinary germs on the retained support implies equality
of every transported coefficient, including all collision sums. -/
theorem coefficientTransport_congr {A B : Set (FlagExponent n)}
    (hA : PrefixLeftFinite A) (hB : PrefixLeftFinite B)
    (hpos : ∀ b ∈ B, 0 < b)
    (jet : FlagExponent n × List (FlagExponent n) → R →+ S)
    {c d : FlagExponent n → R} (h : Set.EqOn c d A) :
    coefficientTransport hA hB hpos jet c = coefficientTransport hA hB hpos jet d := by
  classical
  funext g
  change extractTaylorCoefficient hA hB hpos (fun p => jet p (c p.1)) g =
    extractTaylorCoefficient hA hB hpos (fun p => jet p (d p.1)) g
  unfold extractTaylorCoefficient
  apply Finset.sum_congr rfl
  intro p hp
  have hpfiber : p ∈ taylorCoefficientFiber A B g := by simpa using hp
  exact congrArg (jet p) (h hpfiber.1)

#print axioms coefficientTransport
#print axioms coefficientTransport_congr

end Hilbert16.Retest
