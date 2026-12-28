import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.Support
/-!
# Finite Taylor extraction fibers

A raw support term and a word of strict-positive increments contribute only
when their exponents sum to the requested output exponent. Each such fiber
is finite, including when the raw support contains negative exponents.
-/

namespace Hilbert16.Retest

universe u

variable {n : ℕ}

/-- Contributions to a Taylor coefficient: a raw exponent followed by an
ordered word of increment exponents. -/
def taylorCoefficientFiber (A B : Set (FlagExponent n)) (g : FlagExponent n) :
    Set (FlagExponent n × List (FlagExponent n)) :=
  {p | p.1 ∈ A ∧ (∀ b ∈ p.2, b ∈ B) ∧ p.1 + p.2.sum = g}

/-- Taylor coefficient extraction has finitely many contributions for
prefix-left-finite raw and strict-positive increment supports. -/
theorem finite_taylorCoefficientFiber {A B : Set (FlagExponent n)}
    (hA : PrefixLeftFinite A) (hB : PrefixLeftFinite B)
    (hpos : ∀ b ∈ B, 0 < b) (g : FlagExponent n) :
    (taylorCoefficientFiber A B g).Finite := by
  have hclosure : (AddSubmonoid.closure B : Set (FlagExponent n)).IsPWO :=
    hB.isPWO.addSubmonoid_closure (fun b hb => (hpos b hb).le)
  have hpairs := Set.AddAntidiagonal.finite_of_isPWO hA.isPWO hclosure g
  have hpieces :
      ∀ p ∈ Set.antidiagonal A (AddSubmonoid.closure B) g,
        ((fun l => (p.1, l)) '' coefficientWords B p.2).Finite := by
    intro p _
    exact (finite_coefficientWords hB.isPWO hpos p.2).image (fun l => (p.1, l))
  refine (hpairs.biUnion hpieces).subset ?_
  rintro ⟨a, l⟩ ⟨ha, hletters, hvalue⟩
  have hsum : l.sum ∈ (AddSubmonoid.closure B : Set (FlagExponent n)) := by
    rw [AddSubmonoid.closure_eq_image_sum]
    exact ⟨l, hletters, rfl⟩
  have hp : (a, l.sum) ∈ Set.antidiagonal A (AddSubmonoid.closure B) g :=
    ⟨ha, hsum, hvalue⟩
  exact Set.mem_biUnion hp ⟨l, ⟨hletters, rfl⟩, rfl⟩

/-- A coefficient is an actual finite sum over its Taylor contributions.
The weight supplies the ordinary coefficient derivatives and increment
coefficients required by the selected analytic operation. -/
noncomputable def extractTaylorCoefficient {R : Type u} [AddCommMonoid R]
    {A B : Set (FlagExponent n)}
    (hA : PrefixLeftFinite A) (hB : PrefixLeftFinite B)
    (hpos : ∀ b ∈ B, 0 < b)
    (weight : FlagExponent n × List (FlagExponent n) → R) (g : FlagExponent n) : R := by
  classical
  exact ∑ p ∈ (finite_taylorCoefficientFiber hA hB hpos g).toFinset, weight p

#print axioms finite_taylorCoefficientFiber

end Hilbert16.Retest
