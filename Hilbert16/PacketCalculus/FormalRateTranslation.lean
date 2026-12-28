import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.FormalExponential
import Hilbert16.PacketCalculus.LocalExponentSupport
import Hilbert16.PacketCalculus.LocalIncrementAlgebra
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Descending formal translation of later rates

The exact triangular rate-difference equation has a recursively constructed
formal solution from last node to first. Strictly positive
owning order is retained throughout its finite Taylor coefficients.
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Hilbert16.Retest
open scoped BigOperators

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {j : Fin m}

/-- Only strictly later rates are translated at this transition. -/
abbrev LaterRate (j : Fin m) := {i : Fin m // j < i}

/-- The original affine row weights are analytic constant germs. -/
def rateCoefficient (F : FlagSignature m k) (i l : Fin m) (b : Space n) :
    ComplexOrdinaryGerm b :=
  ComplexOrdinaryGerm.ofFun (fun _ => (F.coefficient i l : ℂ)) analyticAt_const

/-- The bracket exponent retains the actual background difference and
only strictly later rate differences. Source: 04-calculus.tex:317–324. -/
def formalRateExponent (F : FlagSignature m k)
    (backgroundDifference : LaterRate j → LocalIncrement j b)
    (i : LaterRate j) (later : {l : Fin m // i.val < l} → LocalIncrement j b) :
    LocalIncrement j b :=
  (backgroundDifference i).add (LocalIncrement.sum (fun l =>
    (later l).scale (rateCoefficient F i.val l.val b)))

/-- Descending triangular recursion in the actual dependent node order.
The outer scales have zero owning and earlier exponents; their later
negative shifts are allowed. No derivative or translation closure is a
premise. Source: 04-calculus.tex:315–350. -/
def formalRateDifference (F : FlagSignature m k)
    (outerScale : LaterRate j → CoefficientArray m (ComplexOrdinaryGerm b))
    (outer_support : ∀ i ν, (outerScale i).coeff ν ≠ 0 → ZeroThrough j ν)
    (backgroundDifference : LaterRate j → LocalIncrement j b)
    (i : LaterRate j) : LocalIncrement j b := by
  classical
  exact if i.val ∈ Set.range F.freeNode then LocalIncrement.zero j b else
    LocalIncrement.mulOuter (outerScale i) (outer_support i)
      (formalRateExponent F backgroundDifference i (fun l =>
        formalRateDifference F outerScale outer_support backgroundDifference
          ⟨l.val, lt_trans i.property l.property⟩)).exponential
termination_by m - i.val.val
decreasing_by
  have hil := l.property
  change i.val.val < l.val.val at hil
  omega

theorem formalRateDifference_free (F : FlagSignature m k)
    (outerScale : LaterRate j → CoefficientArray m (ComplexOrdinaryGerm b))
    (outer_support : ∀ i ν, (outerScale i).coeff ν ≠ 0 → ZeroThrough j ν)
    (backgroundDifference : LaterRate j → LocalIncrement j b)
    (i : LaterRate j) (hi : i.val ∈ Set.range F.freeNode) :
    (formalRateDifference F outerScale outer_support backgroundDifference i).array = 0 := by
  rw [formalRateDifference, ite_eq_left hi]
  rfl

/-- The constructed dependent difference satisfies the exact finite
coefficient version of Z_k' times (exp(bracket)-1). -/
theorem formalRateDifference_dependent (F : FlagSignature m k)
    (outerScale : LaterRate j → CoefficientArray m (ComplexOrdinaryGerm b))
    (outer_support : ∀ i ν, (outerScale i).coeff ν ≠ 0 → ZeroThrough j ν)
    (backgroundDifference : LaterRate j → LocalIncrement j b)
    (i : LaterRate j) (hi : i.val ∉ Set.range F.freeNode) :
    (formalRateDifference F outerScale outer_support backgroundDifference i).array =
      outerScale i * (formalRateExponent F backgroundDifference i (fun l =>
        formalRateDifference F outerScale outer_support backgroundDifference
          ⟨l.val, lt_trans i.property l.property⟩)).exponential.array := by
  rw [formalRateDifference, ite_eq_right hi]
  rfl

theorem formalRateDifference_positive (F : FlagSignature m k)
    (outerScale : LaterRate j → CoefficientArray m (ComplexOrdinaryGerm b))
    (outer_support : ∀ i ν, (outerScale i).coeff ν ≠ 0 → ZeroThrough j ν)
    (backgroundDifference : LaterRate j → LocalIncrement j b)
    (i : LaterRate j) (ν : FlagExponent m)
    (hν : (formalRateDifference F outerScale outer_support backgroundDifference i).array.coeff ν ≠ 0) :
    (∀ l, l < j → exponentCoordinates m ν l = 0) ∧ 0 < exponentCoordinates m ν j :=
  (formalRateDifference F outerScale outer_support backgroundDifference i).positive ν hν

/-- The correction of a later exponential monomial uses exactly the
constructed rate differences, with the original real exponent weights. -/
def laterMonomialExponent (γ : Space m) (difference : LaterRate j → LocalIncrement j b) :
    LocalIncrement j b :=
  LocalIncrement.sum (fun i : LaterRate j =>
    (difference i).scale (ComplexOrdinaryGerm.ofFun (fun _ => (-γ i.val : ℂ)) analyticAt_const))

def laterMonomialUnit (γ : Space m) (difference : LaterRate j → LocalIncrement j b) :
    CoefficientArray m (ComplexOrdinaryGerm b) :=
  1 + (laterMonomialExponent γ difference).exponential.array

/-- The unit is the complete finite-fiber formal exponential of the
same rate-difference exponent. Source: 04-calculus.tex:337–350. -/
theorem laterMonomialUnit_exponential (γ : Space m)
    (difference : LaterRate j → LocalIncrement j b) :
    laterMonomialUnit γ difference =
      formalExponential (laterMonomialExponent γ difference).array
        (fun ν hν => ((laterMonomialExponent γ difference).positive ν hν).pos) := by
  unfold laterMonomialUnit
  rw [LocalIncrement.exponential_array]
  abel

theorem laterMonomialUnit_constant (γ : Space m)
    (difference : LaterRate j → LocalIncrement j b) :
    (laterMonomialUnit γ difference).coeff 0 = 1 := by
  rw [laterMonomialUnit_exponential, formalExponential_constant]

/-- Every nonconstant correction has strict positive local order; no
later-coordinate nonnegativity has been imposed. -/
theorem laterMonomialUnit_support (γ : Space m)
    (difference : LaterRate j → LocalIncrement j b) (ν : FlagExponent m)
    (hν : (laterMonomialUnit γ difference).coeff ν ≠ 0) :
    ν = 0 ∨ PositiveAt j ν := by
  rw [laterMonomialUnit_exponential] at hν
  exact closure_positiveAt (laterMonomialExponent γ difference).positive
    (formalExponential_support (laterMonomialExponent γ difference).array _ hν)

theorem laterMonomialUnit_nonnegative (γ : Space m)
    (difference : LaterRate j → LocalIncrement j b) (ν : FlagExponent m) (hν : ν < 0) :
    (laterMonomialUnit γ difference).coeff ν = 0 := by
  by_contra hn
  rcases laterMonomialUnit_support γ difference ν hn with hz | hp
  · exact (ne_of_lt hν) hz
  · exact (not_lt_of_ge hp.pos.le) hν

end Hilbert16.PacketCalculus

#print axioms Hilbert16.PacketCalculus.formalRateDifference
#print axioms Hilbert16.PacketCalculus.formalRateDifference_free
#print axioms Hilbert16.PacketCalculus.formalRateDifference_dependent
#print axioms Hilbert16.PacketCalculus.formalRateDifference_positive
#print axioms Hilbert16.PacketCalculus.laterMonomialUnit_exponential
#print axioms Hilbert16.PacketCalculus.laterMonomialUnit_constant
#print axioms Hilbert16.PacketCalculus.laterMonomialUnit_support
#print axioms Hilbert16.PacketCalculus.laterMonomialUnit_nonnegative
