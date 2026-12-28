import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.ExponentialOrdinary
import Hilbert16.ExponentialMonomial.IncrementOrdinary
import Hilbert16.ExponentialMonomial.RateOrdinary
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.LocalExponentSupport
import Hilbert16.PacketCalculus.LocalIncrementAlgebra
import Hilbert16.PacketCalculus.OrdinaryArithmetic
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Ordinary representatives of a descending rate difference

A free node contributes the zero function. A dependent node multiplies the
outer scale by the exponential of its bracket. The bracket adds the supplied
background increment to the scalar-weighted later differences. Each outer
scale coefficient is a supplied representative.
Source: 04-calculus.tex:317–350.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.Retest
open Set
open scoped BigOperators

variable {m n k : ℕ} {b : Space n} {j : Fin m}

/-- The constant representative of one triangular rate coefficient. -/
def rateCoefficientOrdinary (F : FlagSignature m k) (i l : Fin m) :
    OrdinaryCoefficient n b (rateCoefficient F i l b) :=
  ordinaryConstant ((F.coefficient i l : ℂ))

/-- Representative of every coefficient produced by `formalRateDifference`. -/
def rateDifferenceOrdinary (F : FlagSignature m k)
    (outerScale : LaterRate j → CoefficientArray m (ComplexOrdinaryGerm b))
    (outer_support : ∀ i ν, (outerScale i).coeff ν ≠ 0 → ZeroThrough j ν)
    (O : ∀ i ν, OrdinaryCoefficient n b ((outerScale i).coeff ν))
    (backgroundDifference : LaterRate j → LocalIncrement j b)
    (B : ∀ i ν, OrdinaryCoefficient n b ((backgroundDifference i).array.coeff ν))
    (i : LaterRate j) :
    ∀ ν, OrdinaryCoefficient n b
      ((formalRateDifference F outerScale outer_support backgroundDifference i).array.coeff ν) := by
  classical
  by_cases hi : i.val ∈ Set.range F.freeNode
  · intro ν
    refine ordinaryCoefficientRewrite ?_ (zeroIncrementOrdinary (j := j) ν)
    rw [formalRateDifference_free F outerScale outer_support backgroundDifference i hi]
    rfl
  · intro ν
    let later : {l : Fin m // i.val < l} → LocalIncrement j b :=
      fun l => formalRateDifference F outerScale outer_support backgroundDifference
        ⟨l.val, lt_trans i.property l.property⟩
    let laterRep : ∀ l, ∀ μ, OrdinaryCoefficient n b ((later l).array.coeff μ) :=
      fun l => rateDifferenceOrdinary F outerScale outer_support O backgroundDifference B
        ⟨l.val, lt_trans i.property l.property⟩
    let scaled : {l : Fin m // i.val < l} → LocalIncrement j b :=
      fun l => (later l).scale (rateCoefficient F i.val l.val b)
    let scaledRep : ∀ l μ, OrdinaryCoefficient n b ((scaled l).array.coeff μ) :=
      fun l => scaledOrdinary (rateCoefficient F i.val l.val b)
        (rateCoefficientOrdinary F i.val l.val) (later l) (laterRep l)
    let bracket : LocalIncrement j b :=
      (backgroundDifference i).add (LocalIncrement.sum scaled)
    let bracketRep : ∀ μ, OrdinaryCoefficient n b (bracket.array.coeff μ) :=
      fun μ => addedOrdinary (backgroundDifference i) (LocalIncrement.sum scaled)
        (B i) (summedOrdinary scaled scaledRep) μ
    refine ordinaryCoefficientRewrite ?_
      (outerProductOrdinary (outerScale i) (O i) (outer_support i) bracket.exponential
        (exponentialIncrementOrdinary bracket bracketRep) ν)
    rw [formalRateDifference_dependent F outerScale outer_support backgroundDifference i hi]
    rfl
termination_by m - i.val.val
decreasing_by
  have hil := l.property
  change i.val.val < l.val.val at hil
  omega

#print axioms rateCoefficientOrdinary
#print axioms rateDifferenceOrdinary

end Hilbert16.ExponentialMonomial
