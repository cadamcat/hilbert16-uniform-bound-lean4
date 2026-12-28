import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DifferenceOrdinary
import Hilbert16.ExponentialMonomial.ExponentialOrdinary
import Hilbert16.ExponentialMonomial.IncrementOrdinary
import Hilbert16.PacketCalculus.FormalExponential
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.LocalExponentSupport
import Hilbert16.PacketCalculus.LocalIncrementAlgebra
import Hilbert16.PacketCalculus.OrdinaryArithmetic
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Ordinary representatives of a later-rate unit

The unit is the formal exponential of the weighted rate differences. Each
weight `-γ_i` is a constant function, and the exponential representative is
identically zero when its germ is zero.
Source: 04-calculus.tex:337–350.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.Retest
open scoped BigOperators

variable {m n k : ℕ} {b : Space n} {j : Fin m}

/-- Representative of one coefficient of `laterMonomialUnit`. -/
def laterUnitOrdinary (γ : Space m) (difference : LaterRate j → LocalIncrement j b)
    (D : ∀ i ν, OrdinaryCoefficient n b ((difference i).array.coeff ν))
    (ν : FlagExponent m) :
    OrdinaryCoefficient n b ((laterMonomialUnit γ difference).coeff ν) := by
  let family : LaterRate j → LocalIncrement j b :=
    fun i => (difference i).scale
      (ComplexOrdinaryGerm.ofFun (fun _ => (-γ i.val : ℂ)) analyticAt_const)
  let familyRep : ∀ i μ, OrdinaryCoefficient n b ((family i).array.coeff μ) :=
    fun i => scaledOrdinary
      (ComplexOrdinaryGerm.ofFun (fun _ => (-γ i.val : ℂ)) analyticAt_const)
      (ordinaryConstant ((-γ i.val : ℂ))) (difference i) (D i)
  let exponentRep : ∀ μ, OrdinaryCoefficient n b
      ((laterMonomialExponent γ difference).array.coeff μ) :=
    fun μ => ordinaryCoefficientRewrite (by
      rw [laterMonomialExponent]) (summedOrdinary family familyRep μ)
  refine ordinaryCoefficientRewrite ?_
    (exponentialOrdinary (laterMonomialExponent γ difference).array
      (fun μ hμ => ((laterMonomialExponent γ difference).positive μ hμ).pos)
      exponentRep ν)
  rw [laterMonomialUnit_exponential]

/-- The same unit when every difference is the descending rate difference. -/
def rateUnitOrdinary (F : FlagSignature m k) (γ : Space m)
    (outerScale : LaterRate j → CoefficientArray m (ComplexOrdinaryGerm b))
    (outer_support : ∀ i ν, (outerScale i).coeff ν ≠ 0 → ZeroThrough j ν)
    (O : ∀ i ν, OrdinaryCoefficient n b ((outerScale i).coeff ν))
    (backgroundDifference : LaterRate j → LocalIncrement j b)
    (B : ∀ i ν, OrdinaryCoefficient n b ((backgroundDifference i).array.coeff ν))
    (ν : FlagExponent m) :
    OrdinaryCoefficient n b
      ((laterMonomialUnit γ
        (formalRateDifference F outerScale outer_support backgroundDifference)).coeff ν) :=
  laterUnitOrdinary γ
    (formalRateDifference F outerScale outer_support backgroundDifference)
    (rateDifferenceOrdinary F outerScale outer_support O backgroundDifference B) ν

#print axioms laterUnitOrdinary
#print axioms rateUnitOrdinary

end Hilbert16.ExponentialMonomial
