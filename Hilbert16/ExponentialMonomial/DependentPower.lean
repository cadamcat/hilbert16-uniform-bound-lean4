import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Correction
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.LocalExponentSupport
import Hilbert16.PacketCalculus.LocalIncrementAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.MonomialShift
import Hilbert16.Retest.PrefixSupport
/-!
# Dependent-power outer scale of a later rate

An integer power of a dependent scale is an analytic background factor times
a monomial in strictly later rates. That monomial is the outer scale in the
triangular rate-difference equation. Its exponent vanishes through every
earlier band, so the formal difference keeps strict positive owning order.
Source: 04-calculus.tex:317–336.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.Retest

variable {m n k : ℕ} {b : Space n}

/-- The later-rate exponent of `Z_i^p`: coordinate `l` is `-p a_il` for
`l > i`, and zero otherwise. -/
def laterShiftExponent (F : FlagSignature m k) (i : Fin m) (p : ℕ) : Space m :=
  fun l => if i < l then -((p : ℝ) * F.coefficient i l) else 0

theorem laterShiftExponent_early (F : FlagSignature m k) (i l : Fin m) (p : ℕ) (hl : l ≤ i) :
    laterShiftExponent F i p l = 0 := by
  simp [laterShiftExponent, not_lt.mpr hl]

theorem laterShiftExponent_later (F : FlagSignature m k) (i l : Fin m) (p : ℕ) (hl : i < l) :
    laterShiftExponent F i p l = -((p : ℝ) * F.coefficient i l) := by
  simp [laterShiftExponent, hl]

/-- The formal outer scale is that single later monomial, with the analytic
background factor as its ordinary coefficient. -/
def dependentPowerArray (F : FlagSignature m k) (i : Fin m) (p : ℕ)
    (coeff : ComplexOrdinaryGerm b) : CoefficientArray m (ComplexOrdinaryGerm b) :=
  CoefficientArray.single (exponentOfCoordinates m (laterShiftExponent F i p)) coeff

theorem dependentPower_zeroThrough (F : FlagSignature m k) (i j : Fin m) (hij : j < i) (p : ℕ)
    (coeff : ComplexOrdinaryGerm b) (ν : FlagExponent m)
    (hν : (dependentPowerArray F i p coeff).coeff ν ≠ 0) :
    ZeroThrough j ν := by
  have hsub := CoefficientArray.support_single_subset
    (exponentOfCoordinates m (laterShiftExponent F i p)) coeff
  have hν' : ν = exponentOfCoordinates m (laterShiftExponent F i p) :=
    Set.mem_singleton_iff.mp (hsub (Function.mem_support.mpr hν))
  intro l hl
  rw [hν', exponentCoordinates_ofCoordinates]
  exact laterShiftExponent_early F i l p (le_trans hl (le_of_lt hij))

/-- The outer scale of each strictly later node, seen from band `j`. -/
def monomialOuterScale (F : FlagSignature m k) (j : Fin m) (i : LaterRate j)
    (coeff : ComplexOrdinaryGerm b) : CoefficientArray m (ComplexOrdinaryGerm b) :=
  dependentPowerArray F i.val 1 coeff

theorem monomialOuterScale_zeroThrough (F : FlagSignature m k) (j : Fin m) (i : LaterRate j)
    (coeff : ComplexOrdinaryGerm b) (ν : FlagExponent m)
    (hν : (monomialOuterScale F j i coeff).coeff ν ≠ 0) :
    ZeroThrough j ν :=
  dependentPower_zeroThrough F i.val j i.property 1 coeff ν hν

/-- The descending rate difference at band `j`. The outer scale is the
dependent-power monomial; the background increment is supplied by the caller. -/
def monomialRateDifference (F : FlagSignature m k) (j : Fin m)
    (scaleCoeff : LaterRate j → ComplexOrdinaryGerm b)
    (backgroundDifference : LaterRate j → LocalIncrement j b) :
    LaterRate j → LocalIncrement j b :=
  fun i => formalRateDifference F (fun r => monomialOuterScale F j r (scaleCoeff r))
    (fun r ν hν => monomialOuterScale_zeroThrough F j r (scaleCoeff r) ν hν)
    backgroundDifference i

/-- The later-rate unit built from those differences. -/
def bandCorrectionUnit (F : FlagSignature m k) (γ : Space m) (j : Fin m)
    (scaleCoeff : LaterRate j → ComplexOrdinaryGerm b)
    (backgroundDifference : LaterRate j → LocalIncrement j b) :
    CoefficientArray m (ComplexOrdinaryGerm b) :=
  laterMonomialUnit γ (monomialRateDifference F j scaleCoeff backgroundDifference)

theorem bandCorrectionUnit_constant (F : FlagSignature m k) (γ : Space m) (j : Fin m)
    (scaleCoeff : LaterRate j → ComplexOrdinaryGerm b)
    (backgroundDifference : LaterRate j → LocalIncrement j b) :
    (bandCorrectionUnit F γ j scaleCoeff backgroundDifference).coeff 0 = 1 :=
  laterMonomialUnit_constant γ (monomialRateDifference F j scaleCoeff backgroundDifference)

/-- The strict positive owning part of each later background.
Source: 04-calculus.tex:317–324. -/
def backgroundIncrement {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (sign : Bool) (j : Fin m) :
    LaterRate j → LocalIncrement j b :=
  fun i => positiveBackgroundPart C sign j i.val

/-- The later-rate unit whose background increments come from the packet. -/
def packetBandUnit {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (γ : Space m) (sign : Bool) (j : Fin m)
    (scaleCoeff : LaterRate j → ComplexOrdinaryGerm b) :
    CoefficientArray m (ComplexOrdinaryGerm b) :=
  bandCorrectionUnit F γ j scaleCoeff (backgroundIncrement C sign j)

theorem packetBandUnit_constant {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (γ : Space m) (sign : Bool) (j : Fin m)
    (scaleCoeff : LaterRate j → ComplexOrdinaryGerm b) :
    (packetBandUnit C γ sign j scaleCoeff).coeff 0 = 1 :=
  bandCorrectionUnit_constant F γ j scaleCoeff (backgroundIncrement C sign j)

/-- The displayed monomial times that instantiated unit. -/
def bandCorrectedTree (F : FlagSignature m k) (γ : Space m) (j : Fin m)
    (scaleCoeff : LaterRate j → ComplexOrdinaryGerm b)
    (backgroundDifference : LaterRate j → LocalIncrement j b) :
    PacketTree m n b :=
  correctedTree γ (monomialRateDifference F j scaleCoeff backgroundDifference)

end Hilbert16.ExponentialMonomial

#print axioms Hilbert16.ExponentialMonomial.dependentPower_zeroThrough
#print axioms Hilbert16.ExponentialMonomial.monomialOuterScale_zeroThrough
#print axioms Hilbert16.ExponentialMonomial.bandCorrectionUnit_constant
#print axioms Hilbert16.ExponentialMonomial.packetBandUnit_constant
