import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ActualNormalizedCriticalPreparation
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoefficientRationalCorrection
import Hilbert16.ScalarSubdivision.ComplexStrongUnits
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.FullCriticalPreparations
import Hilbert16.ScalarSubdivision.JointSignedCriticalPreparation
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.NormalizedSignedPreparationData
import Hilbert16.ScalarSubdivision.PrecutOuterAnalyticChoices
import Hilbert16.ScalarSubdivision.PreparationSelection
import Hilbert16.ScalarSubdivision.PureTimeSplit
import Hilbert16.ScalarSubdivision.RationalDiskData
import Hilbert16.ScalarSubdivision.RationalRoomRestrictions
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
import Hilbert16.ScalarSubdivision.SignedNearCenterPieces
import Hilbert16.ScalarSubdivision.SignedNearRationalDisks
import Hilbert16.ScalarSubdivision.SplitAnalyticField
/-! # Selected complex values shared by every later actual disk -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.Blueprint
open Hilbert16.Preparation (argumentCube)

/-- Selection copies one complex value. The real unit function stays
attached to its own extension.
Source: 09-subdivision.tex:69–76,433–470. -/
theorem RealComplexStrongUnits.select_value
    {arg unitCount slotCount : ℕ} {U : Fin unitCount → Space arg → ℝ}
    (E : RealComplexStrongUnits U) (s : Fin slotCount → Fin unitCount)
    (k : Fin slotCount) (z : ComplexSpace arg) :
    (E.select s).value k z = E.value (s k) z := rfl

/-- The rational correction reads only the selected complex values.
Source: 09-subdivision.tex:326–340,467–477. -/
theorem coefficientRationalFunction_select
    {arg unitCount slotCount N q : ℕ} {U : Fin unitCount → Space arg → ℝ}
    (E : RealComplexStrongUnits U) (s : Fin slotCount → Fin unitCount)
    (C : CoefficientRationalData slotCount N q)
    (z : ComplexSpace (arg + (N + q))) :
    coefficientRationalFunction (E.select s) C z =
      coefficientRationalFormula C (fun k => E.value (s k) (coefficientUnitArguments z))
        (coefficientNumeratorArguments z) (coefficientDenominatorArguments z) := by
  unfold coefficientRationalFunction RealComplexStrongUnits.select
  rfl

variable {d a M q m n : ℕ} {A : PolynomialFieldFamily d a} {P Q : ScalarIdentityPiece A}
    {B : UniformBoxForm P} {θ : ℝ} {C : RegularCriticalBranch P B n θ}
    {R : RationalScalarData P M q} {earlier : Fin m → Space (a + 1) → ℝ}

theorem FullCriticalPreparation.signedNormalizedProjection_units_value
    (F : FullCriticalPreparation C (jointSignedNormalizedEarlier R C.center earlier))
    (c : Fin F.partition.count) (b : Bool)
    (E : RealComplexStrongUnits (F.prepared c).unit)
    (k : Fin (signedNormalizationCount M q))
    (z : ComplexSpace (F.prepared c).argumentCount) :
    (F.signedNormalizedProjection_units c b E).value k z =
      E.value (normalizedSignedSlot n m M q b k) z := rfl

theorem FullCriticalPreparation.signedNormalizedProjection_units_value_fn
    (F : FullCriticalPreparation C (jointSignedNormalizedEarlier R C.center earlier))
    (c : Fin F.partition.count) (b : Bool)
    (E : RealComplexStrongUnits (F.prepared c).unit) :
    (F.signedNormalizedProjection_units c b E).value =
      (E.select (normalizedSignedSlot n m M q b)).value := by
  funext k z
  rw [FullCriticalPreparation.signedNormalizedProjection_units_value F c b E k z,
    RealComplexStrongUnits.select_value E (normalizedSignedSlot n m M q b) k z]

/-- On a real argument of the original domain, the signed correction
equals the formula in the original prepared units.
Source: 09-subdivision.tex:69–76,326–340,433–470. -/
theorem FullCriticalPreparation.signed_coefficientRationalFunction_prepared
    (F : FullCriticalPreparation C (jointSignedNormalizedEarlier R C.center earlier))
    (c : Fin F.partition.count) (b : Bool)
    (E : RealComplexStrongUnits (F.prepared c).unit)
    {N q' : ℕ} (C : CoefficientRationalData (signedNormalizationCount M q) N q')
    (x : Space ((F.prepared c).argumentCount + (N + q')))
    (hY : complexify (coefficientUnitArguments x) ∈ E.domain) :
    coefficientRationalFunction (F.signedNormalizedProjection_units c b E) C (complexify x) =
      (coefficientRationalFormula C
        (fun k => (F.prepared c).unit (normalizedSignedSlot n m M q b k)
          (coefficientUnitArguments x))
        (coefficientNumeratorArguments x) (coefficientDenominatorArguments x) : ℝ) := by
  have hdom : complexify (coefficientUnitArguments x) ∈
      (F.signedNormalizedProjection_units c b E).domain :=
    hY
  rw [coefficientRationalFunction_real (F.signedNormalizedProjection_units c b E) C x hdom]
  refine congrArg Complex.ofReal ?_
  refine congrArg (fun U => coefficientRationalFormula C U
      (coefficientNumeratorArguments x) (coefficientDenominatorArguments x)) ?_
  funext k
  exact congr_fun
    (show (F.signedNormalizedProjection c b).unit k =
      (F.prepared c).unit (normalizedSignedSlot n m M q b k) from rfl)
    (coefficientUnitArguments x)

section ActualDisk

variable (F : FullCriticalPreparation C (jointSignedNormalizedEarlier R C.center earlier))
    (hsub : Q.region ⊆ P.region) (hcoord : Q.coordinate = P.coordinate)
    (hscalar : Q.scalar = P.scalar) (η₀ : ℝ) (b : Bool) {ρ₀ : ℝ}
    (D : RationalDiskData ((R.restrictTo hsub hcoord hscalar).signedNear C.center η₀
      (stateSign_sign b)) ρ₀)
    (hN : ∀ x ∈ (signedNearCenterPiece Q C.center η₀ (stateSign_sign b)).region,
      ((R.restrictTo hsub hcoord hscalar).signedNear C.center η₀ (stateSign_sign b)).numerator
        (clockBasePoint (signedNearCenterPiece Q C.center η₀ (stateSign_sign b)) x) ≠ 0)

theorem FullCriticalPreparation.actualSignedNormalizedProjection_units_value
    (c : Fin F.partition.count)
    (E : RealComplexStrongUnits (F.prepared c).unit)
    (k : Fin (signedNormalizationCount M q))
    (z : ComplexSpace (F.prepared c).argumentCount) :
    (F.actualSignedNormalizedProjection_units hsub hcoord hscalar η₀ b D hN c E).value k z =
      E.value (normalizedSignedSlot n m M q b k) z := rfl

theorem FullCriticalPreparation.actualSignedNormalizedProjection_units_value_fn
    (c : Fin F.partition.count)
    (E : RealComplexStrongUnits (F.prepared c).unit) :
    (F.actualSignedNormalizedProjection_units hsub hcoord hscalar η₀ b D hN c E).value =
      (E.select (normalizedSignedSlot n m M q b)).value := by
  funext k z
  rw [FullCriticalPreparation.actualSignedNormalizedProjection_units_value
      F hsub hcoord hscalar η₀ b D hN c E k z,
    RealComplexStrongUnits.select_value E (normalizedSignedSlot n m M q b) k z]

/-- On a real argument of the original domain, the later actual disk
uses the same prepared-unit formula as the signed projection.
Source: 09-subdivision.tex:69–76,326–340,433–470. -/
theorem FullCriticalPreparation.actual_coefficientRationalFunction_prepared
    (c : Fin F.partition.count)
    (E : RealComplexStrongUnits (F.prepared c).unit)
    {N q' : ℕ} (C : CoefficientRationalData (signedNormalizationCount M q) N q')
    (x : Space ((F.prepared c).argumentCount + (N + q')))
    (hY : complexify (coefficientUnitArguments x) ∈ E.domain) :
    coefficientRationalFunction
        (F.actualSignedNormalizedProjection_units hsub hcoord hscalar η₀ b D hN c E) C
        (complexify x) =
      (coefficientRationalFormula C
        (fun k => (F.prepared c).unit (normalizedSignedSlot n m M q b k)
          (coefficientUnitArguments x))
        (coefficientNumeratorArguments x) (coefficientDenominatorArguments x) : ℝ) := by
  have hdom : complexify (coefficientUnitArguments x) ∈
      (F.actualSignedNormalizedProjection_units hsub hcoord hscalar η₀ b D hN c E).domain :=
    hY
  rw [coefficientRationalFunction_real
    (F.actualSignedNormalizedProjection_units hsub hcoord hscalar η₀ b D hN c E) C x hdom]
  refine congrArg Complex.ofReal ?_
  refine congrArg (fun U => coefficientRationalFormula C U
      (coefficientNumeratorArguments x) (coefficientDenominatorArguments x)) ?_
  funext k
  exact congr_fun
    (FullCriticalPreparation.actualSignedNormalizedProjection_unit_prepared
      F hsub hcoord hscalar η₀ b D hN c k)
    (coefficientUnitArguments x)

/-- At a real argument in the original domain, the later disk and the
signed projection return one correction.
Source: 09-subdivision.tex:433–470. -/
theorem FullCriticalPreparation.actual_signed_coefficientRationalFunction_prepared
    (c : Fin F.partition.count)
    (E : RealComplexStrongUnits (F.prepared c).unit)
    {N q' : ℕ} (C : CoefficientRationalData (signedNormalizationCount M q) N q')
    (x : Space ((F.prepared c).argumentCount + (N + q')))
    (hY : complexify (coefficientUnitArguments x) ∈ E.domain) :
    coefficientRationalFunction
        (F.actualSignedNormalizedProjection_units hsub hcoord hscalar η₀ b D hN c E) C
        (complexify x) =
      coefficientRationalFunction (F.signedNormalizedProjection_units c b E) C (complexify x) :=
  (FullCriticalPreparation.actual_coefficientRationalFunction_prepared
      F hsub hcoord hscalar η₀ b D hN c E C x hY).trans
    (FullCriticalPreparation.signed_coefficientRationalFunction_prepared F c b E C x hY).symm

/-- A scalar room fixed on the signed projection represents the later
actual correction on every real argument in the original domain.
Source: 09-subdivision.tex:467–477,563–571. -/
theorem precutScalarRoom_actual_re
    (c : Fin F.partition.count)
    (E : RealComplexStrongUnits (F.prepared c).unit)
    {N q' : ℕ}
    (C : CoefficientRationalData (signedNormalizationCount M q) N q')
    (exponents : Fin (F.prepared c).argumentCount → ℚ)
    (ordinary : Space a → Space (F.prepared c).argumentCount)
    (weights : Fin ((F.prepared c).argumentCount + (N + q')) → ℝ)
    {ε δ : ℝ}
    (room : CoefficientScalarRoom (F.signedNormalizedProjection_units c b E)
      C exponents ordinary weights ε δ)
    (k : Fin room.count) (p : Space a)
    (X : Space ((F.prepared c).argumentCount + (N + q')))
    (hp : ordinary p ∈ argumentCube (F.prepared c).argumentCount)
    (hY : complexify (coefficientUnitArguments
      (splitArgumentMap exponents (Fin.append (ordinary p) X))) ∈ E.domain) :
    (coefficientRationalFunction
        (F.actualSignedNormalizedProjection_units hsub hcoord hscalar η₀ b D hN c E) C
        (complexify (splitArgumentMap exponents (Fin.append (ordinary p) X)))).re =
      room.baseline p * (room.factors k).value p X 0 := by
  let x := splitArgumentMap exponents (Fin.append (ordinary p) X)
  have hsame := FullCriticalPreparation.actual_signed_coefficientRationalFunction_prepared
    F hsub hcoord hscalar η₀ b D hN c E C x hY
  have harg := splitArgumentMap_complexify exponents (Fin.append (ordinary p) X)
  have hrep := room.representation k p X hp
  have hsigned : (coefficientRationalFunction (F.signedNormalizedProjection_units c b E) C
      (complexify x)).re = room.baseline p * (room.factors k).value p X 0 :=
    (congrArg (fun z => (coefficientRationalFunction
      (F.signedNormalizedProjection_units c b E) C z).re) harg).symm.trans hrep
  exact (congrArg Complex.re hsame).trans hsigned

end ActualDisk

#print axioms RealComplexStrongUnits.select_value
#print axioms coefficientRationalFunction_select
#print axioms FullCriticalPreparation.signedNormalizedProjection_units_value
#print axioms FullCriticalPreparation.signedNormalizedProjection_units_value_fn
#print axioms FullCriticalPreparation.signed_coefficientRationalFunction_prepared
#print axioms FullCriticalPreparation.actualSignedNormalizedProjection_units_value
#print axioms FullCriticalPreparation.actualSignedNormalizedProjection_units_value_fn
#print axioms FullCriticalPreparation.actual_coefficientRationalFunction_prepared
#print axioms FullCriticalPreparation.actual_signed_coefficientRationalFunction_prepared
#print axioms precutScalarRoom_actual_re

end Hilbert16.ScalarSubdivision
