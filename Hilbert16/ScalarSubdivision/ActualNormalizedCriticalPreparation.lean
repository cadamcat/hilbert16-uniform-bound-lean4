import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.FullCriticalPreparations
import Hilbert16.ScalarSubdivision.JointSignedCriticalPreparation
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.NormalizedSignedPreparationData
import Hilbert16.ScalarSubdivision.PreparationSelection
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockSubdivision
import Hilbert16.ScalarSubdivision.PreparedRatioProfiles
import Hilbert16.ScalarSubdivision.RationalDiskData
import Hilbert16.ScalarSubdivision.RationalRoomRestrictions
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
import Hilbert16.ScalarSubdivision.SignedNearCenterPieces
import Hilbert16.ScalarSubdivision.SignedNearRationalDisks
/-! # The fixed common preparation on later actual signed restrictions -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily)

variable {d a M q m n : ℕ} {A : PolynomialFieldFamily d a} {P Q : ScalarIdentityPiece A}
    {B : UniformBoxForm P} {θ : ℝ} {C : RegularCriticalBranch P B n θ}
    {R : RationalScalarData P M q} {earlier : Fin m → Space (a + 1) → ℝ}

theorem RationalDiskData.signed_normalized_preparationData_restrict_eq
    (R : RationalScalarData P M q) (center : ClockBandCenter a)
    (hsub : Q.region ⊆ P.region) (hcoord : Q.coordinate = P.coordinate)
    (hscalar : Q.scalar = P.scalar) (η : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {ρ : ℝ}
    (D : RationalDiskData ((R.restrictTo hsub hcoord hscalar).signedNear center η hσ) ρ)
    (hN : ∀ x ∈ (signedNearCenterPiece Q center η hσ).region,
      ((R.restrictTo hsub hcoord hscalar).signedNear center η hσ).numerator
        (clockBasePoint (signedNearCenterPiece Q center η hσ) x) ≠ 0) :
    (D.normalizedData hN).preparationData = R.signedNormalizedPreparationData center σ :=
  (RationalDiskData.signed_normalized_preparationData_eq (R.restrictTo hsub hcoord hscalar)
    center η hσ D hN).trans
      (R.signedNormalizedPreparationData_restrictTo center σ hsub hcoord hscalar)

/-- The old full common preparation projects directly to the normalized
data of every later actual signed restriction. No new preparation is
performed after its state or lower-jet cuts.
Source: 09-subdivision.tex:433–470,566–573. -/
def FullCriticalPreparation.actualSignedNormalizedProjection
    (F : FullCriticalPreparation C (jointSignedNormalizedEarlier R C.center earlier))
    (hsub : Q.region ⊆ P.region) (hcoord : Q.coordinate = P.coordinate)
    (hscalar : Q.scalar = P.scalar) (η : ℝ) (b : Bool) {ρ : ℝ}
    (D : RationalDiskData ((R.restrictTo hsub hcoord hscalar).signedNear C.center η
      (stateSign_sign b)) ρ)
    (hN : ∀ x ∈ (signedNearCenterPiece Q C.center η (stateSign_sign b)).region,
      ((R.restrictTo hsub hcoord hscalar).signedNear C.center η (stateSign_sign b)).numerator
        (clockBasePoint (signedNearCenterPiece Q C.center η (stateSign_sign b)) x) ≠ 0)
    (c : Fin F.partition.count) : PreparedFamily (F.partition.cell c) (D.normalizedData hN).preparationData :=
  PreparedFamily.selectData (F.prepared c) (normalizedSignedSlot n m M q b)
    (D.normalizedData hN).preparationData
    (fun k => (preparationData_normalizedSignedSlot C R earlier b k).trans
      (congrArg (fun data => data k)
        (RationalDiskData.signed_normalized_preparationData_restrict_eq R C.center
          hsub hcoord hscalar η (stateSign_sign b) D hN).symm))

variable (F : FullCriticalPreparation C (jointSignedNormalizedEarlier R C.center earlier))
    (hsub : Q.region ⊆ P.region) (hcoord : Q.coordinate = P.coordinate)
    (hscalar : Q.scalar = P.scalar) (η : ℝ) (b : Bool) {ρ : ℝ}
    (D : RationalDiskData ((R.restrictTo hsub hcoord hscalar).signedNear C.center η
      (stateSign_sign b)) ρ)
    (hN : ∀ x ∈ (signedNearCenterPiece Q C.center η (stateSign_sign b)).region,
      ((R.restrictTo hsub hcoord hscalar).signedNear C.center η (stateSign_sign b)).numerator
        (clockBasePoint (signedNearCenterPiece Q C.center η (stateSign_sign b)) x) ≠ 0)

theorem FullCriticalPreparation.actualSignedNormalizedProjection_clock
    (c : OpenClockCell F.partition) :
    preparedClockPiece (signedNearCenterPiece Q C.center η (stateSign_sign b))
      (F.partition.definableCell c.val) c.property
      (F.actualSignedNormalizedProjection hsub hcoord hscalar η b D hN c.val) =
    preparedClockPiece (signedNearCenterPiece Q C.center η (stateSign_sign b))
      (F.partition.definableCell c.val) c.property (F.prepared c.val) := rfl

def FullCriticalPreparation.actualSignedNormalizedProjection_units
    (c : Fin F.partition.count) (E : RealComplexStrongUnits (F.prepared c).unit) :
    RealComplexStrongUnits (F.actualSignedNormalizedProjection hsub hcoord hscalar η b D hN c).unit :=
  E.select (normalizedSignedSlot n m M q b)

theorem FullCriticalPreparation.actualSignedNormalizedProjection_exponent
    (c : Fin F.partition.count) (k : Fin (signedNormalizationCount M q)) :
    (F.actualSignedNormalizedProjection hsub hcoord hscalar η b D hN c).exponent k =
      (F.prepared c).exponent (normalizedSignedSlot n m M q b k) := rfl

theorem FullCriticalPreparation.actualSignedNormalizedProjection_arguments
    (c : Fin F.partition.count) (p : Space a) (τ : ℝ) :
    preparationArguments (F.actualSignedNormalizedProjection hsub hcoord hscalar η b D hN c) p τ =
      preparationArguments (F.prepared c) p τ := rfl

#print axioms RationalDiskData.signed_normalized_preparationData_restrict_eq
#print axioms FullCriticalPreparation.actualSignedNormalizedProjection
#print axioms FullCriticalPreparation.actualSignedNormalizedProjection_clock
#print axioms FullCriticalPreparation.actualSignedNormalizedProjection_units
#print axioms FullCriticalPreparation.actualSignedNormalizedProjection_exponent
#print axioms FullCriticalPreparation.actualSignedNormalizedProjection_arguments

end Hilbert16.ScalarSubdivision
