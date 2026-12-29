import Hilbert16.ScalarSubdivision.PrecutOuterAnalyticChoices
/-! # Selected complex values shared by every later actual disk -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.Blueprint
open Hilbert16.Preparation (argumentCube)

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

end ActualDisk

end Hilbert16.ScalarSubdivision
