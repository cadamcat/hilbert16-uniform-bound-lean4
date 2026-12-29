import Hilbert16.ScalarSubdivision.ActualNormalizedCriticalPreparation
import Hilbert16.ScalarSubdivision.PrecutOuterGeometry
import Hilbert16.ScalarSubdivision.PrecutKernelAnnuli
import Hilbert16.ScalarSubdivision.PrecutDenominatorBounds
/-! # Signed contact annuli from outer monomial ratios -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalyticOn parameterBase)

variable {d a M q m n : ℕ} {A : PolynomialFieldFamily d a} {P Q : ScalarIdentityPiece A}
    {B : UniformBoxForm P} {θ : ℝ} {C : RegularCriticalBranch P B n θ}
    {R : RationalScalarData P M q} {earlier : Fin m → Space (a + 1) → ℝ}

variable (F : FullCriticalPreparation C (jointSignedNormalizedEarlier R C.center earlier))
    (hsub : Q.region ⊆ P.region) (hcoord : Q.coordinate = P.coordinate)
    (hscalar : Q.scalar = P.scalar) (η₀ : ℝ) (b : Bool) {ρ₀ : ℝ}
    (D : RationalDiskData ((R.restrictTo hsub hcoord hscalar).signedNear C.center η₀
      (stateSign_sign b)) ρ₀)
    (hN : ∀ x ∈ (signedNearCenterPiece Q C.center η₀ (stateSign_sign b)).region,
      ((R.restrictTo hsub hcoord hscalar).signedNear C.center η₀ (stateSign_sign b)).numerator
        (clockBasePoint (signedNearCenterPiece Q C.center η₀ (stateSign_sign b)) x) ≠ 0)

/-- Outer coefficient bounds on the original signed-near disk make every
later contact chart an annulus for the signed kernel. The ratio tolerance
is fixed by that kernel before the disk is read.
Source: 09-subdivision.tex:433–477,540–571. -/
theorem precut_signed_kernel_annulus_of_outer_ratios
    (cell : OpenClockCell F.partition)
    (E : RealComplexStrongUnits (F.prepared cell.val).unit)
    (r : Fin (max M q + 1)) (hr : r.val = n + 1)
    (baseline : Space a → ℝ)
    (hbaseline : GloballySubanalyticOn (parameterBase (F.partition.cell cell.val)) baseline)
    {η δ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hδ : 0 < δ) (hηδ : η ≤ δ) :
    let L := signedNearCenterPiece Q C.center η₀ (stateSign_sign b)
    let Rn := D.normalizedData hN
    let N := F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN cell.val
    let T := preparedClockPiece L (F.partition.definableCell cell.val) cell.property N
    ∃ μ : ℝ, 0 < μ ∧
      ∀ {S0 : Set (Space (F.prepared cell.val).argumentCount)} {ε : ℝ}
        (room : CoefficientKernelRoom
          (F.signedNormalizedProjection_units cell.val b E)
          (scaledCoefficientCorrectionData (max M q) q r)
          (preparedExponentClockPower (F.signedNormalizedProjection cell.val b) r : ℝ)
          (fun k => ((F.signedNormalizedProjection cell.val b).argumentExponent k : ℝ))
          (preparedMixedClockPower (F.signedNormalizedProjection cell.val b) r)
          (coefficientContactStateWeight (max M q) q r) S0 ε δ)
        {ρ' : ℝ}
        (D' : RationalDiskData (R.signedNear C.center η₀ (stateSign_sign b)) ρ')
        (hN' : ∀ x ∈ (signedNearCenterPiece P C.center η₀ (stateSign_sign b)).region,
          (R.signedNear C.center η₀ (stateSign_sign b)).numerator
            (clockBasePoint (signedNearCenterPiece P C.center η₀ (stateSign_sign b)) x) ≠ 0)
        (S : ScalarIdentityPiece A),
        let Ck := contactClockPiece T hbaseline η
        S.region ⊆ Ck.region →
        S.coordinate = Ck.coordinate →
        S.scalar = Ck.scalar →
        (∀ x ∈ S.region, (Rn.numerator (clockBasePoint L x)).coeff r.val ≠ 0) →
        (∀ x ∈ S.region, (Rn.denominator (clockBasePoint L x)).coeff 0 ≠ 0) →
        (∀ x ∈ S.region, preparedCoefficientContactBaseline Rn N baseline
          (fun j => x (Fin.castAdd 2 j)) ∈ S0) →
        (∀ x ∈ S.region, ∀ k, k ≠ n + 1 →
          |((D'.normalizedData hN').numerator
              (clockBasePoint (signedNearCenterPiece P C.center η₀ (stateSign_sign b)) x)).coeff k /
            ((D'.normalizedData hN').numerator
              (clockBasePoint (signedNearCenterPiece P C.center η₀ (stateSign_sign b)) x)).coeff
                (n + 1)| *
            ((signedNearCenterPiece P C.center η₀ (stateSign_sign b)).coordinate x).2 ^ k /
              ((signedNearCenterPiece P C.center η₀ (stateSign_sign b)).coordinate x).2 ^
                (n + 1) < μ) →
        (∀ x ∈ S.region, ∀ k, 0 < k → k ≤ q →
          |((D'.normalizedData hN').denominator
              (clockBasePoint (signedNearCenterPiece P C.center η₀ (stateSign_sign b)) x)).coeff k| *
            ((signedNearCenterPiece P C.center η₀ (stateSign_sign b)).coordinate x).2 ^ k < μ) →
        ∃ G : ScalarPieceSubdivision S, ∀ k, Nonempty (AnnulusForm (G.piece k) ε) := by
  intro L Rn N T
  obtain ⟨μ, hμ, hann⟩ :=
    precut_signed_kernel_annulus_of_mixed_ratios F hsub hcoord hscalar η₀ b D hN
      cell E r baseline hbaseline hη hη1 hδ hηδ
  refine ⟨μ, hμ, ?_⟩
  intro S0 ε0 room ρ' D' hN' S Ck hreg hpiece hscale hlead hden hbase hnum hcoeff
  apply hann room S hreg hpiece hscale hlead hden hbase
  intro x hx k
  have hm := hreg hx
  change x ∈ T.region ∧ _ ∧ _ ∧ _ at hm
  have hmem : x ∈ preparedClockRegion L (F.partition.cell cell.val) := by
    simpa only [T, preparedClockPiece_region_eq] using hm.1
  exact actualCoefficientMixedRatios_of_signedNear_disk R hsub hcoord hscalar
    C.center η₀ (stateSign_sign b) D' hN' D hN r hr hmem.1 (hnum x hx) (hcoeff x hx) k

end Hilbert16.ScalarSubdivision
