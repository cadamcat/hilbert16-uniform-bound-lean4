import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.SmallScaleContactAnnuli
import Hilbert16.RegularSubdivision.Box.SmallScaleContactCharts
import Hilbert16.RegularSubdivision.BoxRegularity
import Hilbert16.ScalarSubdivision.ActualNormalizedCriticalPreparation
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoefficientIndexWeights
import Hilbert16.ScalarSubdivision.ContactCharts
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchPhysicalField
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.FullCriticalPreparations
import Hilbert16.ScalarSubdivision.JointSignedCriticalPreparation
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.NormalizedSignedPreparationData
import Hilbert16.ScalarSubdivision.PrecutOuterAnalyticChoices
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockSubdivision
import Hilbert16.ScalarSubdivision.PreparedCoefficientContactInput
import Hilbert16.ScalarSubdivision.PreparedCoefficientCorrectionProfiles
import Hilbert16.ScalarSubdivision.PureTimeContact
import Hilbert16.ScalarSubdivision.PureTimeContactCharts
import Hilbert16.ScalarSubdivision.RationalDiskData
import Hilbert16.ScalarSubdivision.RationalRoomRestrictions
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.RestrictedSubdivision
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
import Hilbert16.ScalarSubdivision.SignedNearCenterPieces
import Hilbert16.ScalarSubdivision.SignedNearRationalDisks
import Hilbert16.ScalarSubdivision.SmallScaleInnerOuter
/-! # One pure-time overlap of the far child is a signed kernel annulus -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.RegularSubdivision (RegBox regBox_of_nozero BoxStateRegular RegAnn)

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalyticOn parameterBase)

variable {d a M q m n : ℕ} {A : PolynomialFieldFamily d a} {P Q : ScalarIdentityPiece A}
    {B : UniformBoxForm P} {θ : ℝ} {C : RegularCriticalBranch P B n θ}
    {R : RationalScalarData P M q} {earlier : Fin m → Space (a + 1) → ℝ}

variable (F : FullCriticalPreparation C (jointSignedNormalizedEarlier R C.center earlier))
    (hsub : Q.region ⊆ P.region) (hcoord : Q.coordinate = P.coordinate)
    (hscalar : Q.scalar = P.scalar) (η₀ : ℝ) {ρ₀ : ℝ}
    (D : RationalDiskData ((R.restrictTo hsub hcoord hscalar).signedNear C.center η₀
      (stateSign_sign true)) ρ₀)
    (hN : ∀ x ∈ (signedNearCenterPiece Q C.center η₀ (stateSign_sign true)).region,
      ((R.restrictTo hsub hcoord hscalar).signedNear C.center η₀ (stateSign_sign true)).numerator
        (clockBasePoint (signedNearCenterPiece Q C.center η₀ (stateSign_sign true)) x) ≠ 0)

/-- A single pure-time contact slot, cut down to the far small-scale child,
is an annulus. The ratio constants belong to that slot's contact baseline.
Membership of the baseline in the target set stays a hypothesis.
Source: 09-subdivision.tex:433–477,540–571. -/
theorem precut_signed_kernel_annulus_on_pureTime_overlap_reg
    (cell : OpenClockCell F.partition)
    (E : RealComplexStrongUnits (F.prepared cell.val).unit)
    (r : Fin (max M q + 1)) (hr : r.val = n + 1)
    {η δ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hδ : 0 < δ) (hηδ : η ≤ δ)
    {ρ : ℝ} (D0 : RationalDiskData R ρ)
    (hN0 : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    (hroom : ∀ v ∈ C.center.base, |C.center.center v| < ρ)
    (hbase0 : C.center.base ⊆ D0.base)
    (hηρ : η₀ ≤ ρ / 4)
    (hN' : ∀ x ∈ (signedNearCenterPiece P C.center η₀ (stateSign_sign true)).region,
      (R.signedNear C.center η₀ (stateSign_sign true)).numerator
        (clockBasePoint (signedNearCenterPiece P C.center η₀ (stateSign_sign true)) x) ≠ 0) :
    let L := signedNearCenterPiece Q C.center η₀ (stateSign_sign true)
    let Rn := D.normalizedData hN
    let N := F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ true D hN cell.val
    let T := preparedClockPiece L (F.partition.definableCell cell.val) cell.property N
    ∀ (j : Fin N.argumentCount) (c : ℝ),
      let baseline := fun p : Space a =>
        c * contactScale (N.argumentCoefficient j p) (N.argumentExponent j : ℝ)
      ∃ K μ α δCut : ℝ, 1 ≤ K ∧ 0 < μ ∧ 0 < α ∧ α ≤ 1 ∧ 0 < δCut ∧
      δCut < min ρ B.radius / 4 ∧ δCut ≤ 1 ∧
      ∀ (H δScale ηSmall : ℝ), F.constant ≤ (α / 2) * H → ηSmall ≤ δCut →
        ∀ {S0 : Set (Space (F.prepared cell.val).argumentCount)} {ε : ℝ}
          (room : CoefficientKernelRoom
            (F.signedNormalizedProjection_units cell.val true E)
            (scaledCoefficientCorrectionData (max M q) q r)
            (preparedExponentClockPower (F.signedNormalizedProjection cell.val true) r : ℝ)
            (fun k => ((F.signedNormalizedProjection cell.val true).argumentExponent k : ℝ))
            (preparedMixedClockPower (F.signedNormalizedProjection cell.val true) r)
            (coefficientContactStateWeight (max M q) q r) S0 ε δ),
          let chart := intersectScalarPiece
            (pureTimeContactPiece T (N.argumentDefinable j) (N.argumentExponent j) c η)
            (smallScaleOuterPiece C.positiveCenterPiece
              (F.partition.definableCell cell.val) cell.property
              (F.prepared cell.val)
              (RegularCriticalBranch.radiusIndex n
                (signedNormalizationCount M q + (signedNormalizationCount M q + m)))
              (H := H) δScale ηSmall)
          (∀ x ∈ chart.region, preparedCoefficientContactBaseline Rn N baseline
            (fun i => x (Fin.castAdd 2 i)) ∈ S0) →
          ∃ G : ScalarPieceSubdivision chart, ∀ k, RegAnn (G.piece k) ε := by
  intro L Rn N T j c baseline
  have hbaseline : GloballySubanalyticOn (parameterBase (F.partition.cell cell.val)) baseline :=
    contactBaseline_definable (N.argumentDefinable j) (N.argumentExponent j) c
  have hann := precut_signed_kernel_annulus_on_small_scale_contact_reg F hsub hcoord hscalar η₀ D hN
    cell E r hr baseline hbaseline hη hη1 hδ hηδ D0 hN0 hroom hbase0 hηρ hN'
  dsimp only at hann
  obtain ⟨K, μ, α, δCut, hK, hμ, hα, hαone, hδCut, hδroom, hδone, huse⟩ := hann
  refine ⟨K, μ, α, δCut, hK, hμ, hα, hαone, hδCut, hδroom, hδone, ?_⟩
  intro H δScale ηSmall hconst hcut S0 ε room
  dsimp only
  intro hmem
  let O := smallScaleOuterPiece C.positiveCenterPiece
    (F.partition.definableCell cell.val) cell.property (F.prepared cell.val)
    (RegularCriticalBranch.radiusIndex n
      (signedNormalizationCount M q + (signedNormalizationCount M q + m)))
    (H := H) δScale ηSmall
  let chart := intersectScalarPiece
    (pureTimeContactPiece T (N.argumentDefinable j) (N.argumentExponent j) c η) O
  have hchart := smallScaleOuter_pureTime_contact_chart_reg T O N j c η chart rfl
  dsimp only at hchart
  have hstep := huse H δScale ηSmall hconst hcut room chart
  exact hstep hchart.1 hchart.2.1 hchart.2.2.1 hmem hchart.2.2.2

#print axioms precut_signed_kernel_annulus_on_pureTime_overlap_reg

end Hilbert16.ScalarSubdivision
