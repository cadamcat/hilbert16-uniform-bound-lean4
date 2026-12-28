import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.SmallScalePureTimeAnnuli
import Hilbert16.RegularSubdivision.BoxRegularity
import Hilbert16.ScalarSubdivision.ActualNormalizedCriticalPreparation
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoefficientIndexWeights
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchPhysicalField
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.FullCriticalPreparations
import Hilbert16.ScalarSubdivision.JointSignedCriticalPreparation
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.NormalizedSignedPreparationData
import Hilbert16.ScalarSubdivision.Pending.PositiveLowerBound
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
/-! # One outer cutoff for finitely many pure-time slots -/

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

/-- Finitely many pure-time slots share one outer factor and one state cutoff.
Each slot keeps its own ratio pair. The common factor is at most every slot
factor, and the common cutoff is at most every slot cutoff, so one far
threshold and one state bound serve every overlap. Baseline membership stays
a hypothesis. Source: 09-subdivision.tex:540–571. -/
theorem exists_uniform_pureTime_outer_cutoff_reg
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
    ∀ {t : ℕ} (j : Fin t → Fin N.argumentCount) (c : Fin t → ℝ),
      ∃ α₀ δ₀ : ℝ, 0 < α₀ ∧ 0 < δ₀ ∧
        ∀ (H δScale ηSmall : ℝ), F.constant ≤ (α₀ / 2) * H → ηSmall ≤ δ₀ →
          ∀ k,
            let baseline := fun p : Space a =>
              c k * contactScale (N.argumentCoefficient (j k) p)
                (N.argumentExponent (j k) : ℝ)
            ∀ {S0 : Set (Space (F.prepared cell.val).argumentCount)} {ε : ℝ}
              (room : CoefficientKernelRoom
                (F.signedNormalizedProjection_units cell.val true E)
                (scaledCoefficientCorrectionData (max M q) q r)
                (preparedExponentClockPower (F.signedNormalizedProjection cell.val true) r : ℝ)
                (fun i => ((F.signedNormalizedProjection cell.val true).argumentExponent i : ℝ))
                (preparedMixedClockPower (F.signedNormalizedProjection cell.val true) r)
                (coefficientContactStateWeight (max M q) q r) S0 ε δ),
              let chart := intersectScalarPiece
                (pureTimeContactPiece T (N.argumentDefinable (j k))
                  (N.argumentExponent (j k)) (c k) η)
                (smallScaleOuterPiece C.positiveCenterPiece
                  (F.partition.definableCell cell.val) cell.property
                  (F.prepared cell.val)
                  (RegularCriticalBranch.radiusIndex n
                    (signedNormalizationCount M q + (signedNormalizationCount M q + m)))
                  (H := H) δScale ηSmall)
              (∀ x ∈ chart.region, preparedCoefficientContactBaseline Rn N baseline
                (fun i => x (Fin.castAdd 2 i)) ∈ S0) →
              ∃ G : ScalarPieceSubdivision chart, ∀ i, RegAnn (G.piece i) ε := by
  intro L Rn N T t j c
  have hslot := precut_signed_kernel_annulus_on_pureTime_overlap_reg F hsub hcoord hscalar η₀ D hN
    cell E r hr hη hη1 hδ hηδ D0 hN0 hroom hbase0 hηρ hN'
  dsimp only at hslot
  choose K μ α δCut hpack using fun k => hslot (j k) (c k)
  have hαpos : ∀ k, 0 < α k := fun k => (hpack k).2.2.1
  have hδpos : ∀ k, 0 < δCut k := fun k => (hpack k).2.2.2.2.1
  obtain ⟨α₀, hα₀, hαle⟩ := exists_le_all_positive α hαpos
  obtain ⟨δ₀, hδ₀, hδle⟩ := exists_le_all_positive δCut hδpos
  refine ⟨α₀, δ₀, hα₀, hδ₀, ?_⟩
  intro H δScale ηSmall hconst hcut k baseline S0 ε room chart hmem
  rcases hpack k with ⟨-, -, -, -, -, -, -, huse⟩
  have hhalf : 0 < α₀ / 2 := div_pos hα₀ two_pos
  have hF : 0 < F.constant := lt_of_lt_of_le one_pos F.constant_ge_one
  have hprod : 0 < (α₀ / 2) * H := lt_of_lt_of_le hF hconst
  have hHpos : 0 < H := (mul_pos_iff_of_pos_left hhalf).mp hprod
  have hconstk : F.constant ≤ (α k / 2) * H := by
    refine le_trans hconst ?_
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (hαle k) (le_of_lt two_pos)) (le_of_lt hHpos)
  have hcutk : ηSmall ≤ δCut k := le_trans hcut (hδle k)
  exact huse H δScale ηSmall hconstk hcutk room hmem

#print axioms exists_uniform_pureTime_outer_cutoff_reg

end Hilbert16.ScalarSubdivision
