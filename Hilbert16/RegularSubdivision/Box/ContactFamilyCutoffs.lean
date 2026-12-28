import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.SmallScaleSignedNear
import Hilbert16.RegularSubdivision.Box.UniformPureTimeCutoffs
import Hilbert16.RegularSubdivision.BoxRegularity
import Hilbert16.ScalarSubdivision.ActualNormalizedCriticalPreparation
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoefficientIndexWeights
import Hilbert16.ScalarSubdivision.ContactSlotFamilies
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
import Hilbert16.ScalarSubdivision.PreparedContactSubdivision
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
import Hilbert16.ScalarSubdivision.SmallTimeArguments
/-! # One cutoff for the contact family of the far child -/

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

/-- The contact children of the signed-near clock, restricted to the far
child, share one outer factor and one state cutoff. The subchart is the
original piece, so the far child lies in that signed-near clock. Each
contact overlap is an annulus once its contact-scale baseline lies in the
target set. The small-profile child keeps the clock coordinate.
Source: 09-subdivision.tex:115–146,540–571. -/
theorem exists_far_child_contact_family_cutoff_reg
    (cell : OpenClockCell F.partition)
    (E : RealComplexStrongUnits (F.prepared cell.val).unit)
    (r : Fin (max M q + 1)) (hr : r.val = n + 1)
    {η δ δTime : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hδ : 0 < δ) (hηδ : η ≤ δ)
    (hδTime : 0 < δTime) (hQP : Q = P)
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
    ∃ (t : ℕ) (slot : Fin t → Fin N.argumentCount) (height : Fin t → ℝ) (α₀ δ₀ : ℝ),
      (∀ s, N.argumentExponent (slot s) ≠ 0 ∧ 0 < height s) ∧ 0 < α₀ ∧ 0 < δ₀ ∧
        ∀ (H δScale ηSmall : ℝ), F.constant ≤ (α₀ / 2) * H → ηSmall ≤ δ₀ →
          ηSmall ≤ η₀ →
          let O := smallScaleOuterPiece C.positiveCenterPiece
            (F.partition.definableCell cell.val) cell.property (F.prepared cell.val)
            (RegularCriticalBranch.radiusIndex n
              (signedNormalizationCount M q + (signedNormalizationCount M q + m)))
            (H := H) δScale ηSmall
          ∃ Esub : ScalarPieceSubdivision O, ∀ k,
            ((Esub.piece k).coordinate = T.coordinate ∧ (Esub.piece k).scalar = T.scalar ∧
              ∀ x ∈ (Esub.piece k).region, ∀ l, N.argumentExponent l ≠ 0 →
                timeArgumentWeight T (N.argumentCoefficient l) (N.argumentExponent l) x <
                  δTime) ∨
            ∃ s, Esub.piece k = intersectScalarPiece
                (pureTimeContactPiece T (N.argumentDefinable (slot s))
                  (N.argumentExponent (slot s)) (height s) η) O ∧
              let baseline := fun p : Space a =>
                height s * contactScale (N.argumentCoefficient (slot s) p)
                  (N.argumentExponent (slot s) : ℝ)
              ∀ {S0 : Set (Space (F.prepared cell.val).argumentCount)} {ε : ℝ}
                (room : CoefficientKernelRoom
                  (F.signedNormalizedProjection_units cell.val true E)
                  (scaledCoefficientCorrectionData (max M q) q r)
                  (preparedExponentClockPower (F.signedNormalizedProjection cell.val true) r : ℝ)
                  (fun i =>
                    ((F.signedNormalizedProjection cell.val true).argumentExponent i : ℝ))
                  (preparedMixedClockPower (F.signedNormalizedProjection cell.val true) r)
                  (coefficientContactStateWeight (max M q) q r) S0 ε δ),
                let chart := intersectScalarPiece
                  (pureTimeContactPiece T (N.argumentDefinable (slot s))
                    (N.argumentExponent (slot s)) (height s) η) O
                (∀ x ∈ chart.region, preparedCoefficientContactBaseline Rn N baseline
                  (fun i => x (Fin.castAdd 2 i)) ∈ S0) →
                ∃ G : ScalarPieceSubdivision chart,
                  ∀ i, RegAnn (G.piece i) ε := by
  intro L Rn N T
  have hfam := exists_preparedContact_slot_family L (F.partition.definableCell cell.val)
    cell.property N hδTime hη
  dsimp only at hfam
  obtain ⟨Dsub, t, slot, height, hpos, hcover, -⟩ := hfam
  obtain ⟨α₀, δ₀, hα₀, hδ₀, huse⟩ :=
    exists_uniform_pureTime_outer_cutoff_reg F hsub hcoord hscalar η₀ D hN cell E r hr
      hη hη1 hδ hηδ D0 hN0 hroom hbase0 hηρ hN' (t := t) slot height
  refine ⟨t, slot, height, α₀, δ₀, hpos, hα₀, hδ₀, ?_⟩
  intro H δScale ηSmall hconst hδle hη0 O
  have hL : L = signedNearCenterPiece P C.center η₀ (stateSign_sign true) := by
    change signedNearCenterPiece Q C.center η₀ (stateSign_sign true) =
      signedNearCenterPiece P C.center η₀ (stateSign_sign true)
    rw [hQP]
  have hsubO : O.region ⊆ T.region := by
    intro x hx
    have hreg : T.region = preparedClockRegion L (F.partition.cell cell.val) := rfl
    have hxP := smallScaleOuter_mem_signedNear_clock_reg C η₀
      (F.partition.definableCell cell.val) cell.property (F.prepared cell.val)
      (RegularCriticalBranch.radiusIndex n
        (signedNormalizationCount M q + (signedNormalizationCount M q + m))) hη0 hx
    rw [← hL] at hxP
    exact hreg.symm ▸ hxP
  obtain ⟨Esub, hE⟩ := Dsub.exists_restrict O hsubO
  refine ⟨Esub, fun k => ?_⟩
  obtain ⟨index, hl⟩ := hE k
  rcases hcover index with hsmall | ⟨s, heq⟩
  · left
    rw [hl]
    dsimp only [intersectScalarPiece, restrictScalarPiece]
    exact ⟨hsmall.1, hsmall.2.1, fun x hx l hlex => hsmall.2.2 x hx.2 l hlex⟩
  · right
    refine ⟨s, ?_, ?_⟩
    · rw [hl, heq]
    · exact huse H δScale ηSmall hconst hδle s

#print axioms exists_far_child_contact_family_cutoff_reg

end Hilbert16.ScalarSubdivision
