import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.ContactFamilyCutoffs
import Hilbert16.RegularSubdivision.Box.SmallProfileFarAnnuli
import Hilbert16.RegularSubdivision.Box.SmallScaleSignedNear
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
import Hilbert16.ScalarSubdivision.PrecutOuterAnalyticChoices
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockSubdivision
import Hilbert16.ScalarSubdivision.PreparedCoefficientContactInput
import Hilbert16.ScalarSubdivision.PreparedCoefficientCorrectionProfiles
import Hilbert16.ScalarSubdivision.PureTimeContact
import Hilbert16.ScalarSubdivision.PureTimeContactCharts
import Hilbert16.ScalarSubdivision.PureTimeSplit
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
/-! # Annuli on every child of the far-child contact family -/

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

/-- Every child of one far-child contact subdivision is an annulus. The
small-profile child uses the scalar room once its weight threshold is at
most that room's tolerance. Each pure-time overlap uses the kernel room
once its contact-scale baseline lies in the target set. The two outer
factors stay separate. Source: 09-subdivision.tex:115–146,540–571. -/
theorem far_child_contact_family_annuli_reg
    (cell : OpenClockCell F.partition)
    (E : RealComplexStrongUnits (F.prepared cell.val).unit)
    (r : Fin (max M q + 1)) (hr : r.val = n + 1) (hn : 0 < n)
    {η δKernel δTime δProfile : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hδKernel : 0 < δKernel) (hηδ : η ≤ δKernel)
    (hδTime : 0 < δTime) (hδProfile : 0 < δProfile)
    (hδTime_le : δTime ≤ δProfile) (hQP : Q = P)
    {ε : ℝ}
    (weights : Fin ((F.signedNormalizedProjection cell.val true).argumentCount +
      ((Finset.univ.erase r).card +
        (Finset.univ.erase (0 : Fin (q + 1))).card)) → ℝ)
    (roomS : CoefficientScalarRoom
      (F.signedNormalizedProjection_units cell.val true E)
      (scaledCoefficientCorrectionData (max M q) q r)
      (F.signedNormalizedProjection cell.val true).argumentExponent
      (ordinaryPureData (F.signedNormalizedProjection cell.val true).argumentCoefficient
        (F.signedNormalizedProjection cell.val true).argumentExponent)
      weights ε δProfile)
    (hweights : ∀ j, weights j =
      ((preparedCoefficientCorrectionProfiles (D.normalizedData hN)
        (F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ true D hN cell.val) r).statePower
        j : ℝ))
    {S0 : Set (Space (F.prepared cell.val).argumentCount)}
    (roomK : CoefficientKernelRoom
      (F.signedNormalizedProjection_units cell.val true E)
      (scaledCoefficientCorrectionData (max M q) q r)
      (preparedExponentClockPower (F.signedNormalizedProjection cell.val true) r : ℝ)
      (fun i => ((F.signedNormalizedProjection cell.val true).argumentExponent i : ℝ))
      (preparedMixedClockPower (F.signedNormalizedProjection cell.val true) r)
      (coefficientContactStateWeight (max M q) q r) S0 ε δKernel)
    {ρ : ℝ} (D0 : RationalDiskData R ρ)
    (hN0 : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    (hroom : ∀ v ∈ C.center.base, |C.center.center v| < ρ)
    (hbase0 : C.center.base ⊆ D0.base)
    (hηρ : η₀ ≤ ρ / 4)
    (hN' : ∀ x ∈ (signedNearCenterPiece P C.center η₀ (stateSign_sign true)).region,
      (R.signedNear C.center η₀ (stateSign_sign true)).numerator
        (clockBasePoint (signedNearCenterPiece P C.center η₀ (stateSign_sign true)) x) ≠ 0) :
    let L := signedNearCenterPiece Q C.center η₀ (stateSign_sign true)
    let N := F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ true D hN cell.val
    let T := preparedClockPiece L (F.partition.definableCell cell.val) cell.property N
    ∃ α δCut α₀ δ₀ : ℝ, 0 < α ∧ 0 < δCut ∧ 0 < α₀ ∧ 0 < δ₀ ∧
      ∀ (H δScale ηSmall : ℝ), F.constant ≤ (α / 2) * H →
        F.constant ≤ (α₀ / 2) * H → ηSmall ≤ δCut → ηSmall ≤ δ₀ → ηSmall ≤ η₀ →
        let O := smallScaleOuterPiece C.positiveCenterPiece
          (F.partition.definableCell cell.val) cell.property (F.prepared cell.val)
          (RegularCriticalBranch.radiusIndex n
            (signedNormalizationCount M q + (signedNormalizationCount M q + m)))
          (H := H) δScale ηSmall
        (∀ (j : Fin N.argumentCount) (c : ℝ),
          let baseline := fun p : Space a =>
            c * contactScale (N.argumentCoefficient j p) (N.argumentExponent j : ℝ)
          ∀ x ∈ (intersectScalarPiece
            (pureTimeContactPiece T (N.argumentDefinable j) (N.argumentExponent j) c η) O).region,
            preparedCoefficientContactBaseline (D.normalizedData hN) N baseline
              (fun i => x (Fin.castAdd 2 i)) ∈ S0) →
        ∃ Esub : ScalarPieceSubdivision O, ∀ k,
          ∃ G : ScalarPieceSubdivision (Esub.piece k),
            ∀ i, RegAnn (G.piece i) ε := by
  intro L N T
  have hprof := far_child_small_profile_annulus_reg F hsub hcoord hscalar η₀ D hN
    cell E r hr hn hδProfile weights roomS hweights D0 hN0 hroom hbase0 hηρ hN'
  dsimp only at hprof
  obtain ⟨α, δCut, hα, hδCut, hprofUse⟩ := hprof
  have hfam := exists_far_child_contact_family_cutoff_reg F hsub hcoord hscalar η₀ D hN
    cell E r hr hη hη1 hδKernel hηδ hδTime hQP D0 hN0 hroom hbase0 hηρ hN'
  dsimp only at hfam
  obtain ⟨_t, slot, height, α₀, δ₀, -, hα₀, hδ₀, huse⟩ := hfam
  refine ⟨α, δCut, α₀, δ₀, hα, hδCut, hα₀, hδ₀, ?_⟩
  intro H δScale ηSmall hfacP hfac0 hcutP hcut0 hη0 O hmem
  have hdiv := huse H δScale ηSmall hfac0 hcut0 hη0
  obtain ⟨Esub, hE⟩ := hdiv
  have hL : L = signedNearCenterPiece P C.center η₀ (stateSign_sign true) := by
    change signedNearCenterPiece Q C.center η₀ (stateSign_sign true) =
      signedNearCenterPiece P C.center η₀ (stateSign_sign true)
    rw [hQP]
  have hOT : O.region ⊆ T.region := by
    intro x hx
    have hreg : T.region = preparedClockRegion L (F.partition.cell cell.val) := rfl
    have hxP := smallScaleOuter_mem_signedNear_clock_reg C η₀
      (F.partition.definableCell cell.val) cell.property (F.prepared cell.val)
      (RegularCriticalBranch.radiusIndex n
        (signedNormalizationCount M q + (signedNormalizationCount M q + m))) hη0 hx
    rw [← hL] at hxP
    exact hreg.symm ▸ hxP
  refine ⟨Esub, fun k => ?_⟩
  rcases hE k with hsmall | ⟨s, heq, htail⟩
  · exact hprofUse H δScale ηSmall hfacP hcutP (Esub.piece k)
      (fun x hx => hOT (Esub.subset k hx)) hsmall.1 hsmall.2.1 (Esub.subset k)
      (fun x hx l hl => lt_of_lt_of_le (hsmall.2.2 x hx l hl) hδTime_le)
  · have hbase := hmem (slot s) (height s)
    have hG := htail roomK hbase
    rw [heq]
    exact hG

#print axioms far_child_contact_family_annuli_reg

end Hilbert16.ScalarSubdivision
