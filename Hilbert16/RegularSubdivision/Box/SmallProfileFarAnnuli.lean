import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.OuterCutoffRegions
import Hilbert16.RegularSubdivision.Box.PrecutOuterAnnuli
import Hilbert16.RegularSubdivision.Box.PrecutOuterGeometry
import Hilbert16.RegularSubdivision.Box.PrecutProfileSmallness
import Hilbert16.RegularSubdivision.Box.PreparedOuterCutoff
import Hilbert16.RegularSubdivision.Box.SmallScaleOuterCutoff
import Hilbert16.RegularSubdivision.BoxRegularity
import Hilbert16.ScalarSubdivision.ActualNormalizedCriticalPreparation
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoefficientMonomialIdentity
import Hilbert16.ScalarSubdivision.CoefficientProfileBounds
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchPhysicalField
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.FullCriticalPreparations
import Hilbert16.ScalarSubdivision.JointSignedCriticalPreparation
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.NormalizedSignedPreparationData
import Hilbert16.ScalarSubdivision.PrecutDenominatorBounds
import Hilbert16.ScalarSubdivision.PrecutOuterAnalyticChoices
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockSubdivision
import Hilbert16.ScalarSubdivision.PreparedCoefficientCorrectionProfiles
import Hilbert16.ScalarSubdivision.PureTimeSplit
import Hilbert16.ScalarSubdivision.RationalCoefficientNormalization
import Hilbert16.ScalarSubdivision.RationalDiskData
import Hilbert16.ScalarSubdivision.RationalRoomRestrictions
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.ScalarRestrictions
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
import Hilbert16.ScalarSubdivision.SignedNearCenterPieces
import Hilbert16.ScalarSubdivision.SignedNearRationalDisks
import Hilbert16.ScalarSubdivision.SmallScaleInnerOuter
import Hilbert16.ScalarSubdivision.SmallTimeArguments
/-! # Small pure-time profiles on the far child are annuli -/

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

/-- A far-child piece that keeps the prepared clock and has small pure-time
weights is an annulus. The scalar room fixes the weight tolerance. Outer
ratios at the resulting mixed-profile tolerance supply the leading
numerator coefficient, the denominator constant, and the mixed ratios.
Source: 09-subdivision.tex:115–146,540–571. -/
theorem far_child_small_profile_annulus_reg
    (cell : OpenClockCell F.partition)
    (E : RealComplexStrongUnits (F.prepared cell.val).unit)
    (r : Fin (max M q + 1)) (hr : r.val = n + 1) (hn : 0 < n)
    {ε δ : ℝ} (hδ : 0 < δ)
    (weights : Fin ((F.signedNormalizedProjection cell.val true).argumentCount +
      ((Finset.univ.erase r).card +
        (Finset.univ.erase (0 : Fin (q + 1))).card)) → ℝ)
    (room : CoefficientScalarRoom
      (F.signedNormalizedProjection_units cell.val true E)
      (scaledCoefficientCorrectionData (max M q) q r)
      (F.signedNormalizedProjection cell.val true).argumentExponent
      (ordinaryPureData (F.signedNormalizedProjection cell.val true).argumentCoefficient
        (F.signedNormalizedProjection cell.val true).argumentExponent)
      weights ε δ)
    (hweights : ∀ j, weights j =
      ((preparedCoefficientCorrectionProfiles (D.normalizedData hN)
        (F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ true D hN cell.val) r).statePower
        j : ℝ))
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
    ∃ α δCut : ℝ, 0 < α ∧ 0 < δCut ∧
      ∀ (H δScale ηSmall : ℝ), F.constant ≤ (α / 2) * H → ηSmall ≤ δCut →
        ∀ S : ScalarIdentityPiece A,
          S.region ⊆ T.region →
          S.coordinate = T.coordinate →
          S.scalar = T.scalar →
          S.region ⊆ (smallScaleOuterPiece C.positiveCenterPiece
            (F.partition.definableCell cell.val) cell.property
            (F.prepared cell.val)
            (RegularCriticalBranch.radiusIndex n
              (signedNormalizationCount M q + (signedNormalizationCount M q + m)))
            (H := H) δScale ηSmall).region →
          (∀ x ∈ S.region, ∀ k, N.argumentExponent k ≠ 0 →
            timeArgumentWeight T (N.argumentCoefficient k) (N.argumentExponent k) x < δ) →
          ∃ G : ScalarPieceSubdivision S, ∀ i, RegAnn (G.piece i) ε := by
  intro L N T
  let Rn := D.normalizedData hN
  have hlin : (r.val : ℤ) = 1 → preparedCoefficientClockPower (D.normalizedData hN)
      (F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ true D hN cell.val) r ≠ 0 := by
    intro h
    exfalso
    have h' : r.val = 1 := by exact_mod_cast h
    omega
  have htw := precut_room_annulus_of_time_weights_reg F hsub hcoord hscalar η₀ true D hN
    cell E r hlin hδ weights room hweights
  dsimp only at htw
  obtain ⟨μ, hμ, hrest⟩ := htw
  obtain ⟨_K, α, δCut, -, hα, -, hδCut, -, -, hdenK, hratios⟩ :=
    exists_precut_signed_outer_ratios C D0 hN0 hroom hμ
  refine ⟨α, δCut, hα, hδCut, ?_⟩
  intro H δScale ηSmall hfac hcut S hreg hpiece hscale hsubS htime
  let Dnear := D0.signedNear C.center η₀ (stateSign_sign true) hbase0 hroom hηρ
  let LP := signedNearCenterPiece P C.center η₀ (stateSign_sign true)
  have hregion : ∀ x ∈ S.region, x ∈ L.region := by
    intro x hx
    have hT : T.region = preparedClockRegion L (F.partition.cell cell.val) := rfl
    exact (hT ▸ hreg hx).1
  have hprep : ∀ x ∈ S.region,
      0 < (LP.coordinate x).2 ∧
      (LP.coordinate x).2 < δCut ∧
      (LP.coordinate x).2 < 2 * (ρ / 4) ∧
      clockBasePoint LP x ∈ C.center.base ∧
      clockBasePoint LP x ∈ Dnear.base ∧
      C.radius (clockBasePoint LP x) ≤ α * (LP.coordinate x).2 / 2 := by
    intro x hx
    have hLQ := hregion x hx
    have hstQ := signedNearCenterPiece_canonical_state_bounds_reg Q C.center η₀
      (stateSign_sign true) hηρ D0.radius_positive hLQ
    have hu : ((signedNearCenterPiece Q C.center η₀ (stateSign_sign true)).coordinate x).2 =
        (LP.coordinate x).2 :=
      congrArg Prod.snd (signedNearCenterPiece_coordinate_of_coordinate_eq_reg hcoord
        C.center η₀ (stateSign_sign true) x)
    have hpos : 0 < (LP.coordinate x).2 := by
      rw [← hu]
      exact hstQ.1
    have htwo : (LP.coordinate x).2 < 2 * (ρ / 4) := by
      rw [← hu]
      exact hstQ.2
    have hbaseQ := signedNearCenterPiece_clockBase_mem_reg Q C.center η₀
      (stateSign_sign true) hLQ
    have hv : clockBasePoint (signedNearCenterPiece Q C.center η₀ (stateSign_sign true)) x =
        clockBasePoint LP x :=
      congrFun (signedNearCenterPiece_clockBasePoint_of_coordinate_eq_reg hcoord
        C.center η₀ (stateSign_sign true)) x
    have hbaseV : clockBasePoint LP x ∈ C.center.base := by
      rw [← hv]
      exact hbaseQ
    have hmemD : clockBasePoint LP x ∈ Dnear.base := by
      simpa only [Dnear, RationalDiskData.signedNear_base] using hbaseV
    have houter := smallScaleOuter_mem_positive_cutoff_reg C F cell hα hfac hcut (hsubS hx)
    have hstate : (C.positiveCenterPiece.coordinate x).2 < δCut := houter.2.1
    have hradlt : C.radius (clockBasePoint C.positiveCenterPiece x) <
        (α / 2) * (C.positiveCenterPiece.coordinate x).2 := houter.2.2
    have hradle : C.radius (clockBasePoint C.positiveCenterPiece x) ≤
        α * (C.positiveCenterPiece.coordinate x).2 / 2 :=
      (lt_of_lt_of_eq hradlt (by ring)).le
    have htrans := positive_signedNear_outer_bounds_reg C η₀ α δCut hstate hradle
    exact ⟨hpos, htrans.1, htwo, hbaseV, hmemD, htrans.2⟩
  have hden0 : ∀ x ∈ S.region, (Rn.denominator (clockBasePoint L x)).coeff 0 ≠ 0 := by
    intro x hx
    have hzero : (Rn.denominator (clockBasePoint L x)).coeff 0 = 1 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      exact normalizedRationalDenominator_center _
        (D.denominator_center_ne (D.base_actual x (hregion x hx)))
    exact ne_of_eq_of_ne hzero one_ne_zero
  have hlead : ∀ x ∈ S.region, (Rn.numerator (clockBasePoint L x)).coeff r.val ≠ 0 := by
    intro x hx
    obtain ⟨hpos, hlt, htwo, hbaseV, hmemD, hrad⟩ := hprep x hx
    have hcoeff := hdenK η₀ (stateSign_sign true) hbase0 hηρ hN'
      (clockBasePoint LP x) hmemD
    have hrat := hratios η₀ (stateSign true) (stateSign_sign true) (ρ / 4) Dnear hN'
      (clockBasePoint LP x) hbaseV hmemD hcoeff ((LP.coordinate x).2)
      hpos hlt htwo hrad
    have hnumEq : Rn.numerator (clockBasePoint L x) =
        (Dnear.normalizedData hN').numerator (clockBasePoint LP x) := by
      let vL := clockBasePoint L x
      have hv : vL = clockBasePoint LP x :=
        congrFun (signedNearCenterPiece_clockBasePoint_of_coordinate_eq_reg hcoord
          C.center η₀ (stateSign_sign true)) x
      have hraw := R.signedNear_restrictTo_normalizedNumerator_eq_reg hsub hcoord hscalar
        C.center η₀ (stateSign_sign true) vL
      have hshift :
          normalizedRationalNumerator (max M q)
            ((R.signedNear C.center η₀ (stateSign_sign true)).numerator vL)
            ((R.signedNear C.center η₀ (stateSign_sign true)).denominator vL) =
          normalizedRationalNumerator (max M q)
            ((R.signedNear C.center η₀ (stateSign_sign true)).numerator
              (clockBasePoint LP x))
            ((R.signedNear C.center η₀ (stateSign_sign true)).denominator
              (clockBasePoint LP x)) := by
        rw [hv]
      change normalizedRationalNumerator (max M q)
          (((R.restrictTo hsub hcoord hscalar).signedNear C.center η₀
            (stateSign_sign true)).numerator vL)
          (((R.restrictTo hsub hcoord hscalar).signedNear C.center η₀
            (stateSign_sign true)).denominator vL) =
        normalizedRationalNumerator (max M q)
          ((R.signedNear C.center η₀ (stateSign_sign true)).numerator
            (clockBasePoint LP x))
          ((R.signedNear C.center η₀ (stateSign_sign true)).denominator
            (clockBasePoint LP x))
      exact hraw.trans hshift
    rw [hr, hnumEq]
    exact hrat.1
  have htimeS : ∀ x ∈ S.region, ∀ k, N.argumentExponent k ≠ 0 →
      timeArgumentWeight S (N.argumentCoefficient k) (N.argumentExponent k) x < δ := by
    intro x hx k hk
    have hwt := htime x hx k hk
    unfold timeArgumentWeight at hwt ⊢
    rw [hpiece]
    exact hwt
  apply hrest S hreg hpiece hscale hlead hden0 htimeS
  intro x hx
  obtain ⟨hpos, hlt, htwo, hbaseV, hmemD, hrad⟩ := hprep x hx
  have hcoeff := hdenK η₀ (stateSign_sign true) hbase0 hηρ hN'
    (clockBasePoint LP x) hmemD
  have hrat := hratios η₀ (stateSign true) (stateSign_sign true) (ρ / 4) Dnear hN'
    (clockBasePoint LP x) hbaseV hmemD hcoeff ((LP.coordinate x).2)
    hpos hlt htwo hrad
  exact actualCoefficientMixedRatios_of_signedNear_disk_reg R hsub hcoord hscalar C.center η₀
    (stateSign_sign true) Dnear hN' D hN r hr (hregion x hx) hrat.2.1 hrat.2.2

#print axioms far_child_small_profile_annulus_reg

end Hilbert16.ScalarSubdivision
