import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Atlas.Box.CriticalCells
import Hilbert16.RegularSubdivision.Box.AnnulusRoomSubdivision
import Hilbert16.RegularSubdivision.Box.CoefficientAnnulusCoverage
import Hilbert16.RegularSubdivision.Box.FarChildFamilyAnnuli
import Hilbert16.RegularSubdivision.Box.OuterCutoffRegions
import Hilbert16.RegularSubdivision.Box.PrecutCoefficientAnnuli
import Hilbert16.RegularSubdivision.Box.PrecutKernelAnnuli
import Hilbert16.RegularSubdivision.Box.PrecutOuterGeometry
import Hilbert16.RegularSubdivision.Box.PreparedOuterCutoff
import Hilbert16.RegularSubdivision.Box.SmallScaleContactCharts
import Hilbert16.RegularSubdivision.Box.SmallScaleOuterCutoff
import Hilbert16.RegularSubdivision.Box.SmallScaleSignedNear
import Hilbert16.RegularSubdivision.BoxRegularity
import Hilbert16.ScalarSubdivision.ActualNormalizedCriticalPreparation
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoefficientAmplitude
import Hilbert16.ScalarSubdivision.CoefficientIndexWeights
import Hilbert16.ScalarSubdivision.CoefficientMonomialIdentity
import Hilbert16.ScalarSubdivision.CoefficientProfileBounds
import Hilbert16.ScalarSubdivision.CoefficientProfileRegularity
import Hilbert16.ScalarSubdivision.ContactCharts
import Hilbert16.ScalarSubdivision.ContactProfileRegularity
import Hilbert16.ScalarSubdivision.ContactProfileSmallness
import Hilbert16.ScalarSubdivision.ContactProfiles
import Hilbert16.ScalarSubdivision.ContactSlotFamilies
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchPhysicalField
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.DefinableRationalPowers
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.FullCriticalPreparations
import Hilbert16.ScalarSubdivision.JointSignedCriticalPreparation
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.NormalizedSignedPreparationData
import Hilbert16.ScalarSubdivision.Pending.PositiveLowerBound
import Hilbert16.ScalarSubdivision.PositiveCenterCellSplit
import Hilbert16.ScalarSubdivision.PrecutDenominatorBounds
import Hilbert16.ScalarSubdivision.PrecutOuterAnalyticChoices
import Hilbert16.ScalarSubdivision.PrecutProfileComparison
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockData
import Hilbert16.ScalarSubdivision.PreparedClockSubdivision
import Hilbert16.ScalarSubdivision.PreparedCoefficientContactInput
import Hilbert16.ScalarSubdivision.PreparedCoefficientCorrectionProfiles
import Hilbert16.ScalarSubdivision.PreparedOuterDomains
import Hilbert16.ScalarSubdivision.PreparedRationalProfileData
import Hilbert16.ScalarSubdivision.PreparedSlopeData
import Hilbert16.ScalarSubdivision.ProfileRegularity
import Hilbert16.ScalarSubdivision.PureTimeContact
import Hilbert16.ScalarSubdivision.PureTimeContactCharts
import Hilbert16.ScalarSubdivision.PureTimeSplit
import Hilbert16.ScalarSubdivision.RationalCoefficientNormalization
import Hilbert16.ScalarSubdivision.RationalDiskData
import Hilbert16.ScalarSubdivision.RationalProfiles
import Hilbert16.ScalarSubdivision.RationalRoomRestrictions
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.RestrictedSubdivision
import Hilbert16.ScalarSubdivision.ScalarFactorPullback
import Hilbert16.ScalarSubdivision.ScalarRestrictions
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
import Hilbert16.ScalarSubdivision.SignedNearCenterPieces
import Hilbert16.ScalarSubdivision.SignedNearRationalDisks
import Hilbert16.ScalarSubdivision.SmallScaleInnerOuter
import Hilbert16.ScalarSubdivision.SmallTimeArguments
import Hilbert16.ScalarSubdivision.StateIndependentFactor
/-! # Literal chart atlases on the far-child annuli of a small positive chart

The annulus subdivisions keep the chart they subdivide. The far child of a
small positive chart is covered by the prepared clock chart of the signed-near
chart and by its pure-time contact charts, all parameter-only clock changes of
the positive-center chart on one prepared cell.
Source: 09-subdivision.tex:115–146,233–269,540–571,746–764.
-/

noncomputable section

namespace Hilbert16.ScalarSubdivision

section S0

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalyticOn)
open Hilbert16.RegularSubdivision (RegAnn)

variable {d a n q : ℕ} {A : PolynomialFieldFamily d a}

/-- A finite family of normalized factors covering the actual argument
tuple produces a finite physical annulus subdivision. All chart identities
and actual frontiers are retained. Source: 09-subdivision.tex:233–269. -/
theorem exists_annulusRoom_subdivision_reg_chart (P : ScalarIdentityPiece A) (ε : ℝ)
    (ordinary : Space a → Space n) (X : ScalarProfiles a)
    (hstate : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (hordinary : ∀ k, GloballySubanalyticOn P.region
      (fun x => ordinary (fun i => x (Fin.castAdd 2 i)) k))
    (hcoeff : ∀ k, GloballySubanalyticOn P.region
      (fun x => X.coefficient k (fun i => x (Fin.castAdd 2 i))))
    (factors : Fin q → ScalarFactor a X.count)
    (hfactor : ∀ k, ∃ B : BoundedAnalyticField (n + X.count), ∃ center, ∃ radius : ℝ,
      ∃ hradius : 0 < radius, ∃ hroom : Metric.ball center (2 * radius) ⊆ B.domain,
        factors k = stateIndependentFactor B ordinary center radius hradius hroom)
    (amplitude : Space a → ℝ) (clockPower : ℚ) (statePower : ℤ)
    (hlin : statePower = 1 → clockPower ≠ 0)
    (hamplitude : ∀ x ∈ P.region, amplitude (fun i => x (Fin.castAdd 2 i)) ≠ 0)
    (hnormalized : ∀ k p, (factors k).value p 0 0 = 1)
    (hprofile : ∀ k p Y z, (factors k).value p Y z = (factors k).value p Y 0)
    (hidentity : ∀ k x, x ∈ P.region →
      let p := fun i => x (Fin.castAdd 2 i)
      let τ := (P.coordinate x).1
      let z := (P.coordinate x).2
      P.scalar p (τ, z) = amplitude p * Real.rpow τ (clockPower : ℝ) *
        z ^ statePower * (factors k).value p (X.value p τ z) 0)
    (hsmall : ∀ x ∈ P.region,
      let p := fun i => x (Fin.castAdd 2 i)
      let Y := X.value p (P.coordinate x).1 (P.coordinate x).2
      (∀ j, |Y j| < ε) ∧
        (∃ k, complexify ((factors k).arguments p Y 0) ∈
          Metric.ball (factors k).center (factors k).radius) ∧
        ∀ k, |(factors k).value p Y 0 - 1| +
          |∑ j, (X.statePower j : ℝ) * Y j *
            fderiv ℝ (fun Z => (factors k).value p Z 0) Y (Pi.single j 1)| < ε) :
    ∃ D : ScalarPieceSubdivision P, ∀ k, (D.piece k).coordinate = P.coordinate ∧
      RegAnn (D.piece k) ε := by
  obtain ⟨D, hD⟩ := finite_factorRoom_subdivision_reg P ordinary X hstate hordinary hcoeff factors
    hfactor (fun x hx => (hsmall x hx).2.1)
  refine ⟨D, fun k => ?_⟩
  obtain ⟨l, hc, hs, hr⟩ := hD k
  refine ⟨hc, ⟨{
    profiles := X
    factor := factors l
    amplitude := amplitude
    clockPower := clockPower
    statePower := statePower
    amplitude_nonzero := fun x hx => hamplitude x (D.subset k hx)
    positive_state := ?_
    normalized := hnormalized l
    profile_only := hprofile l
    bounds := ?_
    identity := ?_ }, ?_, fun j => ?_, hlin⟩⟩
  · intro x hx
    simpa only [hc] using hstate x (D.subset k hx)
  · intro x hx
    simpa only [hc] using
      And.intro (hsmall x (D.subset k hx)).1 (And.intro (hr x hx) ((hsmall x (D.subset k hx)).2.2 l))
  · intro x hx
    simpa only [hc, hs] using hidentity l x (D.subset k hx)
  · obtain ⟨B, center, radius, hradius, hroom, hl⟩ := hfactor l
    show ∀ j : Fin (factors l).ordinaryCount, GloballySubanalyticOn (D.piece k).region
      (fun x => (factors l).ordinary (fun i => x (Fin.castAdd 2 i)) j)
    rw [hl]
    intro j
    exact globallySubanalyticOn_mono (hordinary j) (D.piece k).region_definable (D.subset k)
  · exact globallySubanalyticOn_mono (hcoeff j) (D.piece k).region_definable (D.subset k)



end S0

section S1

open Hilbert16.RegularSubdivision (RegBox regBox_of_nozero BoxStateRegular RegAnn)
open Set Hilbert16.Blueprint
open Hilbert16.Preparation (argumentCube GloballySubanalytic GloballySubanalyticOn PreparedFamily
  parameterBase)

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

/-- A pre-cut scalar room produces annulus pieces on every later small-profile
subpiece of the actual clock chart. Source: 09-subdivision.tex:384–401,467–477,563–571. -/
theorem precut_room_annulus_subdivision_reg_chart
    (cell : OpenClockCell F.partition)
    (E : RealComplexStrongUnits (F.prepared cell.val).unit)
    (r : Fin (max M q + 1))
    (hlin : (r.val : ℤ) = 1 → preparedCoefficientClockPower (D.normalizedData hN)
      (F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN cell.val) r ≠ 0)
    {ε δ : ℝ}
    (weights : Fin ((F.signedNormalizedProjection cell.val b).argumentCount +
      ((Finset.univ.erase r).card + (Finset.univ.erase (0 : Fin (q + 1))).card)) → ℝ)
    (room : CoefficientScalarRoom
      (F.signedNormalizedProjection_units cell.val b E)
      (scaledCoefficientCorrectionData (max M q) q r)
      (F.signedNormalizedProjection cell.val b).argumentExponent
      (ordinaryPureData (F.signedNormalizedProjection cell.val b).argumentCoefficient
        (F.signedNormalizedProjection cell.val b).argumentExponent)
      weights ε δ)
    (hweights : ∀ j, weights j =
      ((preparedCoefficientCorrectionProfiles (D.normalizedData hN)
        (F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN cell.val) r).statePower
        j : ℝ)) :
    let L := signedNearCenterPiece Q C.center η₀ (stateSign_sign b)
    let Rn := D.normalizedData hN
    let N := F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN cell.val
    ∀ S : ScalarIdentityPiece A,
      S.region ⊆ (preparedClockPiece L (F.partition.definableCell cell.val) cell.property N).region →
      S.coordinate = (preparedClockPiece L (F.partition.definableCell cell.val) cell.property N).coordinate →
      S.scalar = (preparedClockPiece L (F.partition.definableCell cell.val) cell.property N).scalar →
      (∀ x ∈ S.region, (Rn.numerator (clockBasePoint L x)).coeff r.val ≠ 0) →
      (∀ x ∈ S.region, (Rn.denominator (clockBasePoint L x)).coeff 0 ≠ 0) →
      (∀ x ∈ S.region, ‖(preparedCoefficientCorrectionProfiles Rn N r).value
        (fun j => x (Fin.castAdd 2 j)) (S.coordinate x).1 (S.coordinate x).2‖ < δ) →
      ∃ G : ScalarPieceSubdivision S, ∀ k, (G.piece k).coordinate = S.coordinate ∧ RegAnn (G.piece k) ε := by
  intro L Rn N S hreg hpiece hscale hlead hden hX
  let ordinary := ordinaryPureData (F.signedNormalizedProjection cell.val b).argumentCoefficient
    (F.signedNormalizedProjection cell.val b).argumentExponent
  let X := preparedCoefficientCorrectionProfiles Rn N r
  have hcount :
      (F.signedNormalizedProjection cell.val b).argumentCount +
        ((Finset.univ.erase r).card + (Finset.univ.erase (0 : Fin (q + 1))).card) =
      X.count := rfl
  let factors : Fin room.count → ScalarFactor a X.count := fun k => hcount ▸ room.factors k
  have hordinary (k) : GloballySubanalyticOn S.region
      (fun x => ordinary (fun j => x (Fin.castAdd 2 j)) k) := by
    have hparam : GloballySubanalyticOn
        (parameterBase (F.partition.cell cell.val)) (fun p => ordinary p k) := by
      by_cases h0 : (F.signedNormalizedProjection cell.val b).argumentExponent k = 0
      · simpa only [ordinary, ordinaryPureData, h0, ↓reduceIte] using
          (F.signedNormalizedProjection cell.val b).argumentDefinable k
      · simpa only [ordinary, ordinaryPureData, h0, ↓reduceIte, MvPolynomial.eval_C] using
          globallySubanalytic_polynomialGraphOn
            (globallySubanalyticOn_domain
              ((F.signedNormalizedProjection cell.val b).argumentDefinable k))
            (MvPolynomial.C (0 : ℝ))
    exact globallySubanalyticOn_mono
      (preparedParameterDatum_definable L (F.partition.definableCell cell.val) hparam)
      S.region_definable hreg
  have hcoeff (k) : GloballySubanalyticOn S.region
      (fun x => X.coefficient k (fun j => x (Fin.castAdd 2 j))) :=
    globallySubanalyticOn_mono
      (preparedParameterDatum_definable L (F.partition.definableCell cell.val)
        (preparedCoefficientProfiles_definable Rn N r k))
      S.region_definable hreg
  have hcube (x : Space (a + 2)) (hx : x ∈ S.region) :
      ordinary (fun j => x (Fin.castAdd 2 j)) ∈
        argumentCube (F.signedNormalizedProjection cell.val b).argumentCount := by
    have hmem : x ∈ preparedClockRegion L (F.partition.cell cell.val) := by
      simpa only [preparedClockPiece_region_eq_reg] using hreg hx
    have hb := preparedClockPiece_bounded_arguments L
      (F.partition.definableCell cell.val) cell.property
      (F.signedNormalizedProjection cell.val b) x hmem
    intro j
    by_cases h0 : (F.signedNormalizedProjection cell.val b).argumentExponent j = 0
    · simpa only [ordinary, ordinaryPureData, h0, ↓reduceIte, Rat.cast_zero, Real.rpow_eq_pow,
        Real.rpow_zero, mul_one] using hb j
    · simp only [ordinary, ordinaryPureData, h0, ↓reduceIte, abs_zero, zero_le_one]
  apply exists_annulusRoom_subdivision_reg_chart S ε ordinary X
    (fun x hx => by
      rw [hpiece, preparedClockPiece_state_eq_reg L (F.partition.definableCell cell.val)
        cell.property N x]
      exact (signedNearCenterPiece_state_bounds Q C.center η₀ (stateSign_sign b)
        (hreg hx).1).1)
    hordinary hcoeff factors room.factor_form
    (fun p => preparedCoefficientAmplitude Rn N r p * room.baseline p)
    (preparedCoefficientClockPower Rn N r) r.val hlin
    (fun x hx => mul_ne_zero
      (preparedCoefficientAmplitude_nonzero Rn N r
        (by simpa only [preparedClockPiece_region_eq_reg] using hreg hx) (hlead x hx) (hden x hx))
      (room.baseline_ne _ (hcube x hx)))
    room.value_one room.value_state
  · intro k x hx
    have hmem : x ∈ preparedClockRegion L (F.partition.cell cell.val) := by
      simpa only [preparedClockPiece_region_eq_reg] using hreg hx
    have hsc := precut_room_clock_scalar_reg F hsub hcoord hscalar η₀ b D hN cell E r weights room k
      (x := x) hmem (hlead x hx) (hden x hx)
    let T := preparedClockPiece L (F.partition.definableCell cell.val) cell.property N
    let p : Space a := fun j => x (Fin.castAdd 2 j)
    let u := (L.coordinate x).2
    have hpow : u ^ r.val = u ^ (r.val : ℤ) := (zpow_natCast u r.val).symm
    dsimp only
    rw [hscale, hpiece]
    exact hsc.trans (congrArg (fun t => preparedCoefficientAmplitude Rn N r p * room.baseline p *
      Real.rpow (T.coordinate x).1 (preparedCoefficientClockPower Rn N r : ℝ) * t *
      (room.factors k).value p
        ((preparedCoefficientCorrectionProfiles Rn N r).value p (T.coordinate x).1 u) 0) hpow)
  · intro x hx
    let p := fun j => x (Fin.castAdd 2 j)
    let Y := X.value p (S.coordinate x).1 (S.coordinate x).2
    have hs := room.small p (hcube x hx) Y (hX x hx)
    refine And.intro hs.1 (And.intro hs.2.1 (fun k => ?_))
    have hk := hs.2.2 k
    have hsum : ∑ j, weights j * Y j *
          fderiv ℝ (fun Z => (room.factors k).value p Z 0) Y (Pi.single j 1) =
        ∑ j, (X.statePower j : ℝ) * Y j *
          fderiv ℝ (fun Z => (factors k).value p Z 0) Y (Pi.single j 1) :=
      Finset.sum_congr rfl fun j _ =>
        congrArg (fun w => w * Y j *
          fderiv ℝ (fun Z => (factors k).value p Z 0) Y (Pi.single j 1)) (hweights j)
    exact hsum ▸ hk


end S1

section S2

open Hilbert16.RegularSubdivision (RegBox regBox_of_nozero BoxStateRegular RegAnn)
open Hilbert16.Blueprint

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

/-- Nonzero pure-time monomials and mixed coefficient profiles below the
pre-cut tolerance make the correction profile small enough for one annulus
subdivision. Source: 09-subdivision.tex:115–146,384–401,467–477,563–571. -/
theorem precut_room_annulus_of_profile_bounds_reg_chart
    (cell : OpenClockCell F.partition)
    (E : RealComplexStrongUnits (F.prepared cell.val).unit)
    (r : Fin (max M q + 1))
    (hlin : (r.val : ℤ) = 1 → preparedCoefficientClockPower (D.normalizedData hN)
      (F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN cell.val) r ≠ 0)
    {ε δ : ℝ} (hδ : 0 < δ)
    (weights : Fin ((F.signedNormalizedProjection cell.val b).argumentCount +
      ((Finset.univ.erase r).card + (Finset.univ.erase (0 : Fin (q + 1))).card)) → ℝ)
    (room : CoefficientScalarRoom
      (F.signedNormalizedProjection_units cell.val b E)
      (scaledCoefficientCorrectionData (max M q) q r)
      (F.signedNormalizedProjection cell.val b).argumentExponent
      (ordinaryPureData (F.signedNormalizedProjection cell.val b).argumentCoefficient
        (F.signedNormalizedProjection cell.val b).argumentExponent)
      weights ε δ)
    (hweights : ∀ j, weights j =
      ((preparedCoefficientCorrectionProfiles (D.normalizedData hN)
        (F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN cell.val) r).statePower
        j : ℝ)) :
    let L := signedNearCenterPiece Q C.center η₀ (stateSign_sign b)
    let Rn := D.normalizedData hN
    let N := F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN cell.val
    ∀ S : ScalarIdentityPiece A,
      S.region ⊆ (preparedClockPiece L (F.partition.definableCell cell.val) cell.property N).region →
      S.coordinate = (preparedClockPiece L (F.partition.definableCell cell.val) cell.property N).coordinate →
      S.scalar = (preparedClockPiece L (F.partition.definableCell cell.val) cell.property N).scalar →
      (∀ x ∈ S.region, (Rn.numerator (clockBasePoint L x)).coeff r.val ≠ 0) →
      (∀ x ∈ S.region, (Rn.denominator (clockBasePoint L x)).coeff 0 ≠ 0) →
      (∀ x ∈ S.region, ∀ k, N.argumentExponent k ≠ 0 →
        |N.argumentCoefficient k (fun j => x (Fin.castAdd 2 j)) *
          Real.rpow (S.coordinate x).1 (N.argumentExponent k : ℝ)| < δ) →
      (∀ x ∈ S.region, ∀ k,
        |(preparedCoefficientMixedProfiles Rn N r).value
          (fun j => x (Fin.castAdd 2 j)) (S.coordinate x).1 (S.coordinate x).2 k| < δ) →
      ∃ G : ScalarPieceSubdivision S, ∀ k, (G.piece k).coordinate = S.coordinate ∧ RegAnn (G.piece k) ε := by
  intro L Rn N S hreg hpiece hscale hlead hden hpure hmixed
  exact precut_room_annulus_subdivision_reg_chart F hsub hcoord hscalar η₀ b D hN cell E r hlin weights room
    hweights S hreg hpiece hscale hlead hden fun x hx =>
      preparedCoefficientCorrectionProfiles_small_reg Rn N r (fun j => x (Fin.castAdd 2 j))
        (S.coordinate x).1 (S.coordinate x).2 hδ (fun k hk => hpure x hx k hk)
        (fun k => hmixed x hx k)


/-- A ratio tolerance fixed on the full cell makes later mixed profiles
small enough for the same annulus subdivision. The pure-time bound stays
on the subpiece. Source: 09-subdivision.tex:115–146,243–261,384–401,563–571. -/
theorem precut_room_annulus_of_ratio_bounds_reg_chart
    (cell : OpenClockCell F.partition)
    (E : RealComplexStrongUnits (F.prepared cell.val).unit)
    (r : Fin (max M q + 1))
    (hlin : (r.val : ℤ) = 1 → preparedCoefficientClockPower (D.normalizedData hN)
      (F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN cell.val) r ≠ 0)
    {ε δ : ℝ} (hδ : 0 < δ)
    (weights : Fin ((F.signedNormalizedProjection cell.val b).argumentCount +
      ((Finset.univ.erase r).card + (Finset.univ.erase (0 : Fin (q + 1))).card)) → ℝ)
    (room : CoefficientScalarRoom
      (F.signedNormalizedProjection_units cell.val b E)
      (scaledCoefficientCorrectionData (max M q) q r)
      (F.signedNormalizedProjection cell.val b).argumentExponent
      (ordinaryPureData (F.signedNormalizedProjection cell.val b).argumentCoefficient
        (F.signedNormalizedProjection cell.val b).argumentExponent)
      weights ε δ)
    (hweights : ∀ j, weights j =
      ((preparedCoefficientCorrectionProfiles (D.normalizedData hN)
        (F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN cell.val) r).statePower
        j : ℝ)) :
    ∃ μ : ℝ, 0 < μ ∧
      let L := signedNearCenterPiece Q C.center η₀ (stateSign_sign b)
      let Rn := D.normalizedData hN
      let N := F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN cell.val
      ∀ S : ScalarIdentityPiece A,
        S.region ⊆ (preparedClockPiece L (F.partition.definableCell cell.val) cell.property N).region →
        S.coordinate = (preparedClockPiece L (F.partition.definableCell cell.val) cell.property N).coordinate →
        S.scalar = (preparedClockPiece L (F.partition.definableCell cell.val) cell.property N).scalar →
        (∀ x ∈ S.region, (Rn.numerator (clockBasePoint L x)).coeff r.val ≠ 0) →
        (∀ x ∈ S.region, (Rn.denominator (clockBasePoint L x)).coeff 0 ≠ 0) →
        (∀ x ∈ S.region, ∀ k, N.argumentExponent k ≠ 0 →
          |N.argumentCoefficient k (fun j => x (Fin.castAdd 2 j)) *
            Real.rpow (S.coordinate x).1 (N.argumentExponent k : ℝ)| < δ) →
        (∀ x ∈ S.region, ∀ k, |actualCoefficientMixedRatios Rn r x k| < μ) →
        ∃ G : ScalarPieceSubdivision S, ∀ k, (G.piece k).coordinate = S.coordinate ∧ RegAnn (G.piece k) ε := by
  obtain ⟨μ, hμ, htol⟩ := F.exists_precut_mixed_profile_tolerance cell hδ
  refine ⟨μ, hμ, ?_⟩
  intro L Rn N S hreg hpiece hscale hlead hden hpure hratio
  apply precut_room_annulus_of_profile_bounds_reg_chart F hsub hcoord hscalar η₀ b D hN cell E r hlin hδ
    weights room hweights S hreg hpiece hscale hlead hden hpure
  intro x hx k
  have hmem : x ∈ preparedClockRegion L (F.partition.cell cell.val) := by
    simpa only [preparedClockPiece_region_eq_reg] using hreg hx
  have hprof := htol hsub hcoord hscalar η₀ b D hN r x hmem (fun j => hratio x hx j) k
  rw [hpiece]
  exact hprof


/-- Nonzero pure-time weights below the pre-cut tolerance are the product
bounds of the ratio annulus. Source: 09-subdivision.tex:115–146,563–571. -/
theorem precut_room_annulus_of_time_weights_reg_chart
    (cell : OpenClockCell F.partition)
    (E : RealComplexStrongUnits (F.prepared cell.val).unit)
    (r : Fin (max M q + 1))
    (hlin : (r.val : ℤ) = 1 → preparedCoefficientClockPower (D.normalizedData hN)
      (F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN cell.val) r ≠ 0)
    {ε δ : ℝ} (hδ : 0 < δ)
    (weights : Fin ((F.signedNormalizedProjection cell.val b).argumentCount +
      ((Finset.univ.erase r).card + (Finset.univ.erase (0 : Fin (q + 1))).card)) → ℝ)
    (room : CoefficientScalarRoom
      (F.signedNormalizedProjection_units cell.val b E)
      (scaledCoefficientCorrectionData (max M q) q r)
      (F.signedNormalizedProjection cell.val b).argumentExponent
      (ordinaryPureData (F.signedNormalizedProjection cell.val b).argumentCoefficient
        (F.signedNormalizedProjection cell.val b).argumentExponent)
      weights ε δ)
    (hweights : ∀ j, weights j =
      ((preparedCoefficientCorrectionProfiles (D.normalizedData hN)
        (F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN cell.val) r).statePower
        j : ℝ)) :
    ∃ μ : ℝ, 0 < μ ∧
      let L := signedNearCenterPiece Q C.center η₀ (stateSign_sign b)
      let Rn := D.normalizedData hN
      let N := F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN cell.val
      ∀ S : ScalarIdentityPiece A,
        S.region ⊆ (preparedClockPiece L (F.partition.definableCell cell.val) cell.property N).region →
        S.coordinate = (preparedClockPiece L (F.partition.definableCell cell.val) cell.property N).coordinate →
        S.scalar = (preparedClockPiece L (F.partition.definableCell cell.val) cell.property N).scalar →
        (∀ x ∈ S.region, (Rn.numerator (clockBasePoint L x)).coeff r.val ≠ 0) →
        (∀ x ∈ S.region, (Rn.denominator (clockBasePoint L x)).coeff 0 ≠ 0) →
        (∀ x ∈ S.region, ∀ k, N.argumentExponent k ≠ 0 →
          timeArgumentWeight S (N.argumentCoefficient k) (N.argumentExponent k) x < δ) →
        (∀ x ∈ S.region, ∀ k, |actualCoefficientMixedRatios Rn r x k| < μ) →
        ∃ G : ScalarPieceSubdivision S, ∀ k, (G.piece k).coordinate = S.coordinate ∧ RegAnn (G.piece k) ε := by
  obtain ⟨μ, hμ, hrest⟩ := precut_room_annulus_of_ratio_bounds_reg_chart F hsub hcoord hscalar η₀ b D hN
    cell E r hlin hδ weights room hweights
  refine ⟨μ, hμ, ?_⟩
  intro L Rn N S hreg hpiece hscale hlead hden htime hratio
  apply hrest S hreg hpiece hscale hlead hden
  · intro x hx k hk
    have hpos : 0 < Real.rpow (S.coordinate x).1 (N.argumentExponent k : ℝ) := by
      rw [Real.rpow_eq_pow]
      exact Real.rpow_pos_of_pos (S.positive_clock x hx) _
    rw [abs_mul, abs_of_pos hpos]
    simpa only [timeArgumentWeight] using htime x hx k hk
  · exact hratio


end S2

section S3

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
theorem far_child_small_profile_annulus_reg_chart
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
          ∃ G : ScalarPieceSubdivision S, ∀ i, (G.piece i).coordinate = S.coordinate ∧ RegAnn (G.piece i) ε := by
  intro L N T
  let Rn := D.normalizedData hN
  have hlin : (r.val : ℤ) = 1 → preparedCoefficientClockPower (D.normalizedData hN)
      (F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ true D hN cell.val) r ≠ 0 := by
    intro h
    exfalso
    have h' : r.val = 1 := by exact_mod_cast h
    omega
  have htw := precut_room_annulus_of_time_weights_reg_chart F hsub hcoord hscalar η₀ true D hN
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


end S3

section S4

open Hilbert16.RegularSubdivision (RegBox regBox_of_nozero BoxStateRegular RegAnn)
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

/-- A contact kernel fixed on the signed exponents gives annulus pieces on
every later small contact chart. The baseline is read in the prepared
argument space. Source: 09-subdivision.tex:130–146,243–261,467–477. -/
theorem precut_signed_kernel_annulus_subdivision_reg_chart
    (cell : OpenClockCell F.partition)
    (E : RealComplexStrongUnits (F.prepared cell.val).unit)
    (r : Fin (max M q + 1))
    (baseline : Space a → ℝ)
    (hbaseline : GloballySubanalyticOn (parameterBase (F.partition.cell cell.val)) baseline)
    {η : ℝ} (hη : 0 < η) :
    let L := signedNearCenterPiece Q C.center η₀ (stateSign_sign b)
    let Rn := D.normalizedData hN
    let N := F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ b D hN cell.val
    let T := preparedClockPiece L (F.partition.definableCell cell.val) cell.property N
    ∀ {S0 : Set (Space (F.prepared cell.val).argumentCount)} {ε δ : ℝ}
      (room : CoefficientKernelRoom
        (F.signedNormalizedProjection_units cell.val b E)
        (scaledCoefficientCorrectionData (max M q) q r)
        (preparedExponentClockPower (F.signedNormalizedProjection cell.val b) r : ℝ)
        (fun k => ((F.signedNormalizedProjection cell.val b).argumentExponent k : ℝ))
        (preparedMixedClockPower (F.signedNormalizedProjection cell.val b) r)
        (coefficientContactStateWeight (max M q) q r) S0 ε δ)
      (S : ScalarIdentityPiece A),
      let Ck := contactClockPiece T hbaseline η
      S.region ⊆ Ck.region →
      S.coordinate = Ck.coordinate →
      S.scalar = Ck.scalar →
      (∀ x ∈ S.region, (Rn.numerator (clockBasePoint L x)).coeff r.val ≠ 0) →
      (∀ x ∈ S.region, (Rn.denominator (clockBasePoint L x)).coeff 0 ≠ 0) →
      (∀ x ∈ S.region, preparedCoefficientContactBaseline Rn N baseline
        (fun j => x (Fin.castAdd 2 j)) ∈ S0) →
      (∀ x ∈ S.region, ‖(preparedCoefficientContactProfiles Rn N r baseline).value
        (fun j => x (Fin.castAdd 2 j)) (S.coordinate x).1 (S.coordinate x).2‖ < δ) →
      ∃ G : ScalarPieceSubdivision S, ∀ k, (G.piece k).coordinate = S.coordinate ∧ RegAnn (G.piece k) ε := by
  intro L Rn N T S0 ε δ room S Ck hreg hpiece hscale hlead hden hbase hprof
  let ordinary : Space a → Space (F.prepared cell.val).argumentCount :=
    preparedCoefficientContactBaseline Rn N baseline
  let X := preparedCoefficientContactProfiles Rn N r baseline
  have hcount :
      1 + ((Finset.univ.erase r).card + (Finset.univ.erase (0 : Fin (q + 1))).card) =
        X.count := rfl
  let factors : Fin room.count → ScalarFactor a X.count :=
    fun k => hcount ▸ parameterPullbackFactor (room.kernels k) ordinary
  have hcoordinates (x : Space (a + 2)) : S.coordinate x =
      ((T.coordinate x).1 - baseline (fun j => x (Fin.castAdd 2 j)), (T.coordinate x).2) := by
    rw [hpiece]
    change (1 * ((T.coordinate x).1 - baseline (fun j => x (Fin.castAdd 2 j))),
      (T.coordinate x).2) = _
    simp only [one_mul]
  have hgeometry (x : Space (a + 2)) (hx : x ∈ S.region) :
      x ∈ T.region ∧
      0 < baseline (fun j => x (Fin.castAdd 2 j)) ∧
      baseline (fun j => x (Fin.castAdd 2 j)) < (T.coordinate x).1 ∧
      ((T.coordinate x).1 - baseline (fun j => x (Fin.castAdd 2 j))) /
        baseline (fun j => x (Fin.castAdd 2 j)) < η := by
    have hm := hreg hx
    change x ∈ T.region ∧ _ ∧ _ ∧ _ at hm
    have ht : 0 < baseline (fun j => x (Fin.castAdd 2 j)) := by
      by_contra h
      have hle := le_of_not_gt h
      have hprod := mul_nonpos_of_nonneg_of_nonpos hη.le hle
      nlinarith [hm.2.2.1, hm.2.2.2]
    refine ⟨hm.1, ht, hm.2.2.1, (div_lt_iff₀ ht).mpr ?_⟩
    nlinarith [hm.2.2.2]
  have hparameter : ∀ x ∈ S.region,
      (fun j => x (Fin.castAdd 2 j)) ∈ parameterBase (F.partition.cell cell.val) := by
    intro x hx
    exact (hreg hx).2.1
  have hbaseline' := scalarParameterFunction_definable S hbaseline hparameter
  have hnonneg := fun x hx => (hgeometry x hx).2.1.le
  have hordinary (k) : GloballySubanalyticOn S.region
      (fun x => ordinary (fun j => x (Fin.castAdd 2 j)) k) :=
    globallySubanalyticOn_mul
      (scalarParameterFunction_definable S (N.argumentDefinable k) hparameter)
      (globallySubanalyticOn_rpow_rat hbaseline' hnonneg (N.argumentExponent k))
  have hmixed (k : Fin (preparedCoefficientMixedProfiles Rn N r).count) :
      GloballySubanalyticOn (parameterBase (F.partition.cell cell.val))
        ((preparedCoefficientMixedProfiles Rn N r).coefficient k) := by
    dsimp only [preparedCoefficientMixedProfiles, appendScalarProfiles,
      preparedNumeratorCoefficientProfiles, preparedDenominatorCoefficientProfiles,
      numeratorProfiles] at k ⊢
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;> simp only [Fin.append_left, Fin.append_right]
    · exact globallySubanalyticOn_div (N.coefficientDefinable _) (N.coefficientDefinable _)
    · exact globallySubanalyticOn_div (N.coefficientDefinable _) (N.coefficientDefinable _)
  have hcoeff (k) : GloballySubanalyticOn S.region
      (fun x => X.coefficient k (fun j => x (Fin.castAdd 2 j))) :=
    contactProfiles_coefficient_definable (preparedCoefficientMixedProfiles Rn N r) baseline
      (preparedCoefficientMixedProfiles_state_ne Rn N r) _
      (fun k => scalarParameterFunction_definable S (hmixed k) hparameter) hbaseline' hnonneg k
  have hstate : ∀ x ∈ S.region, 0 < (S.coordinate x).2 := by
    intro x hx
    rw [hcoordinates, preparedClockPiece_state_eq_reg]
    exact (signedNearCenterPiece_state_bounds Q C.center η₀ (stateSign_sign b)
      ((hgeometry x hx).1).1).1
  let amplitude := fun p => preparedCoefficientAmplitude Rn N r p *
    Real.rpow (baseline p) ((preparedCoefficientClockPower Rn N r : ℝ) - 1) *
    room.normalization (ordinary p)
  apply exists_annulusRoom_subdivision_reg_chart S ε ordinary X hstate hordinary hcoeff factors
    (fun k => ?_) amplitude (1 : ℚ) (r.val : ℤ) (fun _ => one_ne_zero)
    (fun x hx => ?_) (fun k p => ?_) (fun k p Y z => ?_) (fun k x hx => ?_) (fun x hx => ?_)
  · obtain ⟨B, center, radius, hradius, hroom, hk⟩ := room.kernel_form k
    refine ⟨B, center, radius, hradius, hroom, ?_⟩
    change parameterPullbackFactor (room.kernels k) ordinary =
      stateIndependentFactor B ordinary center radius hradius hroom
    exact (congrArg (fun f => parameterPullbackFactor f ordinary) hk).trans
      (parameterPullbackFactor_id B center radius hradius hroom ordinary)
  · let p : Space a := fun j => x (Fin.castAdd 2 j)
    have hpos : 0 < Real.rpow (baseline p)
        ((preparedCoefficientClockPower Rn N r : ℝ) - 1) := by
      rw [Real.rpow_eq_pow]
      exact Real.rpow_pos_of_pos (hgeometry x hx).2.1 _
    have hmem : x ∈ preparedClockRegion L (F.partition.cell cell.val) := by
      simpa only [T, preparedClockPiece_region_eq_reg] using (hgeometry x hx).1
    exact mul_ne_zero (mul_ne_zero
      (preparedCoefficientAmplitude_nonzero Rn N r hmem (hlead x hx) (hden x hx))
      (ne_of_gt hpos)) (room.normalization_ne _ (hbase x hx))
  · change (parameterPullbackFactor (room.kernels k) ordinary).value p 0 0 = 1
    exact room.value_one k (ordinary p)
  · change (parameterPullbackFactor (room.kernels k) ordinary).value p Y z =
      (parameterPullbackFactor (room.kernels k) ordinary).value p Y 0
    exact room.value_state k (ordinary p) Y z
  · let p : Space a := fun j => x (Fin.castAdd 2 j)
    let θc : ℝ := (T.coordinate x).1 - baseline p
    let u : ℝ := (L.coordinate x).2
    have hθc : 0 < θc := sub_pos.mpr (hgeometry x hx).2.2.1
    have hclock : (T.coordinate x).1 = baseline p + θc := by dsimp only [θc]; ring
    have hmem : x ∈ preparedClockRegion L (F.partition.cell cell.val) := by
      simpa only [T, preparedClockPiece_region_eq_reg] using (hgeometry x hx).1
    have hcontact := precut_signed_kernel_contact_scalar_reg F hsub hcoord hscalar η₀ b D hN cell E r
      baseline hbaseline η hθc hmem (hgeometry x hx).2.1 hclock (hlead x hx) (hden x hx)
      room k (ordinary p) (X.value p θc u) rfl rfl (hbase x hx)
    have hpair : S.coordinate x = (θc, u) := by
      refine Prod.ext ?_ ?_
      · simpa only [θc] using congrArg Prod.fst (hcoordinates x)
      · rw [hcoordinates, preparedClockPiece_state_eq_reg]
    have hvalue :
        (room.kernels k).value (ordinary p) (X.value p θc u) 0 =
          (factors k).value p (X.value p θc u) 0 := rfl
    rw [hpair, hscale]
    simp only [Rat.cast_one, Real.rpow_eq_pow, Real.rpow_one]
    change Ck.scalar p (θc, u) = _
    dsimp only [amplitude]
    exact (hcontact.trans (congrArg
      (fun v =>
        (preparedCoefficientAmplitude Rn N r p *
            Real.rpow (baseline p) ((preparedCoefficientClockPower Rn N r : ℝ) - 1)) *
          θc * u ^ (r.val : ℤ) * room.normalization (ordinary p) * v) hvalue)).trans
      (by ring)
  · let p := fun j => x (Fin.castAdd 2 j)
    let Y := X.value p (S.coordinate x).1 (S.coordinate x).2
    have hs := room.small (ordinary p) (hbase x hx) Y (hprof x hx)
    refine And.intro hs.1 (And.intro hs.2.1 (fun k => ?_))
    have hk := hs.2.2 k
    have hweights := precut_contact_stateWeight_reg F hsub hcoord hscalar η₀ b D hN cell r baseline
    have hsum :
        ∑ j, coefficientContactStateWeight (max M q) q r j * Y j *
            fderiv ℝ (fun Z => (factors k).value p Z 0) Y (Pi.single j 1) =
          ∑ j, (X.statePower j : ℝ) * Y j *
            fderiv ℝ (fun Z => (factors k).value p Z 0) Y (Pi.single j 1) :=
      Finset.sum_congr rfl fun j _ =>
        congrArg (fun w => w * Y j *
          fderiv ℝ (fun Z => (factors k).value p Z 0) Y (Pi.single j 1)) (hweights j)
    exact hsum ▸ hk


/-- Mixed ratios below a tolerance fixed before displacement make the later
contact tuple small enough for the signed kernel annulus.
Source: 09-subdivision.tex:127–146,467–477. -/
theorem precut_signed_kernel_annulus_of_mixed_bounds_reg_chart
    (cell : OpenClockCell F.partition)
    (E : RealComplexStrongUnits (F.prepared cell.val).unit)
    (r : Fin (max M q + 1))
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
        (S : ScalarIdentityPiece A),
        let Ck := contactClockPiece T hbaseline η
        S.region ⊆ Ck.region →
        S.coordinate = Ck.coordinate →
        S.scalar = Ck.scalar →
        (∀ x ∈ S.region, (Rn.numerator (clockBasePoint L x)).coeff r.val ≠ 0) →
        (∀ x ∈ S.region, (Rn.denominator (clockBasePoint L x)).coeff 0 ≠ 0) →
        (∀ x ∈ S.region, preparedCoefficientContactBaseline Rn N baseline
          (fun j => x (Fin.castAdd 2 j)) ∈ S0) →
        (∀ x ∈ S.region, ∀ j,
          |(preparedCoefficientMixedProfiles Rn N r).value
            (fun i => x (Fin.castAdd 2 i)) (T.coordinate x).1 (T.coordinate x).2 j| < μ) →
        ∃ G : ScalarPieceSubdivision S, ∀ k, (G.piece k).coordinate = S.coordinate ∧ RegAnn (G.piece k) ε := by
  intro L Rn N T
  obtain ⟨μ, hμ, hcut⟩ :=
    contactProfiles_uniform_small (preparedCoefficientMixedProfiles Rn N r) hδ
  refine ⟨μ, hμ, ?_⟩
  intro S0 ε room S Ck hreg hpiece hscale hlead hden hbase hmixed
  apply precut_signed_kernel_annulus_subdivision_reg_chart F hsub hcoord hscalar η₀ b D hN cell E r baseline
    hbaseline hη room S hreg hpiece hscale hlead hden hbase
  intro x hx
  let p : Space a := fun j => x (Fin.castAdd 2 j)
  let θc : ℝ := (T.coordinate x).1 - baseline p
  let u : ℝ := (T.coordinate x).2
  have hcoordinates : S.coordinate x = (θc, u) := by
    rw [hpiece]
    change (1 * ((T.coordinate x).1 - baseline p), (T.coordinate x).2) = _
    simp only [one_mul, θc, u]
  have hm := hreg hx
  change x ∈ T.region ∧ _ ∧ _ ∧ _ at hm
  have hbasepos : 0 < baseline p := by
    by_contra h
    have hle := le_of_not_gt h
    have hprod := mul_nonpos_of_nonneg_of_nonpos hη.le hle
    nlinarith [hm.2.2.1, hm.2.2.2]
  have hθc : 0 < θc := sub_pos.mpr hm.2.2.1
  have hdiv : θc / baseline p < η := (div_lt_iff₀ hbasepos).mpr (by nlinarith [hm.2.2.2])
  have hnorm := hcut baseline (preparedCoefficientMixedProfiles_state_ne Rn N r) p θc
    hbasepos hθc (le_of_lt (lt_of_lt_of_le hdiv hη1)) (lt_of_lt_of_le hdiv hηδ) u
    (fun j => by
      have hclock : baseline p + θc = (T.coordinate x).1 := by dsimp only [θc]; ring
      simpa only [hclock, u] using hmixed x hx j)
  rw [hcoordinates]
  simp only [preparedCoefficientContactProfiles]
  exact hnorm


/-- Mixed coefficient ratios below the cell tolerance make later contact
profiles small enough for the signed kernel annulus.
Source: 09-subdivision.tex:243–261,433–477. -/
theorem precut_signed_kernel_annulus_of_mixed_ratios_reg_chart
    (cell : OpenClockCell F.partition)
    (E : RealComplexStrongUnits (F.prepared cell.val).unit)
    (r : Fin (max M q + 1))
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
        (S : ScalarIdentityPiece A),
        let Ck := contactClockPiece T hbaseline η
        S.region ⊆ Ck.region →
        S.coordinate = Ck.coordinate →
        S.scalar = Ck.scalar →
        (∀ x ∈ S.region, (Rn.numerator (clockBasePoint L x)).coeff r.val ≠ 0) →
        (∀ x ∈ S.region, (Rn.denominator (clockBasePoint L x)).coeff 0 ≠ 0) →
        (∀ x ∈ S.region, preparedCoefficientContactBaseline Rn N baseline
          (fun j => x (Fin.castAdd 2 j)) ∈ S0) →
        (∀ x ∈ S.region, ∀ k,
          |actualCoefficientMixedRatios Rn r x k| < μ) →
        ∃ G : ScalarPieceSubdivision S, ∀ k, (G.piece k).coordinate = S.coordinate ∧ RegAnn (G.piece k) ε := by
  intro L Rn N T
  obtain ⟨μAnn, hμAnn, hann⟩ :=
    precut_signed_kernel_annulus_of_mixed_bounds_reg_chart F hsub hcoord hscalar η₀ b D hN
      cell E r baseline hbaseline hη hη1 hδ hηδ
  obtain ⟨μ, hμ, hprofile⟩ := F.exists_precut_mixed_profile_tolerance cell hμAnn
  refine ⟨μ, hμ, ?_⟩
  intro S0 ε0 room S Ck hreg hpiece hscale hlead hden hbase hratios
  apply hann room S hreg hpiece hscale hlead hden hbase
  intro x hx j
  have hm := hreg hx
  change x ∈ T.region ∧ _ ∧ _ ∧ _ at hm
  have hmem : x ∈ preparedClockRegion L (F.partition.cell cell.val) := by
    simpa only [T, preparedClockPiece_region_eq_reg] using hm.1
  simpa only [preparedClockPiece_state_eq_reg] using
    hprofile hsub hcoord hscalar η₀ b D hN r x hmem (hratios x hx) j


end S4

section S5

open Hilbert16.RegularSubdivision (RegBox regBox_of_nozero BoxStateRegular RegAnn)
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
theorem precut_signed_kernel_annulus_of_outer_ratios_reg_chart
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
        ∃ G : ScalarPieceSubdivision S, ∀ k, (G.piece k).coordinate = S.coordinate ∧ RegAnn (G.piece k) ε := by
  intro L Rn N T
  obtain ⟨μ, hμ, hann⟩ :=
    precut_signed_kernel_annulus_of_mixed_ratios_reg_chart F hsub hcoord hscalar η₀ b D hN
      cell E r baseline hbaseline hη hη1 hδ hηδ
  refine ⟨μ, hμ, ?_⟩
  intro S0 ε0 room ρ' D' hN' S Ck hreg hpiece hscale hlead hden hbase hnum hcoeff
  apply hann room S hreg hpiece hscale hlead hden hbase
  intro x hx k
  have hm := hreg hx
  change x ∈ T.region ∧ _ ∧ _ ∧ _ at hm
  have hmem : x ∈ preparedClockRegion L (F.partition.cell cell.val) := by
    simpa only [T, preparedClockPiece_region_eq_reg] using hm.1
  exact actualCoefficientMixedRatios_of_signedNear_disk_reg R hsub hcoord hscalar
    C.center η₀ (stateSign_sign b) D' hN' D hN r hr hmem.1 (hnum x hx) (hcoeff x hx) k


end S5

section S6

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

/-- A contact chart inside the far small-scale child is an annulus. The
leading numerator coefficient is the outer monomial of the original
signed-near disk, carried to the restricted disk at the same clock base,
and the denominator constant term is the normalized center value. Membership
in the child supplies the state cutoff and the radius tube.
Source: 09-subdivision.tex:433–477,540–571. -/
theorem precut_signed_kernel_annulus_on_small_scale_contact_reg_chart
    (cell : OpenClockCell F.partition)
    (E : RealComplexStrongUnits (F.prepared cell.val).unit)
    (r : Fin (max M q + 1)) (hr : r.val = n + 1)
    (baseline : Space a → ℝ)
    (hbaseline : GloballySubanalyticOn (parameterBase (F.partition.cell cell.val)) baseline)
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
            (coefficientContactStateWeight (max M q) q r) S0 ε δ)
          (S : ScalarIdentityPiece A),
          let Ck := contactClockPiece T hbaseline η
          S.region ⊆ Ck.region →
          S.coordinate = Ck.coordinate →
          S.scalar = Ck.scalar →
          (∀ x ∈ S.region, preparedCoefficientContactBaseline Rn N baseline
            (fun j => x (Fin.castAdd 2 j)) ∈ S0) →
          S.region ⊆ (smallScaleOuterPiece C.positiveCenterPiece
            (F.partition.definableCell cell.val) cell.property
            (F.prepared cell.val)
            (RegularCriticalBranch.radiusIndex n
              (signedNormalizationCount M q + (signedNormalizationCount M q + m)))
            (H := H) δScale ηSmall).region →
          ∃ G : ScalarPieceSubdivision S, ∀ k, (G.piece k).coordinate = S.coordinate ∧ RegAnn (G.piece k) ε := by
  intro L Rn N T
  obtain ⟨μ, hμ, hann⟩ :=
    precut_signed_kernel_annulus_of_outer_ratios_reg_chart F hsub hcoord hscalar η₀ true D hN
      cell E r hr baseline hbaseline hη hη1 hδ hηδ
  obtain ⟨K, α, δCut, hK, hα, hαone, hδCut, hδroom, hδone, hdenK, hratios⟩ :=
    exists_precut_signed_outer_ratios C D0 hN0 hroom hμ
  refine ⟨K, μ, α, δCut, hK, hμ, hα, hαone, hδCut, hδroom, hδone, ?_⟩
  intro H δScale ηSmall hfac hηSmall S0 ε0 room S _ hreg hpiece hscale hbase hsubS
  let Dnear := D0.signedNear C.center η₀ (stateSign_sign true) hbase0 hroom hηρ
  let LP := signedNearCenterPiece P C.center η₀ (stateSign_sign true)
  have hregion : ∀ x ∈ S.region, x ∈ L.region := by
    intro x hx
    have hm := hreg hx
    change x ∈ T.region ∧ _ ∧ _ ∧ _ at hm
    have hmem : x ∈ preparedClockRegion L (F.partition.cell cell.val) := by
      simpa only [T, preparedClockPiece_region_eq_reg] using hm.1
    exact hmem.1
  have hprep : ∀ x ∈ S.region,
      0 < (LP.coordinate x).2 ∧
      (LP.coordinate x).2 < δCut ∧
      (LP.coordinate x).2 < 2 * (ρ / 4) ∧
      clockBasePoint LP x ∈ C.center.base ∧
      clockBasePoint LP x ∈ Dnear.base ∧
      C.radius (clockBasePoint LP x) ≤ α * (LP.coordinate x).2 / 2 := by
    intro x hx
    have hLQ : x ∈ L.region := hregion x hx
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
    have hcut := smallScaleOuter_mem_positive_cutoff_reg C F cell hα hfac hηSmall (hsubS hx)
    have hstate : (C.positiveCenterPiece.coordinate x).2 < δCut := hcut.2.1
    have hradlt : C.radius (clockBasePoint C.positiveCenterPiece x) <
        (α / 2) * (C.positiveCenterPiece.coordinate x).2 := hcut.2.2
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
  apply hann room Dnear hN' S hreg hpiece hscale hlead hden0 hbase
  · intro x hx k hk
    obtain ⟨hpos, hlt, htwo, hbaseV, hmemD, hrad⟩ := hprep x hx
    have hcoeff := hdenK η₀ (stateSign_sign true) hbase0 hηρ hN'
      (clockBasePoint LP x) hmemD
    have hrat := hratios η₀ (stateSign true) (stateSign_sign true) (ρ / 4) Dnear hN'
      (clockBasePoint LP x) hbaseV hmemD hcoeff ((LP.coordinate x).2)
      hpos hlt htwo hrad
    exact hrat.2.1 k hk
  · intro x hx k hk hkq
    obtain ⟨hpos, hlt, htwo, hbaseV, hmemD, hrad⟩ := hprep x hx
    have hcoeff := hdenK η₀ (stateSign_sign true) hbase0 hηρ hN'
      (clockBasePoint LP x) hmemD
    have hrat := hratios η₀ (stateSign true) (stateSign_sign true) (ρ / 4) Dnear hN'
      (clockBasePoint LP x) hbaseV hmemD hcoeff ((LP.coordinate x).2)
      hpos hlt htwo hrad
    exact hrat.2.2 k hk hkq


end S6

section S7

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
theorem precut_signed_kernel_annulus_on_pureTime_overlap_reg_chart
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
          ∃ G : ScalarPieceSubdivision chart, ∀ k, (G.piece k).coordinate = chart.coordinate ∧ RegAnn (G.piece k) ε := by
  intro L Rn N T j c baseline
  have hbaseline : GloballySubanalyticOn (parameterBase (F.partition.cell cell.val)) baseline :=
    contactBaseline_definable (N.argumentDefinable j) (N.argumentExponent j) c
  have hann := precut_signed_kernel_annulus_on_small_scale_contact_reg_chart F hsub hcoord hscalar η₀ D hN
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


end S7

section S8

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
theorem exists_uniform_pureTime_outer_cutoff_reg_chart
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
              ∃ G : ScalarPieceSubdivision chart, ∀ i, (G.piece i).coordinate = chart.coordinate ∧ RegAnn (G.piece i) ε := by
  intro L Rn N T t j c
  have hslot := precut_signed_kernel_annulus_on_pureTime_overlap_reg_chart F hsub hcoord hscalar η₀ D hN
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


end S8

section S9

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
theorem exists_far_child_contact_family_cutoff_reg_chart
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
                  ∀ i, (G.piece i).coordinate = chart.coordinate ∧ RegAnn (G.piece i) ε := by
  intro L Rn N T
  have hfam := exists_preparedContact_slot_family L (F.partition.definableCell cell.val)
    cell.property N hδTime hη
  dsimp only at hfam
  obtain ⟨Dsub, t, slot, height, hpos, hcover, -⟩ := hfam
  obtain ⟨α₀, δ₀, hα₀, hδ₀, huse⟩ :=
    exists_uniform_pureTime_outer_cutoff_reg_chart F hsub hcoord hscalar η₀ D hN cell E r hr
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


end S9

section S10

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
theorem far_child_contact_family_annuli_reg_atlas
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
    T.ChartAtlasOver (positiveCenterCellPiece C F cell).region →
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
            ∀ i, (G.piece i).HasLiteralChartAtlas ∧ RegAnn (G.piece i) ε := by
  intro L N T hTat
  have hprof := far_child_small_profile_annulus_reg_chart F hsub hcoord hscalar η₀ D hN
    cell E r hr hn hδProfile weights roomS hweights D0 hN0 hroom hbase0 hηρ hN'
  dsimp only at hprof
  obtain ⟨α, δCut, hα, hδCut, hprofUse⟩ := hprof
  have hfam := exists_far_child_contact_family_cutoff_reg_chart F hsub hcoord hscalar η₀ D hN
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
  · obtain ⟨G, hG⟩ := hprofUse H δScale ηSmall hfacP hcutP (Esub.piece k)
      (fun x hx => hOT (Esub.subset k hx)) hsmall.1 hsmall.2.1 (Esub.subset k)
      (fun x hx l hl => lt_of_lt_of_le (hsmall.2.2 x hx l hl) hδTime_le)
    refine ⟨G, fun i => ⟨hTat (G.piece i) (fun x hx => hOT (Esub.subset k (G.subset i hx)))
      (fun x hx => (Esub.subset k (G.subset i hx)).1.1)
      (fun x _ => by rw [(hG i).1, hsmall.1]), (hG i).2⟩⟩
  · have hbase := hmem (slot s) (height s)
    obtain ⟨G, hG⟩ := htail roomK hbase
    have hCat := chartAtlasOver_pureTimeContact T (positiveCenterCellPiece C F cell).region
      (N.argumentDefinable (slot s)) (N.argumentExponent (slot s)) (height s) η hTat
    rw [heq]
    exact ⟨G, fun i => ⟨hCat (G.piece i) (fun x hx => (G.subset i hx).2)
      (fun x hx => (G.subset i hx).1.1.1) (fun x _ => by rw [(hG i).1]; rfl), (hG i).2⟩⟩


end S10

end Hilbert16.ScalarSubdivision
