import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.BoxRecursion
import Hilbert16.RegularSubdivision.Box.PrecutCoefficientAnnuli
import Hilbert16.RegularSubdivision.Box.PrecutOuterGeometry
import Hilbert16.RegularSubdivision.Box.SmallScaleContactAnnuli
import Hilbert16.RegularSubdivision.Box.SmallScaleContactCharts
import Hilbert16.RegularSubdivision.Box.SmallScalePositiveAnnuli
import Hilbert16.ScalarSubdivision.ActualNormalizedCriticalPreparation
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoefficientIndexWeights
import Hilbert16.ScalarSubdivision.CoefficientRationalCorrection
import Hilbert16.ScalarSubdivision.ContactCharts
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchPhysicalField
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.CriticalNumeratorNonvanishing
import Hilbert16.ScalarSubdivision.FullCriticalPreparations
import Hilbert16.ScalarSubdivision.JointSignedCriticalPreparation
import Hilbert16.ScalarSubdivision.NearCenterClockPieces
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.NormalizedSignedPreparationData
import Hilbert16.ScalarSubdivision.PrecutOuterAnalyticChoices
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockData
import Hilbert16.ScalarSubdivision.PreparedClockSubdivision
import Hilbert16.ScalarSubdivision.PreparedCoefficientContactInput
import Hilbert16.ScalarSubdivision.PreparedCoefficientCorrectionProfiles
import Hilbert16.ScalarSubdivision.PureTimeContact
import Hilbert16.ScalarSubdivision.PureTimeContactCharts
import Hilbert16.ScalarSubdivision.PureTimeSplit
import Hilbert16.ScalarSubdivision.RationalCoefficientNormalization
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
/-! # Small-scale responses from the fixed full-branch rooms -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

/-- A coefficient state weight depends on its argument count only through
the length of the zero pure-time prefix. -/
theorem coefficientCorrectionStateWeight_cast_reg
    {n0 n1 M0 q0 : ℕ} (r : Fin (M0 + 1)) (h : n0 = n1)
    (j : Fin (n0 + ((Finset.univ.erase r).card +
      (Finset.univ.erase (0 : Fin (q0 + 1))).card))) :
    coefficientCorrectionStateWeight n0 M0 q0 r j =
      coefficientCorrectionStateWeight n1 M0 q0 r (Fin.cast
        (congrArg (fun k => k + ((Finset.univ.erase r).card +
          (Finset.univ.erase (0 : Fin (q0 + 1))).card)) h) j) := by
  subst h
  rfl

/-- State powers agree when two profile indices have the same value
and both bounds are the profile count. -/
theorem ScalarProfiles.statePower_cast_nat_reg {a : ℕ} (X : ScalarProfiles a) {n0 n1 : ℕ}
    (h0 : n0 = X.count) (h1 : n1 = X.count) (i0 : Fin n0) (i1 : Fin n1)
    (hv : (i0 : ℕ) = (i1 : ℕ)) :
    (X.statePower (Fin.cast h0 i0) : ℝ) = (X.statePower (Fin.cast h1 i1) : ℝ) := by
  apply congrArg
  apply congrArg
  apply Fin.ext
  rw [Fin.val_cast, Fin.val_cast]
  exact hv

variable {d a M q m n : ℕ} {A : PolynomialFieldFamily d a}
    {s : ScalarBoxState_reg A} {θ : ℝ}
    {C : RegularCriticalBranch s.piece s.box n θ}
    {R : RationalScalarData s.piece M q}
    {earlier : Fin m → Space (a + 1) → ℝ}

/-- Signed coefficient weights equal the later profile state powers
after the argument index is sent along the prepared count.
Source: 09-subdivision.tex:213–242,433–470. -/
theorem signed_correction_stateWeight_cast_profile_reg
    (F : FullCriticalPreparation C (jointSignedNormalizedEarlier R C.center earlier))
    (hsub : s.piece.region ⊆ s.piece.region)
    (hcoord : s.piece.coordinate = s.piece.coordinate)
    (hscalar : s.piece.scalar = s.piece.scalar)
    (η₀ : ℝ) {ρ₀ : ℝ}
    (D : RationalDiskData ((R.restrictTo hsub hcoord hscalar).signedNear C.center η₀
      (stateSign_sign true)) ρ₀)
    (hN : ∀ x ∈ (signedNearCenterPiece s.piece C.center η₀ (stateSign_sign true)).region,
      ((R.restrictTo hsub hcoord hscalar).signedNear C.center η₀ (stateSign_sign true)).numerator
        (clockBasePoint (signedNearCenterPiece s.piece C.center η₀
          (stateSign_sign true)) x) ≠ 0)
    (cell : OpenClockCell F.partition) (r : Fin (max M q + 1)) :
    let signed := F.signedNormalizedProjection cell.val true
    let N := F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ true D hN cell.val
    let h : signed.argumentCount = N.argumentCount :=
      (precut_signed_argumentCount_reg F true cell.val).trans
        (precut_actual_argumentCount_reg F hsub hcoord hscalar η₀ true D hN cell.val).symm
    ∀ j : Fin (signed.argumentCount + ((Finset.univ.erase r).card +
        (Finset.univ.erase (0 : Fin (q + 1))).card)),
      coefficientCorrectionStateWeight signed.argumentCount (max M q) q r j =
        ((preparedCoefficientCorrectionProfiles (D.normalizedData hN) N r).statePower
          (Fin.cast (congrArg (fun k => k + ((Finset.univ.erase r).card +
            (Finset.univ.erase (0 : Fin (q + 1))).card)) h) j) : ℝ) := by
  intro signed N h j
  let cards := (Finset.univ.erase r).card + (Finset.univ.erase (0 : Fin (q + 1))).card
  have hcast := coefficientCorrectionStateWeight_cast_reg r h j
  rw [hcast]
  have hw := precut_room_stateWeight_reg F hsub hcoord hscalar η₀ true D hN cell r
  dsimp only at hw
  exact hw (Fin.cast (congrArg (fun k => k + cards) h) j)

/-- The same weights equal the profile state powers on the signed index.
Source: 09-subdivision.tex:213–242,467–477. -/
theorem signed_correction_stateWeight_eq_profile_reg
    (F : FullCriticalPreparation C (jointSignedNormalizedEarlier R C.center earlier))
    (hsub : s.piece.region ⊆ s.piece.region)
    (hcoord : s.piece.coordinate = s.piece.coordinate)
    (hscalar : s.piece.scalar = s.piece.scalar)
    (η₀ : ℝ) {ρ₀ : ℝ}
    (D : RationalDiskData ((R.restrictTo hsub hcoord hscalar).signedNear C.center η₀
      (stateSign_sign true)) ρ₀)
    (hN : ∀ x ∈ (signedNearCenterPiece s.piece C.center η₀ (stateSign_sign true)).region,
      ((R.restrictTo hsub hcoord hscalar).signedNear C.center η₀ (stateSign_sign true)).numerator
        (clockBasePoint (signedNearCenterPiece s.piece C.center η₀
          (stateSign_sign true)) x) ≠ 0)
    (cell : OpenClockCell F.partition) (r : Fin (max M q + 1)) :
    ∀ j : Fin ((F.signedNormalizedProjection cell.val true).argumentCount +
        ((Finset.univ.erase r).card + (Finset.univ.erase (0 : Fin (q + 1))).card)),
      coefficientCorrectionStateWeight
          (F.signedNormalizedProjection cell.val true).argumentCount (max M q) q r j =
        ((preparedCoefficientCorrectionProfiles (D.normalizedData hN)
          (F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ true D hN cell.val)
          r).statePower j : ℝ) := by
  intro j
  have hw := signed_correction_stateWeight_cast_profile_reg F hsub hcoord hscalar η₀ D hN cell r
  dsimp only at hw
  rw [hw j]
  rfl

/-- A signed pre-cut choice already meets every pure-time overlap of the
later actual far child. Argument indices are the original prepared ones.
Source: 09-subdivision.tex:130–146,540–571. -/
theorem signedChoice_farChild_pureTime_baseline_reg
    (F : FullCriticalPreparation C (jointSignedNormalizedEarlier R C.center earlier))
    (hsub : s.piece.region ⊆ s.piece.region)
    (hcoord : s.piece.coordinate = s.piece.coordinate)
    (hscalar : s.piece.scalar = s.piece.scalar)
    (η₀ : ℝ) {ρ₀ : ℝ}
    (D : RationalDiskData ((R.restrictTo hsub hcoord hscalar).signedNear C.center η₀
      (stateSign_sign true)) ρ₀)
    (hN : ∀ x ∈ (signedNearCenterPiece s.piece C.center η₀ (stateSign_sign true)).region,
      ((R.restrictTo hsub hcoord hscalar).signedNear C.center η₀ (stateSign_sign true)).numerator
        (clockBasePoint (signedNearCenterPiece s.piece C.center η₀
          (stateSign_sign true)) x) ≠ 0)
    (cell : OpenClockCell F.partition)
    (E : RealComplexStrongUnits (F.prepared cell.val).unit)
    (r : Fin (max M q + 1)) {ε : ℝ}
    (choice : PrecutIndexChoice
      (F.signedNormalizedProjection_units cell.val true E)
      (scaledCoefficientCorrectionData (max M q) q r)
      (F.signedNormalizedProjection cell.val true).argumentExponent
      (ordinaryPureData (F.signedNormalizedProjection cell.val true).argumentCoefficient
        (F.signedNormalizedProjection cell.val true).argumentExponent)
      (coefficientCorrectionStateWeight
        (F.signedNormalizedProjection cell.val true).argumentCount (max M q) q r)
      (preparedExponentClockPower (F.signedNormalizedProjection cell.val true) r : ℝ)
      (preparedMixedClockPower (F.signedNormalizedProjection cell.val true) r)
      (coefficientContactStateWeight (max M q) q r) ε)
    {η : ℝ} (hη : 0 < η) (hηle : η ≤ choice.contactη)
    {S0 : Set (Space (F.prepared cell.val).argumentCount)}
    (hS0 : S0 = choice.baselineSet) :
    let L := signedNearCenterPiece s.piece C.center η₀ (stateSign_sign true)
    let N := F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ true D hN cell.val
    let T := preparedClockPiece L (F.partition.definableCell cell.val) cell.property N
    ∀ (H δScale ηSmall : ℝ),
      let O := smallScaleOuterPiece C.positiveCenterPiece
        (F.partition.definableCell cell.val) cell.property (F.prepared cell.val)
        (RegularCriticalBranch.radiusIndex n
          (signedNormalizationCount M q + (signedNormalizationCount M q + m)))
        (H := H) δScale ηSmall
      ∀ (j : Fin N.argumentCount) (c : ℝ),
        let baseline := fun p : Space a =>
          c * contactScale (N.argumentCoefficient j p) (N.argumentExponent j : ℝ)
        ∀ x ∈ (intersectScalarPiece
          (pureTimeContactPiece T (N.argumentDefinable j) (N.argumentExponent j) c η) O).region,
          preparedCoefficientContactBaseline (D.normalizedData hN) N baseline
            (fun i => x (Fin.castAdd 2 i)) ∈ S0 := by
  classical
  intro L N T H δScale ηSmall O j c baseline x hx
  let p : Space a := fun i => x (Fin.castAdd 2 i)
  have hpiece : contactClockPiece T
      (contactBaseline_definable (N.argumentDefinable j) (N.argumentExponent j) c) η =
      pureTimeContactPiece T (N.argumentDefinable j) (N.argumentExponent j) c η := rfl
  have hxP : x ∈ (contactClockPiece T
      (contactBaseline_definable (N.argumentDefinable j) (N.argumentExponent j) c) η).region := by
    rw [hpiece]
    exact hx.2
  have hm := hxP
  change x ∈ T.region ∧
    p ∈ Hilbert16.Preparation.parameterBase (F.partition.cell cell.val) ∧
    baseline p < (T.coordinate x).1 ∧
    (T.coordinate x).1 < (1 + η) * baseline p at hm
  have ht : 0 < baseline p := by
    by_contra h
    have hle := le_of_not_gt h
    have hprod := mul_nonpos_of_nonneg_of_nonpos hη.le hle
    nlinarith [hm.2.2.1, hm.2.2.2]
  have hθpos : 0 < (T.coordinate x).1 - baseline p := sub_pos.mpr hm.2.2.1
  have hdiv : ((T.coordinate x).1 - baseline p) / baseline p < η :=
    (div_lt_iff₀ ht).mpr (by nlinarith [hm.2.2.2])
  have hclock : x ∈ preparedClockRegion L (F.partition.cell cell.val) := by
    have hregion : T.region = preparedClockRegion L (F.partition.cell cell.val) := rfl
    exact hregion ▸ hm.1
  have hcubeN := preparedClockPiece_bounded_arguments L
    (F.partition.definableCell cell.val) cell.property N x hclock
  let t : ℝ := baseline p
  let θ : ℝ := (T.coordinate x).1 - baseline p
  let bfun : Fin (F.prepared cell.val).argumentCount → ℝ :=
    fun k => N.argumentCoefficient k p
  have hsum : t + θ = (T.coordinate x).1 := by ring
  have hcubeP : (fun k : Fin (F.prepared cell.val).argumentCount =>
      bfun k * Real.rpow (t + θ)
        (((F.signedNormalizedProjection cell.val true).argumentExponent k : ℚ) : ℝ)) ∈
      Hilbert16.Preparation.argumentCube (F.prepared cell.val).argumentCount := by
    have hfun : (fun k : Fin (F.prepared cell.val).argumentCount =>
        bfun k * Real.rpow (t + θ)
          (((F.signedNormalizedProjection cell.val true).argumentExponent k : ℚ) : ℝ)) =
        (fun k : Fin (F.prepared cell.val).argumentCount =>
          N.argumentCoefficient k p *
            Real.rpow (T.coordinate x).1 (N.argumentExponent k : ℝ)) := by
      funext k
      rw [hsum, FullCriticalPreparation.actualSignedNormalizedProjection_argumentExponent_eq
        F hsub hcoord hscalar η₀ true D hN cell.val k]
    exact hfun ▸ hcubeN
  have hmem := choice.baseline_mem bfun t θ ht hθpos (hdiv.trans_le hηle) hcubeP
  have hrewrite : (fun k : Fin (F.prepared cell.val).argumentCount =>
      N.argumentCoefficient k p * Real.rpow t (N.argumentExponent k : ℝ)) =
      (fun k : Fin (F.prepared cell.val).argumentCount =>
        bfun k * Real.rpow t
          (((F.signedNormalizedProjection cell.val true).argumentExponent k : ℚ) : ℝ)) := by
    funext k
    rw [FullCriticalPreparation.actualSignedNormalizedProjection_argumentExponent_eq
      F hsub hcoord hscalar η₀ true D hN cell.val k]
  have hin : (fun k : Fin (F.prepared cell.val).argumentCount =>
      N.argumentCoefficient k p * Real.rpow t (N.argumentExponent k : ℝ)) ∈
      choice.baselineSet := by
    rw [hrewrite]
    exact hmem
  have hfn : preparedCoefficientContactBaseline (D.normalizedData hN) N baseline p =
      (fun k : Fin (F.prepared cell.val).argumentCount =>
        N.argumentCoefficient k p * Real.rpow t (N.argumentExponent k : ℝ)) := by
    funext k
    rfl
  rw [hfn, hS0]
  exact hin

theorem exists_smallScalePositive_of_signed_baseline_all_reg
    (F : FullCriticalPreparation C (jointSignedNormalizedEarlier R C.center earlier))
    (hsub : s.piece.region ⊆ s.piece.region)
    (hcoord : s.piece.coordinate = s.piece.coordinate)
    (hscalar : s.piece.scalar = s.piece.scalar)
    (η₀ : ℝ) {ρ₀ : ℝ}
    (D : RationalDiskData ((R.restrictTo hsub hcoord hscalar).signedNear C.center η₀
      (stateSign_sign true)) ρ₀)
    (hN : ∀ x ∈ (signedNearCenterPiece s.piece C.center η₀ (stateSign_sign true)).region,
      ((R.restrictTo hsub hcoord hscalar).signedNear C.center η₀ (stateSign_sign true)).numerator
        (clockBasePoint (signedNearCenterPiece s.piece C.center η₀
          (stateSign_sign true)) x) ≠ 0)
    (cell : OpenClockCell F.partition)
    (E : RealComplexStrongUnits (F.prepared cell.val).unit)
    (r : Fin (max M q + 1)) (hr : r.val = n + 1)
    {η δKernel δTime δProfile : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hδKernel : 0 < δKernel) (hηδ : η ≤ δKernel)
    (hδTime : 0 < δTime) (hδProfile : 0 < δProfile)
    (hδTime_le : δTime ≤ δProfile)
    (hn : 0 < n) (hselected : n + 1 ≤ s.box.order) (hη₀ : 0 < η₀)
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
    (hN0 : ∀ x ∈ s.piece.region, R.numerator (clockBasePoint s.piece x) ≠ 0)
    (hroom : ∀ v ∈ C.center.base, |C.center.center v| < ρ)
    (hbase0 : C.center.base ⊆ D0.base)
    (hηρ : η₀ ≤ ρ / 4)
    (hN' : ∀ x ∈ (signedNearCenterPiece s.piece C.center η₀ (stateSign_sign true)).region,
      (R.signedNear C.center η₀ (stateSign_sign true)).numerator
        (clockBasePoint (signedNearCenterPiece s.piece C.center η₀
          (stateSign_sign true)) x) ≠ 0)
    (hmem : let L := signedNearCenterPiece s.piece C.center η₀ (stateSign_sign true)
      let N := F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ true D hN cell.val
      let T := preparedClockPiece L (F.partition.definableCell cell.val) cell.property N
      ∀ (H δScale ηSmall : ℝ),
        let O := smallScaleOuterPiece C.positiveCenterPiece
          (F.partition.definableCell cell.val) cell.property (F.prepared cell.val)
          (RegularCriticalBranch.radiusIndex n
            (signedNormalizationCount M q + (signedNormalizationCount M q + m)))
          (H := H) δScale ηSmall
        ∀ (j : Fin N.argumentCount) (c : ℝ),
          let baseline := fun p : Space a =>
            c * contactScale (N.argumentCoefficient j p) (N.argumentExponent j : ℝ)
          ∀ x ∈ (intersectScalarPiece
            (pureTimeContactPiece T (N.argumentDefinable j) (N.argumentExponent j) c η) O).region,
            preparedCoefficientContactBaseline (D.normalizedData hN) N baseline
              (fun i => x (Fin.castAdd 2 i)) ∈ S0) :
    ∃ δ ηSmall : ℝ, 0 < δ ∧ 0 < ηSmall ∧
      ∃ Rsub : ScalarPieceSubdivision
          (smallScalePositivePiece C.positiveCenterPiece
            (F.partition.definableCell cell.val) cell.property (F.prepared cell.val)
            (RegularCriticalBranch.radiusIndex n
              (signedNormalizationCount M q + (signedNormalizationCount M q + m)))
            δ ηSmall),
        ∀ j, terminalScalarPiece_reg (Rsub.piece j) ε ∨
          ∃ t : ScalarBoxState_reg A, t.piece = Rsub.piece j ∧ t.rank_reg < s.rank_reg := by
  have happ := smallScalePositive_annulus_or_rank_all_reg (Q := s.piece) F hsub hcoord hscalar η₀ D hN
    cell E r hr hη hη1 hδKernel hηδ hδTime hδProfile hδTime_le rfl hn hselected hη₀
    weights roomS hweights roomK D0 hN0 hroom hbase0 hηρ hN'
  dsimp only at happ
  exact happ hmem

/-- The signed baseline family is the missing hypothesis of the small
positive annulus-or-rank_reg split. Source: 09-subdivision.tex:467–493,540–583. -/
theorem exists_smallScalePositive_of_signed_baseline_reg
    (F : FullCriticalPreparation C (jointSignedNormalizedEarlier R C.center earlier))
    (hsub : s.piece.region ⊆ s.piece.region)
    (hcoord : s.piece.coordinate = s.piece.coordinate)
    (hscalar : s.piece.scalar = s.piece.scalar)
    (η₀ : ℝ) {ρ₀ : ℝ}
    (D : RationalDiskData ((R.restrictTo hsub hcoord hscalar).signedNear C.center η₀
      (stateSign_sign true)) ρ₀)
    (hN : ∀ x ∈ (signedNearCenterPiece s.piece C.center η₀ (stateSign_sign true)).region,
      ((R.restrictTo hsub hcoord hscalar).signedNear C.center η₀ (stateSign_sign true)).numerator
        (clockBasePoint (signedNearCenterPiece s.piece C.center η₀
          (stateSign_sign true)) x) ≠ 0)
    (cell : OpenClockCell F.partition)
    (E : RealComplexStrongUnits (F.prepared cell.val).unit)
    (r : Fin (max M q + 1)) (hr : r.val = n + 1)
    {η δKernel δTime δProfile : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hδKernel : 0 < δKernel) (hηδ : η ≤ δKernel)
    (hδTime : 0 < δTime) (hδProfile : 0 < δProfile)
    (hδTime_le : δTime ≤ δProfile)
    (hn : 0 < n) (hselected : n + 1 ≤ s.box.order) (hη₀ : 0 < η₀)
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
    (hN0 : ∀ x ∈ s.piece.region, R.numerator (clockBasePoint s.piece x) ≠ 0)
    (hroom : ∀ v ∈ C.center.base, |C.center.center v| < ρ)
    (hbase0 : C.center.base ⊆ D0.base)
    (hηρ : η₀ ≤ ρ / 4)
    (hN' : ∀ x ∈ (signedNearCenterPiece s.piece C.center η₀ (stateSign_sign true)).region,
      (R.signedNear C.center η₀ (stateSign_sign true)).numerator
        (clockBasePoint (signedNearCenterPiece s.piece C.center η₀
          (stateSign_sign true)) x) ≠ 0)
    (hmem : let L := signedNearCenterPiece s.piece C.center η₀ (stateSign_sign true)
      let N := F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ true D hN cell.val
      let T := preparedClockPiece L (F.partition.definableCell cell.val) cell.property N
      ∀ (H δScale ηSmall : ℝ),
        let O := smallScaleOuterPiece C.positiveCenterPiece
          (F.partition.definableCell cell.val) cell.property (F.prepared cell.val)
          (RegularCriticalBranch.radiusIndex n
            (signedNormalizationCount M q + (signedNormalizationCount M q + m)))
          (H := H) δScale ηSmall
        ∀ (j : Fin N.argumentCount) (c : ℝ),
          let baseline := fun p : Space a =>
            c * contactScale (N.argumentCoefficient j p) (N.argumentExponent j : ℝ)
          ∀ x ∈ (intersectScalarPiece
            (pureTimeContactPiece T (N.argumentDefinable j) (N.argumentExponent j) c η) O).region,
            preparedCoefficientContactBaseline (D.normalizedData hN) N baseline
              (fun i => x (Fin.castAdd 2 i)) ∈ S0) :
    ∃ δ ηSmall : ℝ, 0 < δ ∧ 0 < ηSmall ∧
      ((∀ v ∈ F.partition.cell cell.val, C.radius v = 0) ∨
        ∃ Rsub : ScalarPieceSubdivision
            (smallScalePositivePiece C.positiveCenterPiece
              (F.partition.definableCell cell.val) cell.property (F.prepared cell.val)
              (RegularCriticalBranch.radiusIndex n
                (signedNormalizationCount M q + (signedNormalizationCount M q + m)))
              δ ηSmall),
          ∀ j, terminalScalarPiece_reg (Rsub.piece j) ε ∨
            ∃ t : ScalarBoxState_reg A, t.piece = Rsub.piece j ∧ t.rank_reg < s.rank_reg) := by
  obtain ⟨δ, ηSmall, hδ, hηSmall, Rsub, hRsub⟩ :=
    exists_smallScalePositive_of_signed_baseline_all_reg F hsub hcoord hscalar η₀ D hN
      cell E r hr hη hη1 hδKernel hηδ hδTime hδProfile hδTime_le hn hselected hη₀
      weights roomS hweights roomK D0 hN0 hroom hbase0 hηρ hN' hmem
  exact ⟨δ, ηSmall, hδ, hηSmall, Or.inr ⟨Rsub, hRsub⟩⟩

theorem exists_smallScalePositive_prepared_response_all_reg
    (F : FullCriticalPreparation C (jointSignedNormalizedEarlier R C.center earlier))
    {ρ η₀ : ℝ} (D0 : RationalDiskData R ρ)
    (hN0 : ∀ x ∈ s.piece.region, R.numerator (clockBasePoint s.piece x) ≠ 0)
    (hroom : ∀ v ∈ C.center.base, |C.center.center v| < ρ)
    (hbase0 : C.center.base ⊆ D0.base)
    (hη₀ : 0 < η₀) (hηρ : η₀ ≤ ρ / 4)
    (cell : OpenClockCell F.partition)
    (r : Fin (max M q + 1)) (hr : r.val = n + 1)
    (hn : 0 < n) (hselected : n + 1 ≤ s.box.order)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ ηSmall : ℝ, 0 < δ ∧ 0 < ηSmall ∧
      ∃ D : ScalarPieceSubdivision
          (smallScalePositivePiece C.positiveCenterPiece
            (F.partition.definableCell cell.val) cell.property (F.prepared cell.val)
            (RegularCriticalBranch.radiusIndex n
              (signedNormalizationCount M q + (signedNormalizationCount M q + m)))
            δ ηSmall),
        ∀ j, terminalScalarPiece_reg (D.piece j) ε ∨
          ∃ t : ScalarBoxState_reg A, t.piece = D.piece j ∧ t.rank_reg < s.rank_reg := by
  classical
  let strong : ∀ c : Fin F.partition.count,
      RealComplexStrongUnits (F.prepared c).unit :=
    fun c => Classical.choice
      (Hilbert16.ScalarSubdivision.PreparedFamily.realComplexStrongUnits (F.prepared c))
  obtain ⟨δProfile, ηChoice, K, hδProfile, hδProfileε, hηChoice, hηChoicehalf,
      hK, _, hchoices⟩ :=
    F.exists_precut_outer_analytic_choices strong hε D0.radius_positive
  obtain ⟨choice, hchoiceScalar, hchoiceKernel, hchoiceContact⟩ :=
    hchoices cell.val true r
  let signed := F.signedNormalizedProjection cell.val true
  let data := scaledCoefficientCorrectionData (max M q) q r
  let weights := coefficientCorrectionStateWeight signed.argumentCount (max M q) q r
  let ordinary := ordinaryPureData signed.argumentCoefficient signed.argumentExponent
  let power := preparedExponentClockPower signed r
  let clock := preparedMixedClockPower signed r
  let contactWeights := coefficientContactStateWeight (max M q) q r
  have roomS : CoefficientScalarRoom
      (F.signedNormalizedProjection_units cell.val true (strong cell.val))
      data signed.argumentExponent ordinary weights ε δProfile := by
    simpa only [hchoiceScalar] using choice.scalar
  have roomK : CoefficientKernelRoom
      (F.signedNormalizedProjection_units cell.val true (strong cell.val))
      data (power : ℝ) (fun i => (signed.argumentExponent i : ℝ)) clock
      contactWeights choice.baselineSet ε δProfile := by
    simpa only [hchoiceKernel] using choice.kernel
  let hsub : s.piece.region ⊆ s.piece.region := Subset.rfl
  let hcoord : s.piece.coordinate = s.piece.coordinate := rfl
  let hscalar : s.piece.scalar = s.piece.scalar := rfl
  let Rrestricted := R.restrictTo hsub hcoord hscalar
  let D := (D0.restrictTo hsub hcoord hscalar).signedNear
    C.center η₀ (stateSign_sign true) hbase0 hroom hηρ
  have hNraw : ∀ x ∈ (signedNearCenterPiece s.piece C.center η₀
      (stateSign_sign true)).region,
      (R.signedNear C.center η₀ (stateSign_sign true)).numerator
        (clockBasePoint (signedNearCenterPiece s.piece C.center η₀
          (stateSign_sign true)) x) ≠ 0 := by
    intro x hx
    exact C.signedNear_numerator_ne D0 hN0 hroom η₀ (stateSign_sign true) hx.2.1
  have hN : ∀ x ∈ (signedNearCenterPiece s.piece C.center η₀
      (stateSign_sign true)).region,
      (Rrestricted.signedNear C.center η₀ (stateSign_sign true)).numerator
        (clockBasePoint (signedNearCenterPiece s.piece C.center η₀
          (stateSign_sign true)) x) ≠ 0 := by
    intro x hx
    rw [R.signedNear_restrictTo_numerator_eq_reg hsub hcoord hscalar C.center η₀
      (stateSign_sign true)]
    exact hNraw x hx
  let contactη := min choice.contactη δProfile
  have hcontactη : 0 < contactη := lt_min choice.contactη_pos hδProfile
  have hcontactη_choice : contactη ≤ choice.contactη := min_le_left _ _
  have hcontactη_one : contactη ≤ 1 := by
    calc
      contactη ≤ choice.contactη := min_le_left _ _
      _ = ηChoice := hchoiceContact
      _ ≤ 1 / 2 := hηChoicehalf
      _ ≤ 1 := by norm_num
  have hcontactη_kernel : contactη ≤ δProfile := min_le_right _ _
  have hδTime : 0 < δProfile / 2 := half_pos hδProfile
  have hδTimeProfile : δProfile / 2 ≤ δProfile := by linarith
  have hweights := signed_correction_stateWeight_eq_profile_reg F hsub hcoord hscalar η₀ D hN cell r
  have hmem := signedChoice_farChild_pureTime_baseline_reg F hsub hcoord hscalar η₀ D hN cell
    (strong cell.val) r choice (η := contactη) hcontactη hcontactη_choice
    (S0 := choice.baselineSet) rfl
  exact exists_smallScalePositive_of_signed_baseline_all_reg F hsub hcoord hscalar η₀ D hN cell
    (strong cell.val) r hr hcontactη hcontactη_one hδProfile hcontactη_kernel
    hδTime hδProfile hδTimeProfile hn hselected hη₀
    weights roomS hweights roomK D0 hN0 hroom hbase0 hηρ hNraw hmem

/-- The full preparation fixes scalar and contact rooms before displacement;
the far-child baseline family then supplies the small positive response.
Source: 09-subdivision.tex:467–493,540–583,563–571. -/
theorem exists_smallScalePositive_prepared_response_reg
    (F : FullCriticalPreparation C (jointSignedNormalizedEarlier R C.center earlier))
    {ρ η₀ : ℝ} (D0 : RationalDiskData R ρ)
    (hN0 : ∀ x ∈ s.piece.region, R.numerator (clockBasePoint s.piece x) ≠ 0)
    (hroom : ∀ v ∈ C.center.base, |C.center.center v| < ρ)
    (hbase0 : C.center.base ⊆ D0.base)
    (hη₀ : 0 < η₀) (hηρ : η₀ ≤ ρ / 4)
    (cell : OpenClockCell F.partition)
    (r : Fin (max M q + 1)) (hr : r.val = n + 1)
    (hn : 0 < n) (hselected : n + 1 ≤ s.box.order)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ ηSmall : ℝ, 0 < δ ∧ 0 < ηSmall ∧
      ((∀ v ∈ F.partition.cell cell.val, C.radius v = 0) ∨
        ∃ D : ScalarPieceSubdivision
            (smallScalePositivePiece C.positiveCenterPiece
              (F.partition.definableCell cell.val) cell.property (F.prepared cell.val)
              (RegularCriticalBranch.radiusIndex n
                (signedNormalizationCount M q + (signedNormalizationCount M q + m)))
              δ ηSmall),
          ∀ j, terminalScalarPiece_reg (D.piece j) ε ∨
            ∃ t : ScalarBoxState_reg A, t.piece = D.piece j ∧ t.rank_reg < s.rank_reg) := by
  obtain ⟨δ, ηSmall, hδ, hηSmall, D, hD⟩ :=
    exists_smallScalePositive_prepared_response_all_reg F D0 hN0 hroom hbase0 hη₀ hηρ
      cell r hr hn hselected hε
  exact ⟨δ, ηSmall, hδ, hηSmall, Or.inr ⟨D, hD⟩⟩

#print axioms signed_correction_stateWeight_eq_profile_reg
#print axioms signedChoice_farChild_pureTime_baseline_reg
#print axioms exists_smallScalePositive_of_signed_baseline_all_reg
#print axioms exists_smallScalePositive_of_signed_baseline_reg
#print axioms exists_smallScalePositive_prepared_response_all_reg
#print axioms exists_smallScalePositive_prepared_response_reg

end Hilbert16.ScalarSubdivision
