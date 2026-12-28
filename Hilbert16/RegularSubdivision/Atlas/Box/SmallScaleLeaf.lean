import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Atlas.Box.CriticalCells
import Hilbert16.RegularSubdivision.Atlas.Box.FirstOrder
import Hilbert16.RegularSubdivision.Atlas.Box.SmallScaleAnnuli
import Hilbert16.RegularSubdivision.Atlas.Box.SmallScaleInner
import Hilbert16.RegularSubdivision.Box.BoxRecursion
import Hilbert16.RegularSubdivision.Box.PositiveJetWindowStep
import Hilbert16.RegularSubdivision.Box.PrecutOuterGeometry
import Hilbert16.RegularSubdivision.Box.SmallScalePositivePrecutResponse
import Hilbert16.RegularSubdivision.BoxRegularity
import Hilbert16.ScalarSubdivision.ActualNormalizedCriticalPreparation
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoefficientIndexWeights
import Hilbert16.ScalarSubdivision.CoefficientRationalCorrection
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
import Hilbert16.ScalarSubdivision.Pending.PositiveCenterOuterFactor
import Hilbert16.ScalarSubdivision.Pending.PositiveCenterRadiusScale
import Hilbert16.ScalarSubdivision.PositiveCenterCellSplit
import Hilbert16.ScalarSubdivision.PrecutOuterAnalyticChoices
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockSubdivision
import Hilbert16.ScalarSubdivision.PreparedCoefficientContactInput
import Hilbert16.ScalarSubdivision.PreparedCoefficientCorrectionProfiles
import Hilbert16.ScalarSubdivision.PreparedInnerOuterCoverage
import Hilbert16.ScalarSubdivision.PreparedOuterDomains
import Hilbert16.ScalarSubdivision.PreparedPureScales
import Hilbert16.ScalarSubdivision.PreparedSlopeData
import Hilbert16.ScalarSubdivision.PreparedUnitBounds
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
/-! # Literal chart atlases on the small-scale positive charts

The small-scale positive chart of a prepared cell splits into far-child annuli
and strict inner lower-rank charts. The annuli keep the prepared clock chart of
the signed-near chart or one of its pure-time contact charts; the inner charts
keep the prepared state chart of the inner core. All of them are restrictions,
parameter-only clock changes, or state scalings by a prepared pure scale of the
positive-center chart on that cell. Source: 09-subdivision.tex:467–583,746–764.
-/

noncomputable section

namespace Hilbert16.ScalarSubdivision

section Step

open Hilbert16.RegularSubdivision (RegBox regBox_of_nozero BoxStateRegular RegAnn)
open Set Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Nested annulus subdivisions and lower-rank_reg subdivisions of the
children compose to one terminal-or-lower-rank_reg subdivision. An annulus
child is terminal. Source: 09-subdivision.tex:540–583. -/
theorem exists_terminal_or_rank_of_split_reg_atlas
    (s : ScalarBoxState_reg A) (ε : ℝ) {P : ScalarIdentityPiece A}
    (D : ScalarPieceSubdivision P)
    (h : ∀ k, (∃ E : ScalarPieceSubdivision (D.piece k), ∀ l,
        ∃ G : ScalarPieceSubdivision (E.piece l),
          ∀ i, (G.piece i).HasLiteralChartAtlas ∧ RegAnn (G.piece i) ε) ∨
      (∃ E : ScalarPieceSubdivision (D.piece k), ∀ l, (E.piece l).HasLiteralChartAtlas ∧
        ∃ t : ScalarBoxState_reg A, t.piece = E.piece l ∧ t.rank_reg < s.rank_reg)) :
    ∃ R : ScalarPieceSubdivision P, ∀ j, (R.piece j).HasLiteralChartAtlas ∧
      (terminalScalarPiece_reg (R.piece j) ε ∨
        ∃ t : ScalarBoxState_reg A, t.piece = R.piece j ∧ t.rank_reg < s.rank_reg) := by
  classical
  have hE : ∀ k, ∃ E : ScalarPieceSubdivision (D.piece k), ∀ l, (E.piece l).HasLiteralChartAtlas ∧
      (terminalScalarPiece_reg (E.piece l) ε ∨
        ∃ t : ScalarBoxState_reg A, t.piece = E.piece l ∧ t.rank_reg < s.rank_reg) := by
    intro k
    rcases h k with ⟨E, hE⟩ | ⟨E, hE⟩
    · choose G hG using hE
      obtain ⟨R, hR⟩ := E.exists_compose_reg G
      refine ⟨R, fun j => ?_⟩
      obtain ⟨l, i, hj⟩ := hR j
      rw [hj]
      exact ⟨(hG l i).1, Or.inl (Or.inr (Or.inr (hG l i).2))⟩
    · exact ⟨E, fun l => ⟨(hE l).1, Or.inr (hE l).2⟩⟩
  choose E hE using hE
  obtain ⟨R, hR⟩ := D.exists_compose_reg E
  refine ⟨R, fun j => ?_⟩
  obtain ⟨k, l, hj⟩ := hR j
  rw [hj]
  exact hE k l


end Step

section Annuli

open Hilbert16.RegularSubdivision (RegBox regBox_of_nozero BoxStateRegular RegAnn)
open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalyticOn parameterBase)

variable {d a M q m n : ℕ} {A : PolynomialFieldFamily d a}
    {s : ScalarBoxState_reg A} {Q : ScalarIdentityPiece A}
    {θ : ℝ} {C : RegularCriticalBranch s.piece s.box n θ}
    {R : RationalScalarData s.piece M q} {earlier : Fin m → Space (a + 1) → ℝ}

variable (F : FullCriticalPreparation C (jointSignedNormalizedEarlier R C.center earlier))
    (hsub : Q.region ⊆ s.piece.region) (hcoord : Q.coordinate = s.piece.coordinate)
    (hscalar : Q.scalar = s.piece.scalar) (η₀ : ℝ) {ρ₀ : ℝ}
    (D : RationalDiskData ((R.restrictTo hsub hcoord hscalar).signedNear C.center η₀
      (stateSign_sign true)) ρ₀)
    (hN : ∀ x ∈ (signedNearCenterPiece Q C.center η₀ (stateSign_sign true)).region,
      ((R.restrictTo hsub hcoord hscalar).signedNear C.center η₀ (stateSign_sign true)).numerator
        (clockBasePoint (signedNearCenterPiece Q C.center η₀ (stateSign_sign true)) x) ≠ 0)

/-- The small positive chart splits into far-child annuli and a strict
inner rank_reg drop, unless the cell radius vanishes. One threshold `H`
serves both outer factors. The scale cutoff is the rank_reg response's own
cutoff, and the state cutoff lies under both annulus cutoffs.
Source: 09-subdivision.tex:467–493,540–583. -/
theorem smallScalePositive_annulus_or_rank_all_reg_atlas
    (cell : OpenClockCell F.partition)
    (E : RealComplexStrongUnits (F.prepared cell.val).unit)
    (r : Fin (max M q + 1)) (hr : r.val = n + 1)
    {η δKernel δTime δProfile : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hδKernel : 0 < δKernel) (hηδ : η ≤ δKernel)
    (hδTime : 0 < δTime) (hδProfile : 0 < δProfile)
    (hδTime_le : δTime ≤ δProfile) (hQP : Q = s.piece)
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
        (clockBasePoint (signedNearCenterPiece s.piece C.center η₀ (stateSign_sign true)) x) ≠ 0)
    (hsat : s.piece.HasLiteralChartAtlas) :
    let L := signedNearCenterPiece Q C.center η₀ (stateSign_sign true)
    let N := F.actualSignedNormalizedProjection hsub hcoord hscalar η₀ true D hN cell.val
    let T := preparedClockPiece L (F.partition.definableCell cell.val) cell.property N
    (∀ (H δScale ηSmall : ℝ),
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
            (fun i => x (Fin.castAdd 2 i)) ∈ S0) →
    ∃ δ ηSmall : ℝ, 0 < δ ∧ 0 < ηSmall ∧
      ∃ R : ScalarPieceSubdivision (smallScalePositivePiece C.positiveCenterPiece
        (F.partition.definableCell cell.val) cell.property (F.prepared cell.val)
        (RegularCriticalBranch.radiusIndex n
          (signedNormalizationCount M q + (signedNormalizationCount M q + m))) δ ηSmall),
        ∀ j, (R.piece j).HasLiteralChartAtlas ∧ (terminalScalarPiece_reg (R.piece j) ε ∨
          ∃ t : ScalarBoxState_reg A, t.piece = R.piece j ∧ t.rank_reg < s.rank_reg) := by
  intro L N T hmem
  have hann := far_child_contact_family_annuli_reg_atlas F hsub hcoord hscalar η₀ D hN
    cell E r hr hn hη hη1 hδKernel hηδ hδTime hδProfile hδTime_le hQP
    weights roomS hweights roomK D0 hN0 hroom hbase0 hηρ hN'
  dsimp only at hann
  obtain ⟨α, δCut, α₀, δ₀, hα, hδCut, hα₀, hδ₀, huse⟩ := hann
    (chartAtlasOver_preparedClock _ _ _ _ _
      (signedNear_chartAtlasOver_positiveCenterCell C F cell hsat η₀ Q hcoord))
  obtain ⟨Hα, hHα, hfacα⟩ := exists_positive_center_outer_factor C F hα
  obtain ⟨H₀, hH₀, hfac₀⟩ := exists_positive_center_outer_factor C F hα₀
  let H := max Hα H₀
  have hHone : 1 < H := lt_of_lt_of_le hHα (le_max_left Hα H₀)
  have hHpos : 0 < H := lt_trans zero_lt_one hHone
  have hhalfα : 0 ≤ α / 2 := div_nonneg hα.le two_pos.le
  have hhalf₀ : 0 ≤ α₀ / 2 := div_nonneg hα₀.le two_pos.le
  have hfacP : F.constant ≤ (α / 2) * H :=
    le_trans hfacα (mul_le_mul_of_nonneg_left (le_max_left Hα H₀) hhalfα)
  have hfac0 : F.constant ≤ (α₀ / 2) * H :=
    le_trans hfac₀ (mul_le_mul_of_nonneg_left (le_max_right Hα H₀) hhalf₀)
  obtain ⟨δ, hδ, hfamily⟩ := smallScaleStrictInner_rank_response_reg_atlas F hn hselected hHpos hsat
  let ηSmall := min δCut (min δ₀ η₀)
  have hηpos : 0 < ηSmall := lt_min hδCut (lt_min hδ₀ hη₀)
  have hcutP : ηSmall ≤ δCut := min_le_left _ _
  have hcut0 : ηSmall ≤ δ₀ := (min_le_right δCut (min δ₀ η₀)).trans (min_le_left δ₀ η₀)
  have hηle : ηSmall ≤ η₀ := (min_le_right δCut (min δ₀ η₀)).trans (min_le_right δ₀ η₀)
  let iR := RegularCriticalBranch.radiusIndex n
    (signedNormalizationCount M q + (signedNormalizationCount M q + m))
  have hnonneg : ∀ x ∈ preparedClockRegion C.positiveCenterPiece (F.partition.cell cell.val),
      0 ≤ preparedScaleValue C.positiveCenterPiece (F.prepared cell.val) iR x :=
    fun x hx => (positiveCenter_prepared_radius_scale C F cell hx).1
  have hdiv := huse H δ ηSmall hfacP hfac0 hcutP hcut0 hηle (hmem H δ ηSmall)
  obtain ⟨Esub, hE⟩ := hdiv
  have houter : ∃ E : ScalarPieceSubdivision (smallScaleOuterPiece C.positiveCenterPiece
      (F.partition.definableCell cell.val) cell.property (F.prepared cell.val)
      iR (H := H) δ ηSmall), ∀ l,
      ∃ G : ScalarPieceSubdivision (E.piece l),
        ∀ i, (G.piece i).HasLiteralChartAtlas ∧ RegAnn (G.piece i) ε := ⟨Esub, hE⟩
  rcases hfamily cell with hzero | ⟨hne, hinner⟩
  · let Psmall := smallScalePositivePiece C.positiveCenterPiece
      (F.partition.definableCell cell.val) cell.property (F.prepared cell.val) iR δ ηSmall
    let O := smallScaleOuterPiece C.positiveCenterPiece
      (F.partition.definableCell cell.val) cell.property (F.prepared cell.val)
      iR (H := H) δ ηSmall
    have hsubO : Psmall.region ⊆ O.region := by
      intro x hx
      refine ⟨hx, ?_⟩
      let qv := clockBasePoint C.positiveCenterPiece x
      have hqv : qv ∈ F.partition.cell cell.val := hx.1.2
      have hs : PreparedFamily.pureRepresentative (F.prepared cell.val) iR qv =
          preparedScaleValue C.positiveCenterPiece (F.prepared cell.val) iR x := by
        rw [PreparedFamily.pureRepresentative_eq_clockScale
          (F.prepared cell.val) _ hqv]
        simp only [qv, preparedScaleValue, clockBasePoint_eq, Fin.init_snoc, Fin.snoc_last]
      have hlb := (F.radius_bounds cell.val qv hqv).1
      rw [hs, hzero qv hqv] at hlb
      have hconst : 0 < F.constant⁻¹ :=
        inv_pos.mpr (lt_of_lt_of_le zero_lt_one F.constant_ge_one)
      have hle0 : preparedScaleValue C.positiveCenterPiece (F.prepared cell.val) iR x ≤ 0 :=
        nonpos_of_mul_nonpos_right hlb hconst
      have hzeroScale : preparedScaleValue C.positiveCenterPiece (F.prepared cell.val) iR x = 0 :=
        le_antisymm hle0 (hnonneg x hx.1)
      exact prepared_outer_of_zero_scale (F.prepared cell.val) iR hx.1 hx.2.1 hx.2.2.1 hzeroScale
    let Dzero : ScalarPieceSubdivision Psmall :=
      { count := 1
        piece := fun _ => O
        subset := fun _ _ hx => hx.1
        dense := fun p z hz => mem_iUnion.mpr ⟨0, subset_closure (hsubO hz)⟩ }
    obtain ⟨R, hR⟩ := exists_terminal_or_rank_of_split_reg_atlas s ε Dzero (fun _ => Or.inl houter)
    exact ⟨δ, ηSmall, hδ, hηpos, R, hR⟩
  · let Dsplit := smallScaleStrictInnerOuterSubdivision C.positiveCenterPiece
      (F.partition.definableCell cell.val) cell.property (F.prepared cell.val)
      iR hne H δ ηSmall hnonneg
    have hcount : Dsplit.count = 2 := by
      dsimp only [Dsplit]
      rfl
    have hsplit2 : ∀ j : Fin 2, (∃ E : ScalarPieceSubdivision
          (Dsplit.piece (Fin.cast hcount.symm j)), ∀ l,
          ∃ G : ScalarPieceSubdivision (E.piece l),
            ∀ i, (G.piece i).HasLiteralChartAtlas ∧ RegAnn (G.piece i) ε) ∨
        (∃ E : ScalarPieceSubdivision (Dsplit.piece (Fin.cast hcount.symm j)), ∀ l,
          (E.piece l).HasLiteralChartAtlas ∧
            ∃ t : ScalarBoxState_reg A, t.piece = E.piece l ∧ t.rank_reg < s.rank_reg) := by
      intro j
      fin_cases j
      · dsimp only [Dsplit]
        exact Or.inl houter
      · dsimp only [Dsplit]
        exact Or.inr (hinner ηSmall)
    have hsplit : ∀ k, (∃ E : ScalarPieceSubdivision (Dsplit.piece k), ∀ l,
          ∃ G : ScalarPieceSubdivision (E.piece l),
            ∀ i, (G.piece i).HasLiteralChartAtlas ∧ RegAnn (G.piece i) ε) ∨
        (∃ E : ScalarPieceSubdivision (Dsplit.piece k), ∀ l,
          (E.piece l).HasLiteralChartAtlas ∧
            ∃ t : ScalarBoxState_reg A, t.piece = E.piece l ∧ t.rank_reg < s.rank_reg) := by
      intro k
      have hk : k = Fin.cast hcount.symm (Fin.cast hcount k) := by
        symm
        rw [Fin.cast_cast, Fin.cast_eq_self]
      rw [hk]
      exact hsplit2 (Fin.cast hcount k)
    obtain ⟨R, hR⟩ := exists_terminal_or_rank_of_split_reg_atlas s ε Dsplit hsplit
    exact ⟨δ, ηSmall, hδ, hηpos, R, hR⟩


end Annuli

section Response

open Set Hilbert16.Blueprint

variable {d a M q m n : ℕ} {A : PolynomialFieldFamily d a}
    {s : ScalarBoxState_reg A} {θ : ℝ}
    {C : RegularCriticalBranch s.piece s.box n θ}
    {R : RationalScalarData s.piece M q}
    {earlier : Fin m → Space (a + 1) → ℝ}

theorem exists_smallScalePositive_of_signed_baseline_all_reg_atlas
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
    (hsat : s.piece.HasLiteralChartAtlas)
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
        ∀ j, (Rsub.piece j).HasLiteralChartAtlas ∧ (terminalScalarPiece_reg (Rsub.piece j) ε ∨
          ∃ t : ScalarBoxState_reg A, t.piece = Rsub.piece j ∧ t.rank_reg < s.rank_reg) := by
  have happ := smallScalePositive_annulus_or_rank_all_reg_atlas (Q := s.piece) F hsub hcoord hscalar η₀ D hN
    cell E r hr hη hη1 hδKernel hηδ hδTime hδProfile hδTime_le rfl hn hselected hη₀
    weights roomS hweights roomK D0 hN0 hroom hbase0 hηρ hN' hsat
  dsimp only at happ
  exact happ hmem


/-- The small-scale positive response with literal chart atlases.
Source: 09-subdivision.tex:467–583,746–764. -/
theorem exists_smallScalePositive_prepared_response_all_reg_atlas
    (F : FullCriticalPreparation C (jointSignedNormalizedEarlier R C.center earlier))
    {ρ η₀ : ℝ} (D0 : RationalDiskData R ρ)
    (hN0 : ∀ x ∈ s.piece.region, R.numerator (clockBasePoint s.piece x) ≠ 0)
    (hroom : ∀ v ∈ C.center.base, |C.center.center v| < ρ)
    (hbase0 : C.center.base ⊆ D0.base)
    (hη₀ : 0 < η₀) (hηρ : η₀ ≤ ρ / 4)
    (cell : OpenClockCell F.partition)
    (r : Fin (max M q + 1)) (hr : r.val = n + 1)
    (hn : 0 < n) (hselected : n + 1 ≤ s.box.order)
    {ε : ℝ} (hε : 0 < ε) (hsat : s.piece.HasLiteralChartAtlas) :
    ∃ δ ηSmall : ℝ, 0 < δ ∧ 0 < ηSmall ∧
      ∃ D : ScalarPieceSubdivision
          (smallScalePositivePiece C.positiveCenterPiece
            (F.partition.definableCell cell.val) cell.property (F.prepared cell.val)
            (RegularCriticalBranch.radiusIndex n
              (signedNormalizationCount M q + (signedNormalizationCount M q + m)))
            δ ηSmall),
        ∀ j, (D.piece j).HasLiteralChartAtlas ∧ (terminalScalarPiece_reg (D.piece j) ε ∨
          ∃ t : ScalarBoxState_reg A, t.piece = D.piece j ∧ t.rank_reg < s.rank_reg) := by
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
  exact exists_smallScalePositive_of_signed_baseline_all_reg_atlas F hsub hcoord hscalar η₀ D hN cell
    (strong cell.val) r hr hcontactη hcontactη_one hδProfile hcontactη_kernel
    hδTime hδProfile hδTimeProfile hn hselected hη₀
    weights roomS hweights roomK D0 hN0 hroom hbase0 hηρ hNraw hsat hmem


end Response

end Hilbert16.ScalarSubdivision
