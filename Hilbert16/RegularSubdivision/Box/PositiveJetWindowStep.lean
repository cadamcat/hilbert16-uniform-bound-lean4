import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.BoxRecursion
import Hilbert16.RegularSubdivision.Box.CellTerminalMembership
import Hilbert16.RegularSubdivision.Box.PositiveCenterSubpieceStep
import Hilbert16.RegularSubdivision.Box.PositiveCriticalTerminalFamilies
import Hilbert16.RegularSubdivision.Box.PositiveSignedCellWindow
import Hilbert16.RegularSubdivision.Box.PrecutOuterGeometry
import Hilbert16.RegularSubdivision.Box.SmallScalePositivePrecutResponse
import Hilbert16.RegularSubdivision.Box.TerminalPieceRestriction
import Hilbert16.RegularSubdivision.BoxRegularity
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchPhysicalField
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.CriticalNumeratorNonvanishing
import Hilbert16.ScalarSubdivision.FullCriticalPreparations
import Hilbert16.ScalarSubdivision.JointSignedCriticalPreparation
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.NormalizedSignedPreparationData
import Hilbert16.ScalarSubdivision.PositiveCenterCellSplit
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockSubdivision
import Hilbert16.ScalarSubdivision.PreparedLargeRadiusDomains
import Hilbert16.ScalarSubdivision.PreparedSlopeData
import Hilbert16.ScalarSubdivision.RationalDataDefinability
import Hilbert16.ScalarSubdivision.RationalDiskData
import Hilbert16.ScalarSubdivision.RationalRoomRestrictions
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.RestrictedSubdivision
import Hilbert16.ScalarSubdivision.SignedNearCenterPieces
import Hilbert16.ScalarSubdivision.SignedNearRationalDisks
import Hilbert16.ScalarSubdivision.SmallScaleInnerOuter
/-! # Positive jet windows above the small-chart scale -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.RegularSubdivision (RegBox regBox_of_nozero BoxStateRegular)

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn PreparedFamily)

variable {d a M q m n : ℕ} {A : PolynomialFieldFamily d a}
    {s : ScalarBoxState_reg A} {θ : ℝ}
    {C : RegularCriticalBranch s.piece s.box n θ}
    {R : RationalScalarData s.piece M q}
    {earlier : Fin m → Space (a + 1) → ℝ}

/-- A terminal-or-rank_reg subdivision of a small positive chart restricts to
the same chart cut by a narrower state window.
Source: 09-subdivision.tex:467–493,543–555. -/
theorem smallScalePositive_of_smaller_state_reg
    {N : ℕ} {V : Set (Space (a + 1))} {f : Fin N → Space (a + 1) → ℝ}
    (P : ScalarIdentityPiece A) (hV : GloballySubanalytic V)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
    (Q : PreparedFamily V f) (i : Fin N) {δ η ηWide ε : ℝ}
    (hηle : η ≤ ηWide)
    (D : ScalarPieceSubdivision (smallScalePositivePiece P hV hopen Q i δ ηWide))
    (hD : ∀ l, terminalScalarPiece_reg (D.piece l) ε ∨
      ∃ t : ScalarBoxState_reg A, t.piece = D.piece l ∧ t.rank_reg < s.rank_reg) :
    ∃ E : ScalarPieceSubdivision (smallScalePositivePiece P hV hopen Q i δ η),
      ∀ l, terminalScalarPiece_reg (E.piece l) ε ∨
        ∃ t : ScalarBoxState_reg A, t.piece = E.piece l ∧ t.rank_reg < s.rank_reg := by
  have hsub : (smallScalePositivePiece P hV hopen Q i δ η).region ⊆
      (smallScalePositivePiece P hV hopen Q i δ ηWide).region := by
    intro x hx
    change x ∈ smallScalePositiveRegion P Q i δ η at hx
    change x ∈ smallScalePositiveRegion P Q i δ ηWide
    exact ⟨hx.1, hx.2.1, lt_of_lt_of_le hx.2.2.1 hηle, hx.2.2.2⟩
  exact ScalarPieceSubdivision.exists_restrict_terminal_or_rank_reg s D hD _ hsub

/-- Scale above half the small-chart cutoff meets the large-radius terminal
piece once the centered state and the original lower jets lie under the
thresholds chosen for the smaller cutoff `δ / (2 * F.constant)`.
Source: 09-subdivision.tex:454–465,540–571. -/
theorem positive_halfScale_mem_largeTerminal_reg
    (F : FullCriticalPreparation C (jointSignedNormalizedEarlier R C.center earlier))
    {ρ η₀ : ℝ} (D0 : RationalDiskData R ρ)
    (hN0 : ∀ x ∈ s.piece.region, R.numerator (clockBasePoint s.piece x) ≠ 0)
    (hroom : ∀ v ∈ C.center.base, |C.center.center v| < ρ)
    (hbase0 : C.center.base ⊆ D0.base) (hηρ : η₀ ≤ ρ / 4)
    (hRdef : R.DefinableOn C.center.base)
    (E : ∀ c, RealComplexStrongUnits (F.prepared c).unit)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (cell : OpenClockCell F.partition) :
    ∃ η κ : ℝ, 0 < η ∧ 0 < κ ∧
      ∃ T : ScalarIdentityPiece A, ∃ G : ScalarPieceSubdivision T,
        (∀ k, RegBox (G.piece k) ε) ∧
        ∀ x, x ∈ s.piece.region →
          x ∈ preparedClockRegion C.positiveCenterPiece (F.partition.cell cell.val) →
          δ / 2 < preparedScaleValue C.positiveCenterPiece (F.prepared cell.val)
            (RegularCriticalBranch.radiusIndex n
              (signedNormalizationCount M q + (signedNormalizationCount M q + m))) x →
          |(C.positiveCenterPiece.coordinate x).2| < min η η₀ →
          (∀ j : Fin (n + 1), j ≠ 0 →
            ‖iteratedDeriv j.val (s.box.extension (fun k => x (Fin.castAdd 2 k))
              (s.piece.coordinate x).1) ((s.piece.coordinate x).2 : ℂ)‖ <
                κ * s.box.scale (fun k => x (Fin.castAdd 2 k))
                  (s.piece.coordinate x).1) →
          x ∈ T.region := by
  let hsub : s.piece.region ⊆ s.piece.region := Subset.rfl
  let hcoord : s.piece.coordinate = s.piece.coordinate := rfl
  let hscalar : s.piece.scalar = s.piece.scalar := rfl
  let δLarge := δ / (2 * F.constant)
  have hconst : 0 < F.constant := lt_of_lt_of_le zero_lt_one F.constant_ge_one
  have hδLarge : 0 < δLarge := div_pos hδ (mul_pos two_pos hconst)
  have hprod : F.constant * δLarge = δ / 2 := by
    dsimp only [δLarge]
    calc
      F.constant * (δ / (2 * F.constant)) = (F.constant * δ) / (2 * F.constant) := by
        rw [mul_div_assoc]
      _ = (F.constant * δ) / (F.constant * 2) := by rw [mul_comm 2 F.constant]
      _ = δ / 2 := by rw [mul_div_mul_left δ 2 (ne_of_gt hconst)]
  let D := (D0.restrictTo hsub hcoord hscalar).signedNear
    C.center η₀ (stateSign_sign true) hbase0 hroom hηρ
  have hbase : D.base = C.center.base :=
    RationalDiskData.signedNear_base (D0.restrictTo hsub hcoord hscalar)
      C.center η₀ (stateSign_sign true) hbase0 hroom hηρ
  let Rs := (R.restrictTo hsub hcoord hscalar).signedNear
    C.center η₀ (stateSign_sign true)
  have hR : Rs.DefinableOn D.base := by
    rw [hbase]
    exact RationalScalarData.signedNear_definable
      (R.restrictTo hsub hcoord hscalar) C.center η₀ (stateSign_sign true)
      (RationalScalarData.restrictTo_definable R hsub hcoord hscalar hRdef)
  have hNbase : ∀ v ∈ D.base, Rs.numerator v ≠ 0 := by
    intro v hv
    rw [hbase] at hv
    rw [R.signedNear_restrictTo_numerator_eq_reg hsub hcoord hscalar
      C.center η₀ (stateSign_sign true)]
    exact C.signedNear_numerator_ne D0 hN0 hroom η₀ (stateSign_sign true) hv
  have hfamily := F.positive_largeRadius_terminal_family_reg (S := s.piece)
    hsub hcoord hscalar η₀ D hbase hR hNbase E hδLarge hε
  dsimp only at hfamily
  obtain ⟨_r, η, κ, _hr, _hrρ, hη, _hηr, hκ, hcell⟩ := hfamily
  obtain ⟨T, _hregion, _hcoordinate, _hscalarT, hmem, G, hG⟩ := hcell cell
  refine ⟨η, κ, hη, hκ, T, G, hG, fun x hxS hx hhalf hstate hjets => ?_⟩
  have hscale : F.constant * δLarge < preparedScaleValue C.positiveCenterPiece
      (F.prepared cell.val) (RegularCriticalBranch.radiusIndex n
        (signedNormalizationCount M q + (signedNormalizationCount M q + m))) x := by
    rw [hprod]
    exact hhalf
  exact largeScale_signedNear_mem_terminal_reg C F cell (S := s.piece) rfl hmem x hxS hx
    hscale hstate hjets

/-- On the subdivision branch, every positive-cell subpiece inside the
state and lower-jet window splits into terminal pieces or lower-rank_reg boxes.
Source: 09-subdivision.tex:467–493,540–583. -/
theorem exists_positive_jetWindow_of_subdivision_reg
    (F : FullCriticalPreparation C (jointSignedNormalizedEarlier R C.center earlier))
    {ρ η₀ : ℝ} (D0 : RationalDiskData R ρ)
    (hN0 : ∀ x ∈ s.piece.region, R.numerator (clockBasePoint s.piece x) ≠ 0)
    (hroom : ∀ v ∈ C.center.base, |C.center.center v| < ρ)
    (hbase0 : C.center.base ⊆ D0.base) (hη₀ : 0 < η₀) (hηρ : η₀ ≤ ρ / 4)
    (hRdef : R.DefinableOn C.center.base)
    (E : ∀ c, RealComplexStrongUnits (F.prepared c).unit)
    {δ ηSmall ε : ℝ} (hδ : 0 < δ) (hηSmall : 0 < ηSmall) (hε : 0 < ε)
    (cell : OpenClockCell F.partition)
    (Dsmall : ScalarPieceSubdivision (smallScalePositivePiece C.positiveCenterPiece
      (F.partition.definableCell cell.val) cell.property (F.prepared cell.val)
      (RegularCriticalBranch.radiusIndex n
        (signedNormalizationCount M q + (signedNormalizationCount M q + m)))
      δ ηSmall))
    (hDsmall : ∀ j, terminalScalarPiece_reg (Dsmall.piece j) ε ∨
      ∃ t : ScalarBoxState_reg A, t.piece = Dsmall.piece j ∧ t.rank_reg < s.rank_reg) :
    ∃ η κ : ℝ, 0 < η ∧ η ≤ ηSmall ∧ η ≤ η₀ ∧ 0 < κ ∧
      ∀ (Q : ScalarIdentityPiece A)
        (hQsub : Q.region ⊆ (positiveCenterCellPiece C F cell).region)
        (hwindow : ∀ x ∈ Q.region, |(C.positiveCenterPiece.coordinate x).2| < η)
        (hjets : ∀ x ∈ Q.region, ∀ j : Fin (n + 1), j ≠ 0 →
          ‖iteratedDeriv j.val (s.box.extension (fun k => x (Fin.castAdd 2 k))
            (s.piece.coordinate x).1) ((s.piece.coordinate x).2 : ℂ)‖ <
              κ * s.box.scale (fun k => x (Fin.castAdd 2 k)) (s.piece.coordinate x).1),
        ∃ R : ScalarPieceSubdivision Q,
          ∀ k, terminalScalarPiece_reg (R.piece k) ε ∨
            ∃ t : ScalarBoxState_reg A, t.piece = R.piece k ∧ t.rank_reg < s.rank_reg := by
  obtain ⟨ηF, κ, hηF, hκ, T, G, hG, hpoint⟩ :=
    positive_halfScale_mem_largeTerminal_reg F D0 hN0 hroom hbase0 hηρ hRdef E hδ hε cell
  let η := min ηSmall (min ηF η₀)
  have hη : 0 < η := lt_min hηSmall (lt_min hηF hη₀)
  have hηSmallLe : η ≤ ηSmall := min_le_left _ _
  have hηBound : η ≤ min ηF η₀ := min_le_right _ _
  have hη₀le : η ≤ η₀ := hηBound.trans (min_le_right _ _)
  obtain ⟨Esmall, hEsmall⟩ := smallScalePositive_of_smaller_state_reg
    C.positiveCenterPiece (F.partition.definableCell cell.val) cell.property
    (F.prepared cell.val)
    (RegularCriticalBranch.radiusIndex n
      (signedNormalizationCount M q + (signedNormalizationCount M q + m)))
    hηSmallLe Dsmall hDsmall
  refine ⟨η, κ, hη, hηSmallLe, hη₀le, hκ, fun Q hQsub hwindow hjets => ?_⟩
  have hlarge : ∀ x ∈ Q.region,
      δ / 2 < preparedScaleValue C.positiveCenterPiece (F.prepared cell.val)
        (RegularCriticalBranch.radiusIndex n
          (signedNormalizationCount M q + (signedNormalizationCount M q + m))) x →
      x ∈ T.region := by
    intro x hx hscale
    have hxClock : x ∈ preparedClockRegion C.positiveCenterPiece
        (F.partition.cell cell.val) := hQsub hx
    have hxP : x ∈ s.piece.region := by
      have hxC : x ∈ C.positiveCenterPiece.region := hxClock.1
      simpa only [RegularCriticalBranch.positiveCenterPiece, clockBandPiece, movingCenterPiece] using
        (clockBandDomain s.piece C.center 1).subset hxC
    exact hpoint x hxP hxClock hscale (lt_of_lt_of_le (hwindow x hx) hηBound) (hjets x hx)
  exact exists_positiveCenter_subpiece_terminal_or_rank_reg s ε C F cell hδ Q hQsub hwindow
    ⟨Esmall, hEsmall⟩ T hlarge G hG

theorem exists_positive_prepared_jetWindow_terminal_or_rank_all_reg
    (F : FullCriticalPreparation C (jointSignedNormalizedEarlier R C.center earlier))
    {ρ η₀ : ℝ} (D0 : RationalDiskData R ρ)
    (hN0 : ∀ x ∈ s.piece.region, R.numerator (clockBasePoint s.piece x) ≠ 0)
    (hroom : ∀ v ∈ C.center.base, |C.center.center v| < ρ)
    (hbase0 : C.center.base ⊆ D0.base) (hη₀ : 0 < η₀) (hηρ : η₀ ≤ ρ / 4)
    (hRdef : R.DefinableOn C.center.base)
    (cell : OpenClockCell F.partition)
    (r : Fin (max M q + 1)) (hr : r.val = n + 1)
    (hn : 0 < n) (hselected : n + 1 ≤ s.box.order)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ ηSmall : ℝ, 0 < δ ∧ 0 < ηSmall ∧
      ∃ η κ : ℝ, 0 < η ∧ η ≤ ηSmall ∧ η ≤ η₀ ∧ 0 < κ ∧
        ∀ (Q : ScalarIdentityPiece A),
          Q.region ⊆ (positiveCenterCellPiece C F cell).region →
          (∀ x ∈ Q.region, |(C.positiveCenterPiece.coordinate x).2| < η) →
          (∀ x ∈ Q.region, ∀ j : Fin (n + 1), j ≠ 0 →
            ‖iteratedDeriv j.val (s.box.extension (fun k => x (Fin.castAdd 2 k))
              (s.piece.coordinate x).1) ((s.piece.coordinate x).2 : ℂ)‖ <
                κ * s.box.scale (fun k => x (Fin.castAdd 2 k))
                  (s.piece.coordinate x).1) →
          ∃ Rsub : ScalarPieceSubdivision Q,
            ∀ k, terminalScalarPiece_reg (Rsub.piece k) ε ∨
              ∃ t : ScalarBoxState_reg A, t.piece = Rsub.piece k ∧ t.rank_reg < s.rank_reg := by
  classical
  obtain ⟨δ, ηSmall, hδ, hηSmall, Dsmall, hDsmall⟩ :=
    exists_smallScalePositive_prepared_response_all_reg F D0 hN0 hroom hbase0 hη₀ hηρ
      cell r hr hn hselected hε
  let E : ∀ c, RealComplexStrongUnits (F.prepared c).unit :=
    fun c => Classical.choice
      (Hilbert16.ScalarSubdivision.PreparedFamily.realComplexStrongUnits (F.prepared c))
  obtain ⟨η, κ, hη, hηle, hη₀le, hκ, hQ⟩ :=
    exists_positive_jetWindow_of_subdivision_reg F D0 hN0 hroom hbase0 hη₀ hηρ hRdef E
      hδ hηSmall hε cell Dsmall hDsmall
  exact ⟨δ, ηSmall, hδ, hηSmall, η, κ, hη, hηle, hη₀le, hκ, hQ⟩

/-- The prepared small positive response and the large-radius terminal family
combine on a positive jet window. A cell of vanishing radius stays separate.
Source: 09-subdivision.tex:467–493,540–583,563–571. -/
theorem exists_positive_prepared_jetWindow_terminal_or_rank_reg
    (F : FullCriticalPreparation C (jointSignedNormalizedEarlier R C.center earlier))
    {ρ η₀ : ℝ} (D0 : RationalDiskData R ρ)
    (hN0 : ∀ x ∈ s.piece.region, R.numerator (clockBasePoint s.piece x) ≠ 0)
    (hroom : ∀ v ∈ C.center.base, |C.center.center v| < ρ)
    (hbase0 : C.center.base ⊆ D0.base) (hη₀ : 0 < η₀) (hηρ : η₀ ≤ ρ / 4)
    (hRdef : R.DefinableOn C.center.base)
    (cell : OpenClockCell F.partition)
    (r : Fin (max M q + 1)) (hr : r.val = n + 1)
    (hn : 0 < n) (hselected : n + 1 ≤ s.box.order)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ ηSmall : ℝ, 0 < δ ∧ 0 < ηSmall ∧
      ((∀ v ∈ F.partition.cell cell.val, C.radius v = 0) ∨
        ∃ η κ : ℝ, 0 < η ∧ η ≤ ηSmall ∧ η ≤ η₀ ∧ 0 < κ ∧
          ∀ (Q : ScalarIdentityPiece A)
            (hQsub : Q.region ⊆ (positiveCenterCellPiece C F cell).region)
            (hwindow : ∀ x ∈ Q.region, |(C.positiveCenterPiece.coordinate x).2| < η)
            (hjets : ∀ x ∈ Q.region, ∀ j : Fin (n + 1), j ≠ 0 →
              ‖iteratedDeriv j.val (s.box.extension (fun k => x (Fin.castAdd 2 k))
                (s.piece.coordinate x).1) ((s.piece.coordinate x).2 : ℂ)‖ <
                  κ * s.box.scale (fun k => x (Fin.castAdd 2 k))
                    (s.piece.coordinate x).1),
            ∃ Rsub : ScalarPieceSubdivision Q,
              ∀ k, terminalScalarPiece_reg (Rsub.piece k) ε ∨
                ∃ t : ScalarBoxState_reg A, t.piece = Rsub.piece k ∧ t.rank_reg < s.rank_reg) := by
  obtain ⟨δ, ηSmall, hδ, hηSmall, η, κ, hη, hηle, hη₀le, hκ, hQ⟩ :=
    exists_positive_prepared_jetWindow_terminal_or_rank_all_reg F D0 hN0 hroom hbase0 hη₀ hηρ
      hRdef cell r hr hn hselected hε
  exact ⟨δ, ηSmall, hδ, hηSmall, Or.inr ⟨η, κ, hη, hηle, hη₀le, hκ, hQ⟩⟩

/-- The signed-near positive cell of width `η` is one jet window for the
prepared response. Lower jets remain a hypothesis on that window.
Source: 09-subdivision.tex:403–419,467–493,540–583. -/
theorem exists_positive_signedNear_jetWindow_reg
    (F : FullCriticalPreparation C (jointSignedNormalizedEarlier R C.center earlier))
    {ρ η₀ : ℝ} (D0 : RationalDiskData R ρ)
    (hN0 : ∀ x ∈ s.piece.region, R.numerator (clockBasePoint s.piece x) ≠ 0)
    (hroom : ∀ v ∈ C.center.base, |C.center.center v| < ρ)
    (hbase0 : C.center.base ⊆ D0.base) (hη₀ : 0 < η₀) (hηρ : η₀ ≤ ρ / 4)
    (hRdef : R.DefinableOn C.center.base)
    (cell : OpenClockCell F.partition)
    (r : Fin (max M q + 1)) (hr : r.val = n + 1)
    (hn : 0 < n) (hselected : n + 1 ≤ s.box.order)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ ηSmall : ℝ, 0 < δ ∧ 0 < ηSmall ∧
      ((∀ v ∈ F.partition.cell cell.val, C.radius v = 0) ∨
        ∃ η κ : ℝ, 0 < η ∧ η ≤ ηSmall ∧ η ≤ η₀ ∧ 0 < κ ∧
          ∃ Q : ScalarIdentityPiece A,
            Q.region ⊆ (positiveCenterCellPiece C F cell).region ∧
            (∀ x ∈ Q.region, |(C.positiveCenterPiece.coordinate x).2| < η) ∧
            ((∀ x ∈ Q.region, ∀ j : Fin (n + 1), j ≠ 0 →
              ‖iteratedDeriv j.val (s.box.extension (fun k => x (Fin.castAdd 2 k))
                (s.piece.coordinate x).1) ((s.piece.coordinate x).2 : ℂ)‖ <
                  κ * s.box.scale (fun k => x (Fin.castAdd 2 k))
                    (s.piece.coordinate x).1) →
              ∃ Rsub : ScalarPieceSubdivision Q,
                ∀ k, terminalScalarPiece_reg (Rsub.piece k) ε ∨
                  ∃ t : ScalarBoxState_reg A, t.piece = Rsub.piece k ∧ t.rank_reg < s.rank_reg)) := by
  obtain ⟨δ, ηSmall, hδ, hηSmall, hbranch⟩ :=
    exists_positive_prepared_jetWindow_terminal_or_rank_reg F D0 hN0 hroom hbase0
      hη₀ hηρ hRdef cell r hr hn hselected hε
  rcases hbranch with hzero | ⟨η, κ, hη, hηle, hη₀le, hκ, hQ⟩
  · exact ⟨δ, ηSmall, hδ, hηSmall, Or.inl hzero⟩
  · let N := signedNearCenterPiece s.piece C.center η (stateSign_sign true)
    let Q := intersectScalarPiece (positiveCenterCellPiece C F cell) N
    have hpiece := positiveSignedPreparedCell_window_reg C F cell (ν := η₀) hη₀ hη hη₀le
    dsimp only at hpiece
    obtain ⟨_hL, hQsub, _hcoord, _hscalar, hstate⟩ := hpiece
    refine ⟨δ, ηSmall, hδ, hηSmall, Or.inr ⟨η, κ, hη, hηle, hη₀le, hκ, Q, hQsub, hstate, ?_⟩⟩
    intro hjets
    exact hQ Q hQsub hstate hjets

#print axioms smallScalePositive_of_smaller_state_reg
#print axioms positive_halfScale_mem_largeTerminal_reg
#print axioms exists_positive_jetWindow_of_subdivision_reg
#print axioms exists_positive_prepared_jetWindow_terminal_or_rank_reg
#print axioms exists_positive_signedNear_jetWindow_reg

end Hilbert16.ScalarSubdivision
