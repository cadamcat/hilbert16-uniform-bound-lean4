import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.BoxRecursion
import Hilbert16.RegularSubdivision.Box.CellTerminalMembership
import Hilbert16.RegularSubdivision.Box.MixedChildStep
import Hilbert16.RegularSubdivision.Box.TerminalPieceRestriction
import Hilbert16.RegularSubdivision.BoxRegularity
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchPhysicalField
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.FullCriticalPreparations
import Hilbert16.ScalarSubdivision.PositiveCenterCellSplit
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockContinuity
import Hilbert16.ScalarSubdivision.PreparedClockSubdivision
import Hilbert16.ScalarSubdivision.PreparedOuterDomains
import Hilbert16.ScalarSubdivision.PreparedPureScales
import Hilbert16.ScalarSubdivision.PreparedSlopeData
import Hilbert16.ScalarSubdivision.RestrictedSubdivision
import Hilbert16.ScalarSubdivision.SlopeRegimeSubdivision
import Hilbert16.ScalarSubdivision.SmallScaleInnerOuter
/-! # Positive-center response on a restricted root chart -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.RegularSubdivision (RegBox regBox_of_nozero BoxStateRegular)

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalyticOn)

variable {d a n m : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {B : UniformBoxForm P} {θ : ℝ} {earlier : Fin m → Space (a + 1) → ℝ}

/-- On a positive-center subpiece with a uniform displacement window, a
small-scale response and a large-scale terminal response combine while
retaining the exact restricted parent chart.
Source: 09-subdivision.tex:467–493,540–583. -/
theorem exists_positiveCenter_subpiece_terminal_or_rank_reg
    (s : ScalarBoxState_reg A) (ε : ℝ)
    (C : RegularCriticalBranch P B n θ)
    (F : FullCriticalPreparation C earlier)
    (cell : OpenClockCell F.partition)
    {δ η : ℝ} (hδ : 0 < δ)
    (Q : ScalarIdentityPiece A)
    (hQsub : Q.region ⊆ (positiveCenterCellPiece C F cell).region)
    (hwindow : ∀ x ∈ Q.region,
      |(C.positiveCenterPiece.coordinate x).2| < η)
    (hsmall : ∃ D : ScalarPieceSubdivision
        (smallScalePositivePiece C.positiveCenterPiece
          (F.partition.definableCell cell.val) cell.property (F.prepared cell.val)
          (RegularCriticalBranch.radiusIndex n m) δ η),
      ∀ l, terminalScalarPiece_reg (D.piece l) ε ∨
        ∃ t : ScalarBoxState_reg A, t.piece = D.piece l ∧ t.rank_reg < s.rank_reg)
    (T : ScalarIdentityPiece A)
    (hlarge : ∀ x ∈ Q.region,
      δ / 2 < preparedScaleValue C.positiveCenterPiece
        (F.prepared cell.val) (RegularCriticalBranch.radiusIndex n m) x →
      x ∈ T.region)
    (G : ScalarPieceSubdivision T)
    (hG : ∀ k, RegBox (G.piece k) ε) :
    ∃ R : ScalarPieceSubdivision Q,
      ∀ j, terminalScalarPiece_reg (R.piece j) ε ∨
        ∃ t : ScalarBoxState_reg A, t.piece = R.piece j ∧ t.rank_reg < s.rank_reg := by
  let S := positiveCenterCellPiece C F cell
  let V := F.partition.definableCell cell.val
  let prep := F.prepared cell.val
  let i := RegularCriticalBranch.radiusIndex n m
  let small := smallScalePositivePiece C.positiveCenterPiece V cell.property prep i δ η
  let smallQ := intersectScalarPiece Q small
  obtain ⟨Dsmall, hDsmall⟩ := hsmall
  obtain ⟨Esmall, hEsmall⟩ := ScalarPieceSubdivision.exists_restrict_terminal_or_rank_reg
    s Dsmall hDsmall smallQ (by
      intro x hx
      exact hx.1)

  have hconst (c : ℝ) : GloballySubanalyticOn Q.region (fun _ => c) := by
    simpa using globallySubanalytic_polynomialGraphOn Q.region_definable (MvPolynomial.C c)
  have hcconst (c : ℝ) (p : Space a) : ContinuousOn (fun _ : Plane => c)
      {z : Plane | Fin.append p (planeCoordinates z) ∈ Q.region} := continuousOn_const
  have hscaleDefS : GloballySubanalyticOn S.region
      (preparedScaleValue C.positiveCenterPiece prep i) :=
    preparedScaleValue_definable C.positiveCenterPiece V cell.property prep i
  have hscaleDef : GloballySubanalyticOn Q.region
      (preparedScaleValue C.positiveCenterPiece prep i) :=
    globallySubanalyticOn_mono hscaleDefS Q.region_definable hQsub
  have hscaleContS (p : Space a) : ContinuousOn
      (fun z : Plane => preparedScaleValue C.positiveCenterPiece prep i
        (Fin.append p (planeCoordinates z)))
      {z : Plane | Fin.append p (planeCoordinates z) ∈ S.region} := by
    apply (preparedClockScale_continuous C.positiveCenterPiece V cell.property prep i p).congr
    intro z _
    simp only [preparedScaleValue, Fin.append_left]
  have hscaleCont (p : Space a) : ContinuousOn
      (fun z : Plane => preparedScaleValue C.positiveCenterPiece prep i
        (Fin.append p (planeCoordinates z)))
      {z : Plane | Fin.append p (planeCoordinates z) ∈ Q.region} :=
    (hscaleContS p).mono (fun _ hz => hQsub hz)
  let large := scalarLessPiece Q (fun _ => δ / 2)
    (preparedScaleValue C.positiveCenterPiece prep i)
    (hconst (δ / 2)) hscaleDef (hcconst (δ / 2)) hscaleCont
  let largeT := intersectScalarPiece T large
  let pieces : Fin 2 → ScalarIdentityPiece A := ![smallQ, largeT]
  have hsubset : ∀ k, (pieces k).region ⊆ Q.region := by
    intro k x hx
    fin_cases k
    · change x ∈ small.region ∧ x ∈ Q.region at hx
      exact hx.2
    · change (x ∈ Q.region ∧ δ / 2 <
        preparedScaleValue C.positiveCenterPiece prep i x) ∧ x ∈ T.region at hx
      exact hx.1.1
  have hcover : ∀ x ∈ Q.region, ∃ k : Fin 2, x ∈ (pieces k).region := by
    intro x hx
    by_cases hscale : preparedScaleValue C.positiveCenterPiece prep i x < δ
    · have hxS : x ∈ S.region := hQsub hx
      have hxCell : x ∈ preparedClockRegion C.positiveCenterPiece
          (F.partition.cell cell.val) := by
        change x ∈ preparedClockRegion C.positiveCenterPiece
          (F.partition.cell cell.val) at hxS
        exact hxS
      have hxPositive : x ∈ C.positiveCenterPiece.region := hxCell.1
      have hstatePos := positiveCenter_state_pos C hxPositive
      have hstateSmall : (C.positiveCenterPiece.coordinate x).2 < η :=
        (abs_lt.mp (hwindow x hx)).2
      have hxsmall : x ∈ small.region := by
        change x ∈ smallScalePositiveRegion C.positiveCenterPiece prep i δ η
        exact ⟨hxCell, hstatePos, hstateSmall, hscale⟩
      refine ⟨0, ?_⟩
      change x ∈ small.region ∧ x ∈ Q.region
      exact ⟨hxsmall, hx⟩
    · have hge : δ ≤ preparedScaleValue C.positiveCenterPiece prep i x :=
        le_of_not_gt hscale
      have hhalf : δ / 2 < preparedScaleValue C.positiveCenterPiece prep i x :=
        (half_lt_self hδ).trans_le hge
      refine ⟨1, ?_⟩
      change x ∈ large.region ∧ x ∈ T.region
      constructor
      · change x ∈ Q.region ∧ δ / 2 <
          preparedScaleValue C.positiveCenterPiece prep i x
        exact ⟨hx, hhalf⟩
      · exact hlarge x hx hhalf
  let R : ScalarPieceSubdivision Q := {
    count := 2
    piece := pieces
    subset := hsubset
    dense := by
      intro p z hz
      obtain ⟨k, hk⟩ := hcover _ hz
      exact mem_iUnion.mpr ⟨k, subset_closure hk⟩
  }
  have hchildren : ∀ k, ∃ E : ScalarPieceSubdivision (R.piece k), ∀ l,
      terminalScalarPiece_reg (E.piece l) ε ∨
        ∃ t : ScalarBoxState_reg A, t.piece = E.piece l ∧ t.rank_reg < s.rank_reg := by
    intro k
    fin_cases k
    · exact ⟨Esmall, hEsmall⟩
    · obtain ⟨Elarge, hElarge⟩ := exists_terminal_on_intersection_reg ε G hG (Q := large)
      exact ⟨Elarge, fun l => Or.inl (hElarge l)⟩
  exact exists_terminal_or_rank_of_mixed_children_reg s ε R hchildren

#print axioms exists_positiveCenter_subpiece_terminal_or_rank_reg

end Hilbert16.ScalarSubdivision
