import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.BranchTestJets
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.LowerOrderWindowSheetService
import Hilbert16.CleanRoom.Calculus.OneRoomReads
import Hilbert16.CleanRoom.Calculus.PairedSweepService
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PreparedMemberColumnCase
import Hilbert16.CleanRoom.Calculus.PreparedMemberColumnData
import Hilbert16.CleanRoom.Calculus.PreparedReferenceData
import Hilbert16.CleanRoom.Calculus.PreparedSheetSelectionReserve
import Hilbert16.CleanRoom.Calculus.RequestSweepOrder
import Hilbert16.CleanRoom.Calculus.RoomFamily
import Hilbert16.CleanRoom.Calculus.RoomFamilySheets
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.TerminalBounds
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.TrialControls
import Hilbert16.CleanRoom.Calculus.WideSlotChart
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowSheetService
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # The primary trial at the cleanup orders

The earlier primary sheet can be served at the finite order required by its
cleanups. The old reading is restricted to the saved working orders before
its paired columns and original list are read.
Source: `04-calculus.tex:42–77,494–537,839–869,1005–1086`.
-/
set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth

variable {Tag T₀ : Type} {m n n₀ k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q} {b₀ : Space n₀}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {Xw : WideSquare S V.toWideChart} {L : OrdinaryImplicitLimit P} {weight : ℝ}
  {C₀ : PacketCore T₀ F n₀ b₀} {Ko : PacketCore Tag F (n + q) (Fin.append b u)}
  {frameCut : PacketRestriction S.context Ko} {old : Fin v → FrameAtom Ko}
  {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
  (law : ListAnswers (V.restrict frameCut) old g) (a : law.Answer)

set_option quotPrecheck false in
local notation "Working" => (law.working a).controls

variable {oldReserve : ℝ} (old0 : 0 ≤ oldReserve) (sideFloor : ℝ) (cleanupOrder : ℕ)
set_option quotPrecheck false in
local notation "High" => (Working).forSweepOrder cleanupOrder
set_option quotPrecheck false in
local notation "Earlier" => ((High).raiseSideWeight sideFloor).withBackstep
  ((Working).backstep + oldReserve) (le_add_of_nonneg_right old0)

/-- Fix the new ordinary room and required jets before choosing the
old answer. The same geometry serves its actual higher earlier trial
and the paired sweep at every reply.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:42–77,795–869`.
-/
theorem _root_.Hilbert16.CleanRoom.SheetGraph.exists_prepared_member_trials_in_class
    (Gx : SheetGraph Xw L weight) (oldMark : Gx.old = V.mark)
    (one : Xw.square.OneRoomReads) (anchors : PacketRegimeWitness C₀) (σ : Gx.SheetRoom)
    {U : Set (Space n)} {order J jets jetsBranch broad d : ℕ} {ρ branchRadius : ℝ}
    (branch : Xw.square.BranchTestJetsIn Gx.room Gx.wide (J + 2) U jetsBranch branchRadius)
    (orders : order + 3 ≤ J) (rootOrder : broad < J + 3) (orderLarge : m + 6 ≤ order)
    {near room : Set (ComplexSpace (n + q))} {depth : RayDepth V.chart}
    {frameLead columnLead step reserve radius : ℝ} {nonnegative : 0 ≤ reserve}
    (step0 : 0 ≤ step) (stepMain : frameLead ≤ step) (stepColumns : columnLead ≤ step)
    (reserveMain : step + oldReserve + 4 ≤ reserve) (reserveColumns : 16 + step ≤ reserve)
    (less : Gx.outer < V.power)
    (opened : IsOpen room) (radius0 : 0 < radius) (ballFit : ball (Blueprint.complexify (Fin.append b u)) radius ⊆ room)
    (sameRoom : ball (Blueprint.complexify (Fin.append b u)) radius ⊆ ball (Blueprint.complexify (Fin.append b u)) ρ) :
    ∃ (near' : Set (ComplexSpace n)) (demand : ℕ), IsOpen near' ∧ Blueprint.complexify b ∈ near' ∧
      demand = max (max (max jetsBranch (J + 2)) jets) (max (order + 4) (max jets (max jetsBranch (J + 2)))) ∧
      ∀ (a : law.Answer) (sideFloor : ℝ) {side sideColumns : ℝ},
        let W := (law.working a).controls
        let HighReq := W.forSweepOrder cleanupOrder
        let EarlierReq := (HighReq.raiseSideWeight sideFloor).withBackstep
          (W.backstep + oldReserve) (le_add_of_nonneg_right old0)
        ∀ fitBack : HighReq.Refines EarlierReq,
        WindowServesRoomsAt V.chart V.mark order V.power near depth jets EarlierReq side frameLead →
        W.safeIntervalLength ≤ 1 →
        room ⊆ ((near ∩ W.ordinary.larger) ∩ (law.good a).sweeps.near) ∩
          {z : ComplexSpace (n + q) | (fun j => (z j).re) ∈ V.chart.ordinaryDomain} →
      ∀ {R : PacketRequest m n k b},
        PreparedColumnService law R near order jets sideColumns columnLead 13 step reserve a →
        ∀ {ι : Type} (A : ControlledPacketTests F b R ι)
          (D : PreparedReferenceData A reserve nonnegative)
          (reads : R.Refines (R.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right nonnegative))),
          (∀ i, A.test i = (D.reference.test i).weaken reads) →
          TrialControls Gx.graph near' W (max side sideColumns) demand R →
          R.collarWindowConstant ≤ W.collarWindowConstant →
          Gx.RoomFamily σ A → Gx.RoomBox σ R U → FrameReferences Gx.wideChartCore A →
          D.reference.InAngularRooms → (∀ i, (D.reference.test i).geometry.sidePower ≤ Gx.outer) →
          ∀ {C p broadRadius : ℝ}, 0 ≤ C →
          RoomFamilySheets S σ.realDomain V.chart Gx.room Gx.wide Gx.centre Gx.old Gx.tag U A
            weight Gx.sidePower (J + 3) broad (d + 1) ρ broadRadius C p 0 →
          ∃ (Y : WindowSheetService Gx.graph V (fun φ sign j => pathMark Gx.old S.context.firstBand φ sign j)
              Gx.wide.value (limitJacobian P) ρ W A (d + 1))
            (Z : WindowFrameTrials V.chart room order (D.reference.reindex Y.member))
            (long : WindowFrameServing V.chart V.mark V.power EarlierReq Z),
            Nonempty (PreparedMemberColumnCase law Gx Y) ∧
            FloorAfterStarts long.actual ∧
            (∀ i, Y.serving.actual.test i = (long.actual.test i).weaken
              ((W.refines_forSweepOrder cleanupOrder).trans fitBack)) ∧
            Y.serving.actual.threshold = long.actual.threshold ∧
            (∀ i, Z.sign i = Y.trials.sign i ∧ Z.band i = Y.trials.band i ∧ Z.point i = Y.trials.point i) ∧
            Z.box ⊆ ball (Blueprint.complexify (Fin.append b u)) radius ∧
            (∀ i, (long.actual.test i).geometry.commonStart = (Y.serving.actual.test i).geometry.commonStart - oldReserve) ∧
            (∀ i, ExplicitRulesTo (long.actual.test i).path ((long.actual.test i).workingAnchor - (W.backstep + oldReserve))) := by
  have shape := LeftSlack.blockShape_of_saturated anchors.flag_saturated
  obtain ⟨primary, jPrimary, openPrimary, germPrimary, primaryOrder, select⟩ :=
    Gx.exists_reserved_sheetService (nonnegative := nonnegative) (M := d + 1)
      (room := room) (near := near) (depth := depth) (jets := jets) (ρ := ρ)
      oldMark σ anchors branch shape (show order ≤ J by omega) orderLarge step0 old0 reserveMain less rootOrder radius0
  obtain ⟨paired, jPaired, openPaired, germPaired, pairedOrder, prepare⟩ :=
    Gx.exists_preparedMemberColumnCase_in_class law one anchors σ (d := d) (ρ := ρ) (nonnegative := nonnegative)
      branch orders rootOrder (near := near) (jets := jets) step0 stepColumns
      reserveColumns less opened radius0 ballFit
  refine ⟨primary ∩ paired, max jPrimary jPaired, openPrimary.inter openPaired, ⟨germPrimary, germPaired⟩,
    congrArg₂ max primaryOrder pairedOrder, ?_⟩
  intro a sideFloor side sideColumns
  dsimp only
  intro fitBack service safe fitRoom
  let W := (law.working a).controls
  let HighReq := W.forSweepOrder cleanupOrder
  let EarlierReq := (HighReq.raiseSideWeight sideFloor).withBackstep
    (W.backstep + oldReserve) (le_add_of_nonneg_right old0)
  intro R serviceColumns ι A D reads literal controls collar fam fits references angular powers C p broadRadius C0 sheets
  have primaryControls : TrialControls Gx.graph primary HighReq side jPrimary R :=
    { controls with
      side_le := (le_max_left _ _).trans controls.side_le
      jets_le := (le_max_left _ _).trans controls.jets_le
      taylor_le := (le_max_left _ _).trans controls.taylor_le
      close := fun _ h => (controls.close h).1 }
  have pairedControls : TrialControls Gx.graph paired W sideColumns jPaired R :=
    { controls with
      side_le := (le_max_right _ _).trans controls.side_le
      jets_le := (le_max_right _ _).trans controls.jets_le
      taylor_le := (le_max_right _ _).trans controls.taylor_le
      close := fun _ h => (controls.close h).2 }
  have mainRoom : ball (Blueprint.complexify (Fin.append b u)) radius ⊆
      ((room ∩ near) ∩ (W.ordinary.larger ∩ ball (Blueprint.complexify (Fin.append b u)) ρ)) ∩
        {z : ComplexSpace (n + q) | (fun j => (z j).re) ∈ V.chart.ordinaryDomain} := by
    intro z h
    have inRoom := ballFit h
    have belongs := fitRoom inRoom
    exact ⟨⟨⟨inRoom, belongs.1.1.1⟩, ⟨belongs.1.1.2, sameRoom h⟩⟩, belongs.2⟩
  obtain ⟨Yhigh, Z, long, floor, family, points, inBall, starts, explicit⟩ :=
    select fitBack service stepMain mainRoom A D reads literal primaryControls fam fits angular powers C0 sheets
  have lowOrder : W.taylorOrder ≤ HighReq.jetOrder :=
    (le_max_right _ _).trans (le_max_right _ _)
  have late (i : Yhigh.Index) :
      (Yhigh.serving.actual.test i).workingAnchor - W.backstep < (Yhigh.trials.point i).re := by
    have h := Yhigh.serving.before i
    rw [(Yhigh.serving.actual.test i).geometry_backstep] at h
    exact h
  let Y := Yhigh.atLowerOrderCut (W.refines_forSweepOrder cleanupOrder) rfl lowOrder late
  obtain ⟨literalRead, threshold⟩ := Yhigh.atLowerOrderCut_literally_of_earlier long fitBack
    (fun i => congrArg (fun E => E.test i) family) (congrArg ControlledPacketTests.threshold family)
    (W.refines_forSweepOrder cleanupOrder) rfl lowOrder late
  have starts' (i : Y.Index) :
      (long.actual.test i).geometry.commonStart = (Y.serving.actual.test i).geometry.commonStart - oldReserve := by
    have same : (Y.serving.actual.test i).geometry.commonStart = (Yhigh.serving.actual.test i).geometry.commonStart := by
      rw [(Y.serving.actual.test i).geometry_backstep, (Yhigh.serving.actual.test i).geometry_backstep]
      rfl
    rw [same, starts i]
  have caseData := prepare a safe fitRoom serviceColumns A Y pairedControls collar fam fits references D reads literal angular powers C0 sheets
  exact ⟨Y, Z, long, caseData, floor, literalRead, threshold,
    fun i => ⟨(points i).1, (points i).2.1, (points i).2.2.1⟩, inBall, starts', explicit⟩

/-- The higher earlier trial and the paired-column data serve one
lower-order marked sheet at the original list answer. -/
theorem _root_.Hilbert16.CleanRoom.SheetGraph.exists_prepared_member_trials_atCleanupOrder
    (Gx : SheetGraph Xw L weight) (oldMark : Gx.old = V.mark)
    (one : Xw.square.OneRoomReads) (anchors : PacketRegimeWitness C₀) (σ : Gx.SheetRoom)
    {U : Set (Space n)} {order J jets jetsBranch broad d : ℕ} {ρ branchRadius : ℝ}
    (branch : Xw.square.BranchTestJetsIn Gx.room Gx.wide (J + 2) U jetsBranch branchRadius)
    (orders : order + 3 ≤ J) (rootOrder : broad < J + 3) (orderLarge : m + 6 ≤ order)
    {near room : Set (ComplexSpace (n + q))} {depth : RayDepth V.chart}
    {side sideColumns frameLead columnLead step reserve radius : ℝ} {nonnegative : 0 ≤ reserve}
    (fitBack : (High).Refines Earlier)
    (service : WindowServesRoomsAt V.chart V.mark order V.power near depth jets Earlier side frameLead)
    (step0 : 0 ≤ step) (stepMain : frameLead ≤ step) (stepColumns : columnLead ≤ step)
    (reserveMain : step + oldReserve + 4 ≤ reserve) (reserveColumns : 16 + step ≤ reserve)
    (safe : (Working).safeIntervalLength ≤ 1) (less : Gx.outer < V.power)
    (opened : IsOpen room) (radius0 : 0 < radius) (ballFit : ball (Blueprint.complexify (Fin.append b u)) radius ⊆ room)
    (fitRoom : room ⊆ ((near ∩ (Working).ordinary.larger) ∩ (law.good a).sweeps.near) ∩
      {z : ComplexSpace (n + q) | (fun j => (z j).re) ∈ V.chart.ordinaryDomain})
    (sameRoom : ball (Blueprint.complexify (Fin.append b u)) radius ⊆ ball (Blueprint.complexify (Fin.append b u)) ρ) :
    ∃ (near' : Set (ComplexSpace n)) (demand : ℕ), IsOpen near' ∧ Blueprint.complexify b ∈ near' ∧
      ∀ {R : PacketRequest m n k b},
        PreparedColumnService law R near order jets sideColumns columnLead 13 step reserve a →
        ∀ {ι : Type} (A : ControlledPacketTests F b R ι)
          (D : PreparedReferenceData A reserve nonnegative)
          (reads : R.Refines (R.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right nonnegative))),
          (∀ i, A.test i = (D.reference.test i).weaken reads) →
          TrialControls Gx.graph near' (Working) (max side sideColumns) demand R →
          R.backstep + reserve < (Working).backstep → R.collarWindowConstant ≤ (Working).collarWindowConstant →
          Gx.RoomFamily σ A → Gx.RoomBox σ R U → FrameReferences Gx.wideChartCore A →
          D.reference.InAngularRooms → (∀ i, (D.reference.test i).geometry.sidePower ≤ Gx.outer) →
          ∀ {C p broadRadius : ℝ}, 0 ≤ C →
          RoomFamilySheets S σ.realDomain V.chart Gx.room Gx.wide Gx.centre Gx.old Gx.tag U A
            weight Gx.sidePower (J + 3) broad (d + 1) ρ broadRadius C p 0 →
          ∃ (Y : WindowSheetService Gx.graph V (fun φ sign j => pathMark Gx.old S.context.firstBand φ sign j)
              Gx.wide.value (limitJacobian P) ρ (Working) A (d + 1))
            (Z : WindowFrameTrials V.chart room order (D.reference.reindex Y.member))
            (long : WindowFrameServing V.chart V.mark V.power Earlier Z),
            Nonempty (PreparedMemberColumnCase law Gx Y) ∧
            FloorAfterStarts long.actual ∧
            (∀ i, Y.serving.actual.test i = (long.actual.test i).weaken
              (((Working).refines_forSweepOrder cleanupOrder).trans fitBack)) ∧
            Y.serving.actual.threshold = long.actual.threshold ∧
            (∀ i, Z.sign i = Y.trials.sign i ∧ Z.band i = Y.trials.band i ∧ Z.point i = Y.trials.point i) ∧
            Z.box ⊆ ball (Blueprint.complexify (Fin.append b u)) radius ∧
            (∀ i, (long.actual.test i).geometry.commonStart = (Y.serving.actual.test i).geometry.commonStart - oldReserve) ∧
            (∀ i, ExplicitRulesTo (long.actual.test i).path ((long.actual.test i).workingAnchor - ((Working).backstep + oldReserve))) := by
  obtain ⟨selected, demand, opened', germ, _, serve⟩ :=
    Gx.exists_prepared_member_trials_in_class law old0 cleanupOrder oldMark one anchors σ
      (d := d) (ρ := ρ) (nonnegative := nonnegative) branch orders rootOrder orderLarge
      step0 stepMain stepColumns reserveMain reserveColumns less opened radius0 ballFit sameRoom
  exact ⟨selected, demand, opened', germ, fun {_} columns {_} A D read literal controls _ =>
    serve a sideFloor fitBack service safe fitRoom columns A D read literal controls⟩

#print axioms Hilbert16.CleanRoom.SheetGraph.exists_prepared_member_trials_in_class
#print axioms Hilbert16.CleanRoom.SheetGraph.exists_prepared_member_trials_atCleanupOrder

end Hilbert16.CleanRoom.Series
