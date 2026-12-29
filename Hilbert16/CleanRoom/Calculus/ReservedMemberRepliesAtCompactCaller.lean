import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.CleanRoom.Calculus.FittedReservedMemberPay
import Hilbert16.CleanRoom.Calculus.ScheduledTrialCleanup
import Hilbert16.CleanRoom.Calculus.PreparedMemberNativeSheets
import Hilbert16.CleanRoom.Calculus.SelectedMemberTrialReserveClass
import Hilbert16.CleanRoom.Calculus.SolvedTerminalSeamMargin
import Hilbert16.CleanRoom.Calculus.FittedSelectedMemberColumnReply
import Hilbert16.CleanRoom.Calculus.PreparedMemberCarrier
/-! # The prepared old list and its carried cleanup trials -/

noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.InversePackets.DatumEstimates
open Set Metric Hilbert16.CleanRoom.JointGrowth.ReserveDraft Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth

variable {Tag T₀ : Type} {m n n₀ k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q} {b₀ : Space n₀}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {Xw : WideSquare S V.toWideChart} {L : OrdinaryImplicitLimit P} {weight : ℝ}
  {C₀ : PacketCore T₀ F n₀ b₀} {Ko : PacketCore Tag F (n + q) (Fin.append b u)}
  {frameCut : PacketRestriction S.context Ko} {old : Fin v → FrameAtom Ko}
  {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
  (law : PreparedListAnswerData (V.restrict frameCut) old g) (a : law.Answer)

/-- The selected primary sheet supplies the original old reply and the
cleanup steps, each through its admitted earlier range. The paired column
service keeps the original reserve and exact selected answer.
Source: `04-calculus.tex:42–77,223–241,494–537,839–869`. -/
theorem _root_.Hilbert16.CleanRoom.SheetGraph.exists_reservedMemberReplies_atCompactCaller_of_cleanupAtlases
    (Gx : SheetGraph Xw L weight) (cleanupOrder : ℕ) (short : law.ShortWindows) (oldMark : Gx.old = V.mark)
    (one : Xw.square.OneRoomReads) (anchors : PacketRegimeWitness C₀)
    {U rootsRoom : Set (Space n)} {order J jetsBranch broad d : ℕ} {ρ branchRadius rootRadius : ℝ}
    (branch : Xw.square.BranchTestJetsIn Gx.room Gx.wide (J + 2) U jetsBranch branchRadius)
    (orders : order + 3 ≤ J) (rootOrder : broad < J + 3) (orderLarge : m + 6 ≤ order)
    {depth : RayDepth V.chart}
    {rootReserve : ℝ} {rootReserve0 : 0 ≤ rootReserve} {rootJets : ℕ} {rootCap : Fin m → ℝ}
    (rootWord : d + 1 ≤ J + 3)
    (rootRoom : U ⊆ rootsRoom) (rootBall : ρ ≤ rootRadius)
    {C' : PacketCore Gx.graph.Lift F n b} (V' : ServedChart C')
    (slot : Gx.RoomSlot Gx.wideSheetRoom V'.chart) (powerFit : V'.power ≤ Gx.outer)
    (less : V'.power < V.power)
    (openU : IsOpen U) (inU : b ∈ U)
    {clean : Bool} (e : Fin v) (equations : Fin q → Fin v)
    (need : Fin v → PacketRequest m (n + q) k (Fin.append b u))
    {power : ℝ}
    (cleanPower : V.power < power)
    (K : CleanupMember q clean → PacketCore Tag F (n + q) (Fin.append b u))
    (atlas : ∀ i, (K i).toPacketAtlas = (i.core S (old e).core).toPacketAtlas)
    (D : ∀ i : CleanupMember q clean, PacketData (K i))
    (supply : ∀ i, RoomComplexPathSupply (K i) (D i))
    (cleanupJets : CleanupMember q clean → ℕ) (cleanupNear : CleanupMember q clean → Set (ComplexSpace (n + q)))
    (cleanupFrameLead lead : CleanupMember q clean → ℝ)
    (receipts : ∀ i, DatumReceipts (D i))
    (carried₁ : ∀ i (plan : PacketRequest m (n + q) k (Fin.append b u)) {ν : Type}
        (U : ControlledPacketTests F (Fin.append b u)
          (((D i).plan plan).working.familyAdmission ((D i).familyReserve plan)
            ((D i).familyReserve_nonnegative plan)) ν),
      ChartCarries V.chart power U → (D i).carrier.Carries U)
    (background : ∀ i : CleanupMember q clean, (K i).background = V.chart.background)
    (logarithm : ∀ i : CleanupMember q clean, (K i).logarithm = V.chart.logarithm)
    (scheduled : Option (ScheduledReplyControls (V.restrict frameCut)) := none) :
    ∃ (κ : ℝ) (curveRoom : Set (Space n)) (near' : Set (ComplexSpace n)),
      0 < κ ∧ IsOpen curveRoom ∧ b ∈ curveRoom ∧ IsOpen near' ∧ Blueprint.complexify b ∈ near' ∧
      κ = (Gx.exists_prepared_columnProbe_aroundCaller (C₁ := Gx.wideChartCore) one anchors Gx.wideSheetRoom order).choose ∧
      curveRoom = (Gx.exists_prepared_columnProbe_aroundCaller (C₁ := Gx.wideChartCore) one anchors Gx.wideSheetRoom order).choose_spec.choose ∧
      near' = (exists_preparedMemberRoomBox Gx openU inU).choose ∧
      ∀ {near : Set (ComplexSpace (n + q))} {jets : ℕ} {frameLead columnLead span : ℝ},
      ∃ demand : ℕ, demand = max rootJets (max (order + 4) (max jets (max jetsBranch (J + 2)))) ∧
      ∀ {ambient : Set (ComplexSpace (n + q))}, IsOpen ambient → Convex ℝ ambient →
        (∀ i, ambient ⊆ cleanupNear i) →
      ∀ {step oldReserve reserve padding : ℝ}, 0 ≤ step → frameLead ≤ step → columnLead ≤ step →
        ∀ (old0 : 0 ≤ oldReserve) (nonnegative : 0 ≤ reserve) (padding0 : 0 ≤ padding),
          step + oldReserve + 4 ≤ reserve → 16 + step ≤ reserve → rootReserve ≤ reserve →
          step < span → span + padding + step + 3 ≤ oldReserve →
          (∀ i, lead i ≤ step ∧ cleanupFrameLead i ≤ step) →
      ∀ (a : law.Answer), law.On a univ → law.reserve a ≤ oldReserve → ∀ (sideFloor : ℝ) {side sideColumns cut rootSide : ℝ},
        let W := (law.working a).controls
        let HighReq := W.forSweepOrder cleanupOrder
        let EarlierReq := (HighReq.raiseSideWeight sideFloor).withBackstep
          (W.backstep + oldReserve) (le_add_of_nonneg_right old0)
        ∀ (fitBack : HighReq.Refines EarlierReq),
        WindowServesRoomsAt V.chart V.mark order V.power near depth jets EarlierReq side frameLead →
        W.safeIntervalLength ≤ 1 →
        ambient ⊆ (((near ∩ W.ordinary.larger) ∩ (law.good a).sweeps.near) ∩
          ball (Blueprint.complexify (Fin.append b u)) ρ) ∩
          {z : ComplexSpace (n + q) | (fun j => (z j).re) ∈ V.chart.ordinaryDomain} →
        ∀ (native : Gx.PreparedRoomWindowSheetsAtCutWithReference Gx.wideSheetRoom W (J + 3) broad cut rootsRoom
          rootSide rootCap rootJets rootRadius 0 rootReserve rootReserve0)
        (rootAngles : ∀ j, W.maximumJoinEpsilon j ≤ rootCap j)
        (jet : ∀ i, cleanupJets i ≤ EarlierReq.jetOrder) (taylor : ∀ i, cleanupJets i ≤ EarlierReq.taylorOrder)
        (plan : CleanupMember q clean → ChildCut m k (Fin.append b u))
        (ask : CleanupMember q clean → PacketRequest m (n + q) k (Fin.append b u))
        (askWords : ∀ i (w : List (ComplexDerivativeSlot (n + q + k))), w.length ≤ d → w ∈ (ask i).derivatives)
        (enoughForDatum : ∀ i, (plan i).reserve ≤ padding)
        (side₁ : CleanupMember q clean → ℝ)
        (paid : ∀ i,
          let O := (plan i).working
          (∀ j, O.maximumJoinEpsilon j = 4 * W.maximumJoinEpsilon j) ∧
            EarlierReq.backstep ≤ (O.familyAdmission padding padding0).backstep ∧
            ambient ⊆ O.ordinary.larger ∧
            side₁ i ≤ sideFloor ∧
            WindowServesRoomsAt V.chart V.mark order power (cleanupNear i) depth (cleanupJets i) (O.familyAdmission padding padding0) (side₁ i) (cleanupFrameLead i) ∧
            TrialCleanupInput (law := law) a (i.oldIndex e equations) (i.cuts need e equations)
              (supply i) (plan i) (ask i) d (lead i) power),

      ∀ {R : PacketRequest m n k b},
        closure R.ordinary.larger ⊆
          ball (Blueprint.complexify b) κ ∩ (L.complexDomain ∩ L.complexInput ⁻¹' ambient) →
        (∀ x : Space n, Blueprint.complexify x ∈ R.ordinary.larger → x ∈ curveRoom) →
        Nonempty (AdmittedSweepOrderedColumnService law a R near order jets sideColumns columnLead 13 step reserve) →
        TrialControls Gx.graph near' W (max rootSide (max side sideColumns)) demand R →
        R.backstep = cut → R.backstep ≤ W.backstep → R.collarWindowConstant ≤ W.collarWindowConstant →
        ∀ {ι : Type} (A : ControlledPacketTests F b R ι), A.InAngularRooms → V'.carrier.Carries A →
          SheetPreparedAdmission A reserve →
          law.WithTrialControls a scheduled fun floor =>
            ∃ Y : WindowSheetService Gx.graph V (fun φ sign j => pathMark Gx.old S.context.firstBand φ sign j)
                Gx.wide.value (limitJacobian P) ρ W A (d + 1),
              ReservedMemberReplies law short Y clean e equations need floor := by
  obtain ⟨κ, curveRoom, κ0, openCurve, inCurve, radEq, curveEq, prepare⟩ :=
    Gx.exists_selected_member_trials_atCompactCaller_atTrialPower (frameCut := frameCut) (old := old) (g := g)
      (d := d) (ρ := ρ) (depth := depth) oldMark one anchors Gx.wideSheetRoom branch orders rootOrder orderLarge cleanupOrder less
  let box := (exists_preparedMemberRoomBox Gx openU inU).choose
  obtain ⟨openedBox, containsBox, fitBox⟩ := (exists_preparedMemberRoomBox Gx openU inU).choose_spec
  refine ⟨κ, curveRoom, box, κ0, openCurve, inCurve, openedBox, containsBox, radEq, curveEq, rfl, ?_⟩
  intro near jets frameLead columnLead span
  let demand := max (order + 4) (max jets (max jetsBranch (J + 2)))
  refine ⟨max rootJets demand, rfl, ?_⟩
  intro ambient opened convex cleanupBox step oldReserve reserve padding step0 stepMain stepColumns old0 nonnegative padding0
    reserveMain reserveColumns rootTime stepSpan enough time₁
  intro a onU earlierEnough sideFloor side sideColumns cut rootSide
  dsimp only
  intro fitBack service safe fitRoom native rootAngles jet taylor plan ask askWords enoughForDatum side₁ paid
  let W := (law.working a).controls
  let HighReq := W.forSweepOrder cleanupOrder
  let EarlierReq := (HighReq.raiseSideWeight sideFloor).withBackstep
    (W.backstep + oldReserve) (le_add_of_nonneg_right old0)
  intro R callerFit fitCurve columns controls cutEq time collar ι A angular carried admitted
  suffices payTrial : (∀ s, scheduled = some s →
      V.power ≤ s.power ∧ (∀ family, law.RepliesAtControls a univ family s)) →
      ∃ Y : WindowSheetService Gx.graph V (fun φ sign j => pathMark Gx.old S.context.firstBand φ sign j)
          Gx.wide.value (limitJacobian P) ρ W A (d + 1),
        ReservedMemberReplies law short Y clean e equations need (scheduled.map ScheduledReplyControls.sourcePrecision) by
    cases scheduled with
    | none => exact payTrial (fun _ impossible => nomatch impossible)
    | some s =>
      intro power paid
      exact payTrial (fun _ same => Option.some.inj same ▸ ⟨power, paid⟩)
  intro scheduledPaid
  obtain ⟨_, donor, reads, literal⟩ := admitted
  have fit : Gx.RoomBox Gx.wideSheetRoom R U :=
    fitBox R (subset_closure.trans controls.close)
  obtain ⟨family, refs⟩ := preparedMemberFamily_of_roomSlot Gx V' slot powerFit angular carried
  have sideFits := (le_max_left rootSide (max side sideColumns)).trans controls.side_le
  have rootJet := (le_max_left rootJets demand).trans controls.jets_le
  have rootTaylor := (le_max_left rootJets demand).trans controls.taylor_le
  have angle (j : Fin m) : R.maximumJoinEpsilon j ≤ rootCap j := by
    have bound := (controls.ceilings j).trans (rootAngles j)
    linarith [R.maximumJoinEpsilon_positive j]
  obtain ⟨broadRadius, C, p, _, C0, _, sheets⟩ :=
    Gx.prepared_member_sheets_of_reference Gx.wideSheetRoom rootReserve0 native donor rootTime sideFits angle
      controls.ceilings rootJet rootTaylor cutEq time rootRoom rootWord rootBall le_rfl family fit
  have mainControls : TrialControls Gx.graph box W side demand R :=
    { controls with
      side_le := (le_max_left side sideColumns).trans ((le_max_right rootSide _).trans controls.side_le)
      jets_le := (le_max_right rootJets demand).trans controls.jets_le
      taylor_le := (le_max_right rootJets demand).trans controls.taylor_le }
  have columnControls : TrialControls Gx.graph box W sideColumns demand R :=
    { controls with
      side_le := (le_max_right side sideColumns).trans ((le_max_right rootSide _).trans controls.side_le)
      jets_le := (le_max_right rootJets demand).trans controls.jets_le
      taylor_le := (le_max_right rootJets demand).trans controls.taylor_le }
  have donorPower (i : ι) : (donor.reference.test i).geometry.sidePower ≤ V'.power :=
    (donor.sidePower i).trans_le (carried.side_power i)
  have mainRoom : ambient ⊆ ((near ∩ W.ordinary.larger) ∩ ball (Blueprint.complexify (Fin.append b u)) ρ) ∩
      {z : ComplexSpace (n + q) | (fun j => (z j).re) ∈ V.chart.ordinaryDomain} := by
    intro z h
    have fit := fitRoom h
    exact ⟨⟨fit.1.1.1, fit.1.2⟩, fit.2⟩
  have columnRoom : ambient ⊆ ((near ∩ W.ordinary.larger) ∩ (law.good a).sweeps.near) ∩
      {z : ComplexSpace (n + q) | (fun j => (z j).re) ∈ V.chart.ordinaryDomain} :=
    fun _ h => ⟨(fitRoom h).1.1, (fitRoom h).2⟩
  obtain ⟨probe, probeFit, trial⟩ :=
    prepare (near := near) (jets := jets) (frameLead := frameLead) opened convex step0 stepMain old0 nonnegative reserveMain (by linarith)
      (.admitted law a short) sideFloor fitBack service mainRoom (R := R) callerFit fitCurve
  obtain ⟨Y, Z, long, H, B, floor, same, threshold, points, inProbe, begins, explicit, common, B0, atCentre, curve⟩ :=
    trial A donor.toPreparedReferenceData reads literal mainControls family fit refs donor.angular donorPower C0.le sheets
  have readLower : W.taylorOrder ≤ EarlierReq.jetOrder :=
    (le_max_right _ _).trans (le_max_right _ _)
  let fitEarlier := (W.refines_forSweepOrder cleanupOrder).trans fitBack
  have late (i : Y.Index) : (long.actual.test i).workingAnchor - W.backstep < (Z.point i).re := by
    rw [(points i).2.2]
    have ready := Y.serving.before i
    rw [same i] at ready
    exact ready
  let shortSheet := long.atLowerOrderCut fitEarlier rfl readLower late
  have clock : W.backstep + law.reserve a ≤ EarlierReq.backstep := add_le_add_right earlierEnough _
  have primary : ∃ reader : WindowFrameServing V.chart V.mark V.power W Y.trials,
      (∀ i, reader.actual.test i = Y.serving.actual.test i) ∧
      reader.actual.threshold = Y.serving.actual.threshold ∧
      match (generalizing := false) scheduled with
      | none => (Y.withTrialServing a reader).MarkedMemberReplies frameCut old g (W := law.working a)
      | some s => (Y.withTrialServing a reader).MarkedMemberRepliesAtFloor frameCut old g
          (W := law.working a) s.sourcePrecision := by
    cases scheduled with
    | none =>
      obtain ⟨reader, tests, levels, _, reply⟩ := WindowSheetService.exists_preparedTrialReplyWithin_of_higher
        a short Y long fitEarlier rfl readLower clock explicit same threshold (fun i => (points i).2.2)
      exact ⟨reader, tests, levels,
        WindowSheetService.markedMemberReplies_of_preparedReply a (Y.withTrialServing a reader) onU reply⟩
    | some s =>
      obtain ⟨power, paid⟩ := scheduledPaid s rfl
      let fitAdmission := fitEarlier.extend_readingBackstep (le_add_of_nonneg_right (law.reserve_nonnegative a)) clock
      let read := refines_replyReference (law.working a).controls (law.reserve_nonnegative a)
      have selected := long.exists_sameTrialsFromAdmission Y.serving (law.reserve_nonnegative a) fitAdmission read
        rfl readLower explicit same threshold (fun i => (points i).2.2)
      obtain ⟨family, within⟩ := ScheduledFamilyBounds.exists_contains selected.choose.angular
        selected.choose_spec.choose_spec.1.taylor
      obtain ⟨reader, tests, levels, _, reply⟩ := WindowSheetService.exists_preparedMarkedRepliesAtFloor_of_higher
        a s onU (paid family) Y long (fun i => (long.side_power i).le.trans power)
        fitEarlier rfl readLower clock explicit same threshold (fun i => (points i).2.2) within
      exact ⟨reader, tests, levels, reply⟩
  obtain ⟨reader, tests, levels, reply⟩ := primary
  let Y' := Y.withTrialServing a reader
  have primaryReply : Y'.MarkedMemberReplies frameCut old g (W := law.working a) := by
    cases scheduled with
    | none => exact reply
    | some s => exact WindowSheetService.MarkedMemberRepliesAtFloor.toMarkedReplies reply
  have steps (i : CleanupMember q clean) : Y'.CleanedWindowSteps (K i).toPacketAtlas (i.cuts need e equations) d := by
    obtain ⟨joins, back, within, sideFit, service', input⟩ := paid i
    have starts (x : Y.Index) : (long.actual.test x).geometry.commonStart =
        (Y'.serving.actual.test x).geometry.commonStart - oldReserve := by
      change _ = (reader.actual.test x).geometry.commonStart - oldReserve
      rw [tests]
      exact begins x
    exact Y'.cleanedSteps_of_trialInput a onU primaryReply (i.oldIndex e equations) (i.cuts need e equations)
      long shortSheet fitEarlier (fun _ => rfl) (fun x => (same x).symm.trans (tests x).symm)
      (threshold.symm.trans levels.symm) points starts padding0 (enoughForDatum i) service'
      (sideFit.trans (le_max_right _ _)) (fun j => (joins j).symm.le) (jet i) (taylor i) back
      explicit (LeftSlack.blockShape_of_saturated anchors.flag_saturated) floor cleanPower
      ((inProbe.trans probeFit).trans (cleanupBox i)) ((inProbe.trans probeFit).trans within)
      step0 (time₁ i).2 ((time₁ i).1.trans_lt stepSpan) (step0.trans_lt stepSpan) enough
      input (receipts i).2.2.2.2 (fun Q {_} U held => carried₁ i Q U held) (background i) (logarithm i)
      (askWords i)
  refine ⟨Y', ⟨?_, ?_, ?_, ?_⟩⟩
  · cases scheduled <;> exact reply
  · intro active
    let i : CleanupMember q clean := ⟨none, fun _ => active⟩
    exact atlas i ▸ steps i
  · intro r
    let i : CleanupMember q clean := ⟨some r, fun h => by cases h⟩
    have read : Y'.CleanedWindowSteps (S.tuple.core r).toPacketAtlas (zeroPrefixTransitions (need (equations r)).transitions) d :=
      atlas i ▸ steps i
    rwa [S.equations r] at read
  · intro erased atlasE ctx contextRoom context t request Hs Hp commonSheet commonPrior marked c K p₁ K0 prior δ width δ0
    exact Gx.exists_prepared_safe_column_read_onProbe_atTrialPower (.admitted law a short) onU anchors branch
      Gx.wideSheetRoom family fit Y' erased sheets rootOrder C0.le ⟨Hs, commonSheet, marked⟩
      donor.toPreparedReferenceData reads literal donor.angular columns columnControls step0 stepColumns
      reserveColumns safe less donorPower opened columnRoom probe probeFit orders common atCentre B0 curve
      equations atlasE contextRoom context request commonPrior K0 prior δ0 collar

end Hilbert16.CleanRoom.Series
