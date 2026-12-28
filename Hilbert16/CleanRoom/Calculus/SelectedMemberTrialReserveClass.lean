import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.BranchReads
import Hilbert16.CleanRoom.Calculus.BranchTestJets
import Hilbert16.CleanRoom.Calculus.ComparisonInterpolation
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.LowerOrderWindowSheetService
import Hilbert16.CleanRoom.Calculus.OneRoomReads
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PreparedColumnCurve
import Hilbert16.CleanRoom.Calculus.PreparedColumnRoom
import Hilbert16.CleanRoom.Calculus.PreparedMemberTrialReserveClass
import Hilbert16.CleanRoom.Calculus.PreparedReferenceData
import Hilbert16.CleanRoom.Calculus.RequestSweepOrder
import Hilbert16.CleanRoom.Calculus.RoomFamily
import Hilbert16.CleanRoom.Calculus.RoomFamilySheets
import Hilbert16.CleanRoom.Calculus.SelectedColumnAnswer
import Hilbert16.CleanRoom.Calculus.SelectedMemberColumnData
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.Targets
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
/-! # The sheet and paired trials of a selected old answer -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

section Paired

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth
open Set Metric
open scoped ContDiff

variable {Tag T₀ : Type} {m n n₀ k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q} {b₀ : Space n₀}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {Xw : WideSquare S V.toWideChart} {L : OrdinaryImplicitLimit P} {weight : ℝ}
  {C₀ : PacketCore T₀ F n₀ b₀} {Ko : PacketCore Tag F (n + q) (Fin.append b u)}
  {frameCut : PacketRestriction S.context Ko} {old : Fin v → FrameAtom Ko}
  {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}

/-- Fix the target room and derivative order before selecting the old
answer and its side weight. Each answer with the stated old-room and
sweep-room fits uses the same limiting graph preimage and real curve room.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:42–77,101–127,795–869`.
-/
theorem _root_.Hilbert16.CleanRoom.SheetGraph.exists_selectedMemberColumnCase_atLimitPreimage
    (Gx : SheetGraph Xw L weight)
    (one : Xw.square.OneRoomReads) (anchors : PacketRegimeWitness C₀) (σ : Gx.SheetRoom)
    {U : Set (Space n)} {order J jets jetsBranch broad d : ℕ} {ρ branchRadius : ℝ}
    (branch : Xw.square.BranchTestJetsIn Gx.room Gx.wide (J + 2) U jetsBranch branchRadius)
    (orders : order + 3 ≤ J) (rootOrder : broad < J + 3)
    {near room : Set (ComplexSpace (n + q))} {radius : ℝ}
    (less : Gx.outer < V.power)
    (opened : IsOpen room) (radius0 : 0 < radius)
    (ballFit : ball (Blueprint.complexify (Fin.append b u)) radius ⊆ room) :
    ∃ (κ : ℝ) (curveRoom : Set (Space n)) (demand : ℕ),
      0 < κ ∧ IsOpen curveRoom ∧ b ∈ curveRoom ∧
      let near' := (ball (Blueprint.complexify b) κ ∩
        (L.complexDomain ∩ L.complexInput ⁻¹' ball (Blueprint.complexify (Fin.append b u)) (radius / 3))) ∩
        {z : ComplexSpace n | (fun j => (z j).re) ∈ curveRoom}
      IsOpen near' ∧ Blueprint.complexify b ∈ near' ∧
      demand = max (order + 4) (max jets (max jetsBranch (J + 2))) ∧
      ∀ {lead step reserve : ℝ}, 0 ≤ step → lead ≤ step →
        ∀ {nonnegative : 0 ≤ reserve}, 16 + step ≤ reserve →
      ∀ (a : SelectedColumnAnswer (V.restrict frameCut) old g) {side : ℝ}, a.working.controls.safeIntervalLength ≤ 1 →
        room ⊆ ((near ∩ a.working.controls.ordinary.larger) ∩ a.good.sweeps.near) ∩
      {z : ComplexSpace (n + q) | (fun j => (z j).re) ∈ V.chart.ordinaryDomain} →
      ∀ {R : PacketRequest m n k b},
        a.columnService R near order jets side lead 13 step reserve →
        ∀ {ι : Type} (A : ControlledPacketTests F b R ι)
        (Y : WindowSheetService Gx.graph V (fun φ sign j => pathMark Gx.old S.context.firstBand φ sign j)
          Gx.wide.value (limitJacobian P) ρ a.working.controls A (d + 1)),
        TrialControls Gx.graph near' a.working.controls side demand R →
        R.collarWindowConstant ≤ a.working.controls.collarWindowConstant →
        Gx.RoomFamily σ A → Gx.RoomBox σ R U → FrameReferences Gx.wideChartCore A →
        ∀ (D : PreparedReferenceData A reserve nonnegative)
          (restriction : R.Refines (R.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right nonnegative))),
          (∀ i, A.test i = (D.reference.test i).weaken restriction) → D.reference.InAngularRooms →
          (∀ i, (D.reference.test i).geometry.sidePower ≤ Gx.outer) →
          ∀ {sheetRadius broadRadius C p : ℝ}, 0 ≤ C →
          RoomFamilySheets S σ.realDomain V.chart Gx.room Gx.wide Gx.centre Gx.old Gx.tag U A
            weight Gx.sidePower (J + 3) broad (d + 1) sheetRadius broadRadius C p 0 →
          Nonempty (SelectedMemberColumnCase a Gx Y) := by
  obtain ⟨κ, curveRoom, κ0, openCurve, inCurve, openNear, germ, geometry⟩ :=
    Gx.exists_prepared_column_geometry_atLimitPreimage (C₁ := Gx.wideChartCore) one anchors σ order radius0
  let demand := max (order + 4) (max jets (max jetsBranch (J + 2)))
  refine ⟨κ, curveRoom, demand, κ0, openCurve, inCurve, openNear, germ, rfl, ?_⟩
  intro lead step reserve step0 stepLead nonnegative reserveFits
  intro a side safe fitRoom R service ι A Y controls collar fam roomBox refs D restriction literal angular powers sheetRadius broadRadius C p C0 sheets
  have shape := LeftSlack.blockShape_of_saturated anchors.flag_saturated
  have paths (i : ι) : (D.reference.test i).path = (A.test i).path := by
    rw [literal i]
    rfl
  have enough : 4 ≤ reserve := by linarith
  obtain ⟨gate, curveBound, common, curveBound0, centre, curve⟩ :=
    geometry A fam roomBox controls.close ((le_max_left _ _).trans controls.jets_le)
      refs enough D paths shape
  obtain ⟨columnGate, columnCommon, columnRead⟩ :=
    Gx.exists_prepared_wide_column_background σ fam roomBox enough D paths shape
  refine ⟨{
    σ := σ
    U := U
    family := fam
    fit := roomBox
    J := J
    branchJets := jetsBranch
    branchRadius := branchRadius
    branch := branch
    branchJet := (le_max_of_le_right (le_max_of_le_right le_rfl)).trans controls.jets_le
    branchTaylorOrder := (le_max_of_le_right (le_max_of_le_right le_rfl)).trans controls.taylor_le
    broad := broad
    broadRadius := broadRadius
    rootBound := C
    rootPower := p
    sheetRadius := sheetRadius
    rootOrder := rootOrder
    rootBound0 := C0
    sheets := sheets
    reserve := reserve
    nonnegative := nonnegative
    donor := D
    restriction := restriction
    literal := literal
    angular := angular
    powers := powers
    less := less
    order := order
    jets := jets
    side := side
    lead := lead
    near := near
    trialRoom := room
    service := service
    sideWeight := controls.side_le
    joins := controls.ceilings
    jet := (le_max_of_le_right (le_max_left _ _)).trans controls.jets_le
    taylor := (le_max_of_le_right (le_max_left _ _)).trans controls.taylor_le
    span := 13
    step := step
    span0 := by norm_num
    step0 := step0
    stepLead := stepLead
    reserveFits := by linarith
    spanFits := by linarith
    opened := opened
    ordinary := fun _ h => (fitRoom h).2
    serviceRoom := fun _ h => (fitRoom h).1.1.1
    oldRoom := fun _ h => (fitRoom h).1.1.2
    sweepRoom := fun _ h => (fitRoom h).1.2
    radius := radius
    radius0 := radius0
    ballFit := ballFit
    orders := orders
    gate := gate
    common := common
    curveBound := curveBound
    curveBound0 := curveBound0
    readRoom := centre
    curve := curve
    columnData := ⟨columnGate, columnCommon, fun i v u hv hu ready close =>
      ⟨rfl, columnRead i v u hv hu ready close⟩⟩
    windowConstant := collar }⟩

/-- Fix the target room and derivative order before selecting the old
answer and its side weight. Each answer with the stated old-room and
sweep-room fits uses the same paired geometry.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:42–77,101–127,795–869`.
-/
theorem _root_.Hilbert16.CleanRoom.SheetGraph.exists_selectedMemberColumnCase_afterRoom
    (Gx : SheetGraph Xw L weight)
    (one : Xw.square.OneRoomReads) (anchors : PacketRegimeWitness C₀) (σ : Gx.SheetRoom)
    {U : Set (Space n)} {order J jets jetsBranch broad d : ℕ} {ρ branchRadius : ℝ}
    (branch : Xw.square.BranchTestJetsIn Gx.room Gx.wide (J + 2) U jetsBranch branchRadius)
    (orders : order + 3 ≤ J) (rootOrder : broad < J + 3)
    {near room : Set (ComplexSpace (n + q))} {radius : ℝ}
    (less : Gx.outer < V.power)
    (opened : IsOpen room) (radius0 : 0 < radius)
    (ballFit : ball (Blueprint.complexify (Fin.append b u)) radius ⊆ room) :
    ∃ (near' : Set (ComplexSpace n)) (demand : ℕ), IsOpen near' ∧ Blueprint.complexify b ∈ near' ∧
      demand = max (order + 4) (max jets (max jetsBranch (J + 2))) ∧
      ∀ {lead step reserve : ℝ}, 0 ≤ step → lead ≤ step →
        ∀ {nonnegative : 0 ≤ reserve}, 16 + step ≤ reserve →
      ∀ (a : SelectedColumnAnswer (V.restrict frameCut) old g) {side : ℝ}, a.working.controls.safeIntervalLength ≤ 1 →
        room ⊆ ((near ∩ a.working.controls.ordinary.larger) ∩ a.good.sweeps.near) ∩
      {z : ComplexSpace (n + q) | (fun j => (z j).re) ∈ V.chart.ordinaryDomain} →
      ∀ {R : PacketRequest m n k b},
        a.columnService R near order jets side lead 13 step reserve →
        ∀ {ι : Type} (A : ControlledPacketTests F b R ι)
        (Y : WindowSheetService Gx.graph V (fun φ sign j => pathMark Gx.old S.context.firstBand φ sign j)
          Gx.wide.value (limitJacobian P) ρ a.working.controls A (d + 1)),
        TrialControls Gx.graph near' a.working.controls side demand R →
        R.collarWindowConstant ≤ a.working.controls.collarWindowConstant →
        Gx.RoomFamily σ A → Gx.RoomBox σ R U → FrameReferences Gx.wideChartCore A →
        ∀ (D : PreparedReferenceData A reserve nonnegative)
          (restriction : R.Refines (R.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right nonnegative))),
          (∀ i, A.test i = (D.reference.test i).weaken restriction) → D.reference.InAngularRooms →
          (∀ i, (D.reference.test i).geometry.sidePower ≤ Gx.outer) →
          ∀ {sheetRadius broadRadius C p : ℝ}, 0 ≤ C →
          RoomFamilySheets S σ.realDomain V.chart Gx.room Gx.wide Gx.centre Gx.old Gx.tag U A
            weight Gx.sidePower (J + 3) broad (d + 1) sheetRadius broadRadius C p 0 →
          Nonempty (SelectedMemberColumnCase a Gx Y) := by
  obtain ⟨κ, curveRoom, demand, _, _, _, opened, germ, fixed, serve⟩ :=
    Gx.exists_selectedMemberColumnCase_atLimitPreimage (frameCut := frameCut) (old := old) (g := g)
      (d := d) (ρ := ρ) one anchors σ branch orders rootOrder (near := near) (jets := jets)
      less opened radius0 ballFit
  exact ⟨_, demand, opened, germ, fixed, serve⟩

#print axioms Hilbert16.CleanRoom.SheetGraph.exists_selectedMemberColumnCase_atLimitPreimage

/-- The selected higher primary trial and the paired column geometry use
one probe around the compact caller. The primary trial has literal
readings at the earlier, higher-order and original working cuts.
Source: `03-separation.tex:91–112,142–172`;
`04-calculus.tex:42–77,101–127,795–869`. -/
theorem _root_.Hilbert16.CleanRoom.SheetGraph.exists_selected_member_trials_atCompactCaller_atTrialPower
    (Gx : SheetGraph Xw L weight) (oldMark : Gx.old = V.mark)
    (one : Xw.square.OneRoomReads) (anchors : PacketRegimeWitness C₀) (σ : Gx.SheetRoom)
    {U : Set (Space n)} {order J jetsBranch broad d : ℕ} {ρ branchRadius : ℝ}
    (branch : Xw.square.BranchTestJetsIn Gx.room Gx.wide (J + 2) U jetsBranch branchRadius)
    (orders : order + 3 ≤ J) (rootOrder : broad < J + 3) (orderLarge : m + 6 ≤ order)
    {depth : RayDepth V.chart}
    (cleanupOrder : ℕ) {trialPower : ℝ} (less : trialPower < V.power) :
    ∃ (κ : ℝ) (curveRoom : Set (Space n)), 0 < κ ∧ IsOpen curveRoom ∧ b ∈ curveRoom ∧
      κ = (Gx.exists_prepared_columnProbe_aroundCaller (C₁ := Gx.wideChartCore) one anchors σ order).choose ∧
      curveRoom = (Gx.exists_prepared_columnProbe_aroundCaller (C₁ := Gx.wideChartCore) one anchors σ order).choose_spec.choose ∧
      ∀ {near : Set (ComplexSpace (n + q))} {jets : ℕ} {frameLead : ℝ}
        {ambient : Set (ComplexSpace (n + q))}, IsOpen ambient → Convex ℝ ambient →
      ∀ {step oldReserve reserve : ℝ}, 0 ≤ step → frameLead ≤ step →
        ∀ (old0 : 0 ≤ oldReserve) (nonnegative : 0 ≤ reserve),
          step + oldReserve + 4 ≤ reserve → 4 ≤ reserve →
      ∀ (a : SelectedColumnAnswer (V.restrict frameCut) old g) (sideFloor : ℝ) {side : ℝ},
        let W := a.working.controls
        let HighReq := W.forSweepOrder cleanupOrder
        let EarlierReq := (HighReq.raiseSideWeight sideFloor).withBackstep
          (W.backstep + oldReserve) (le_add_of_nonneg_right old0)
        ∀ fitBack : HighReq.Refines EarlierReq,
        WindowServesRoomsAt V.chart V.mark order V.power near depth jets EarlierReq side frameLead →
        ambient ⊆ ((near ∩ W.ordinary.larger) ∩ ball (Blueprint.complexify (Fin.append b u)) ρ) ∩
          {z : ComplexSpace (n + q) | (fun j => (z j).re) ∈ V.chart.ordinaryDomain} →
      ∀ {R : PacketRequest m n k b},
        closure R.ordinary.larger ⊆
          ball (Blueprint.complexify b) κ ∩ (L.complexDomain ∩ L.complexInput ⁻¹' ambient) →
        (∀ x : Space n, Blueprint.complexify x ∈ R.ordinary.larger → x ∈ curveRoom) →
        ∃ probe : OrdinaryRoom (n + q) (Fin.append b u), closure probe.larger ⊆ ambient ∧
          ∀ {ι : Type} (A : ControlledPacketTests F b R ι)
            (D : PreparedReferenceData A reserve nonnegative)
            (reads : R.Refines (R.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right nonnegative))),
            (∀ i, A.test i = (D.reference.test i).weaken reads) →
            ∀ {callerNear : Set (ComplexSpace n)},
            TrialControls Gx.graph callerNear W side
              (max (order + 4) (max jets (max jetsBranch (J + 2)))) R →
            Gx.RoomFamily σ A → Gx.RoomBox σ R U → FrameReferences Gx.wideChartCore A →
            D.reference.InAngularRooms → (∀ i, (D.reference.test i).geometry.sidePower ≤ trialPower) →
            ∀ {C p broadRadius : ℝ}, 0 ≤ C →
            RoomFamilySheets S σ.realDomain V.chart Gx.room Gx.wide Gx.centre Gx.old Gx.tag U A
              weight Gx.sidePower (J + 3) broad (d + 1) ρ broadRadius C p 0 →
            ∃ (Y : WindowSheetService Gx.graph V (fun φ sign j => pathMark Gx.old S.context.firstBand φ sign j)
                Gx.wide.value (limitJacobian P) ρ W A (d + 1))
              (Z : WindowFrameTrials V.chart ambient order (D.reference.reindex Y.member))
              (long : WindowFrameServing V.chart V.mark V.power EarlierReq Z)
              (H : RateThreshold m) (B : ℝ),
              FloorAfterStarts long.actual ∧
              (∀ i, Y.serving.actual.test i = (long.actual.test i).weaken
                ((W.refines_forSweepOrder cleanupOrder).trans fitBack)) ∧
              Y.serving.actual.threshold = long.actual.threshold ∧
              (∀ i, Z.sign i = Y.trials.sign i ∧ Z.band i = Y.trials.band i ∧ Z.point i = Y.trials.point i) ∧
              Z.box ⊆ closure probe.larger ∧
              (∀ i, (long.actual.test i).geometry.commonStart = (Y.serving.actual.test i).geometry.commonStart - oldReserve) ∧
              (∀ i, ExplicitRulesTo (long.actual.test i).path ((long.actual.test i).workingAnchor - (W.backstep + oldReserve))) ∧
              CommonFar A H ∧ 0 ≤ B ∧
              (∀ i (z : ℂ) sign j, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z →
                H.Ready (A.test i).path z.re →
                Blueprint.complexify (Fin.append ((A.test i).ordinary.real_reference z.re)
                  (Gx.wide.value (packetRealSourcePath (A.test i) z.re))) ∈ probe.smaller) ∧
              ∀ i (z v : ℝ), (A.test i).geometry.commonStart < z → (A.test i).geometry.commonStart < v →
                H.Ready (A.test i).path z → |v - z| ≤ 1 → ∀ t ∈ uIcc z v, ∀ j : Fin (n + q),
                  ContDiffAt ℝ (order + 4 : ℕ) (fun s => compositeOldReference (A.test i) Gx.wide.value s j) t ∧
                  ‖realJet (order + 4) (fun s => (compositeOldReference (A.test i) Gx.wide.value s j : ℂ)) t‖ ≤ B := by
  have shape := LeftSlack.blockShape_of_saturated anchors.flag_saturated
  have probe := Gx.exists_prepared_columnProbe_aroundCaller (C₁ := Gx.wideChartCore) one anchors σ order
  let κ := probe.choose
  let curveRoom := probe.choose_spec.choose
  obtain ⟨κ0, openCurve, inCurve, pick⟩ := probe.choose_spec.choose_spec
  refine ⟨κ, curveRoom, κ0, openCurve, inCurve, rfl, rfl, ?_⟩
  intro near jets frameLead ambient opened convex step oldReserve reserve step0 stepMain old0 nonnegative reserveMain enough
  intro a sideFloor side
  dsimp only
  intro fitBack service ambientFit R callerFit fitCurve
  obtain ⟨probe, probeFit, geometry⟩ := pick opened convex (R := R) callerFit fitCurve
  refine ⟨probe, probeFit, ?_⟩
  let W := a.working.controls
  let HighReq := W.forSweepOrder cleanupOrder
  let jPrimary := max (max jetsBranch (J + 2)) jets
  intro ι A D reads literal callerNear controls fam fits references angular powers C p broadRadius C0 sheets
  have paths (i : ι) : (D.reference.test i).path = (A.test i).path := by
    rw [literal i]
    rfl
  obtain ⟨H, B, common, B0, atCentre, curve⟩ :=
    geometry A fam fits ((le_max_left _ _).trans controls.jets_le) references enough D paths shape
  have fitsPrimary : jPrimary ≤ max (order + 4) (max jets (max jetsBranch (J + 2))) := by
    dsimp [jPrimary]
    exact max_le ((le_max_right _ _).trans (le_max_right _ _)) ((le_max_left _ _).trans (le_max_right _ _))
  have primaryControls : TrialControls Gx.graph callerNear HighReq side jPrimary R :=
    { controls with
      jets_le := fitsPrimary.trans controls.jets_le
      taylor_le := fitsPrimary.trans controls.taylor_le }
  have mainRoom : closure probe.larger ⊆
      ((ambient ∩ near) ∩ (HighReq.ordinary.larger ∩ ball (Blueprint.complexify (Fin.append b u)) ρ)) ∩
        {z : ComplexSpace (n + q) | (fun j => (z j).re) ∈ V.chart.ordinaryDomain} := by
    intro z h
    have inside := probeFit h
    have fit := ambientFit inside
    exact ⟨⟨⟨inside, fit.1.1.1⟩, ⟨fit.1.1.2, fit.1.2⟩⟩, fit.2⟩
  obtain ⟨Yhigh, Z, long, floor, family, points, inProbe, starts, explicit⟩ :=
    Gx.exists_reserved_sheetService_onProbe (room := ambient) (near := near) (depth := depth) (jets := jets)
      (ρ := ρ) (M := d + 1) oldMark σ anchors branch shape (show order ≤ J by omega) orderLarge less rootOrder probe
      step0 old0 nonnegative reserveMain fitBack service stepMain mainRoom A D reads literal
      primaryControls fam ⟨H, common, atCentre⟩ angular powers C0 sheets
  have lowOrder : W.taylorOrder ≤ HighReq.jetOrder := (le_max_right _ _).trans (le_max_right _ _)
  have late (i : Yhigh.Index) : (Yhigh.serving.actual.test i).workingAnchor - W.backstep < (Yhigh.trials.point i).re := by
    have h := Yhigh.serving.before i
    rw [(Yhigh.serving.actual.test i).geometry_backstep] at h
    exact h
  let Y := Yhigh.atLowerOrderCut (W.refines_forSweepOrder cleanupOrder) rfl lowOrder late
  have literalRead (i : Y.Index) : Y.serving.actual.test i =
      (long.actual.test i).weaken ((W.refines_forSweepOrder cleanupOrder).trans fitBack) := by
    change (Yhigh.serving.actual.test i).weaken (W.refines_forSweepOrder cleanupOrder) = _
    rw [congrArg (fun E => E.test i) family]
    exact (long.actual.test i).weaken_trans (W.refines_forSweepOrder cleanupOrder) fitBack
  have threshold : Y.serving.actual.threshold = long.actual.threshold :=
    congrArg ControlledPacketTests.threshold family
  have starts' (i : Y.Index) :
      (long.actual.test i).geometry.commonStart = (Y.serving.actual.test i).geometry.commonStart - oldReserve := by
    have same : (Y.serving.actual.test i).geometry.commonStart = (Yhigh.serving.actual.test i).geometry.commonStart := by
      rw [(Y.serving.actual.test i).geometry_backstep, (Yhigh.serving.actual.test i).geometry_backstep]
      rfl
    rw [same, starts i]
  exact ⟨Y, Z, long, H, B, floor, literalRead, threshold,
    fun i => ⟨(points i).1, (points i).2.1, (points i).2.2.1⟩, inProbe, starts', explicit, common, B0,
    fun i z sign j usable high ready => (atCentre i sign j z usable high ready).2.2, curve⟩

/-- The selected higher primary trial and the paired column geometry use
one probe around the compact caller. The primary trial has literal
readings at the earlier, higher-order and original working cuts.
Source: `03-separation.tex:91–112,142–172`;
`04-calculus.tex:42–77,101–127,795–869`. -/
theorem _root_.Hilbert16.CleanRoom.SheetGraph.exists_selected_member_trials_atCompactCaller
    (Gx : SheetGraph Xw L weight) (oldMark : Gx.old = V.mark)
    (one : Xw.square.OneRoomReads) (anchors : PacketRegimeWitness C₀) (σ : Gx.SheetRoom)
    {U : Set (Space n)} {order J jets jetsBranch broad d : ℕ} {ρ branchRadius : ℝ}
    (branch : Xw.square.BranchTestJetsIn Gx.room Gx.wide (J + 2) U jetsBranch branchRadius)
    (orders : order + 3 ≤ J) (rootOrder : broad < J + 3) (orderLarge : m + 6 ≤ order)
    {near : Set (ComplexSpace (n + q))} {depth : RayDepth V.chart}
    (cleanupOrder : ℕ) {frameLead : ℝ} (less : Gx.outer < V.power) :
    ∃ (κ : ℝ) (curveRoom : Set (Space n)), 0 < κ ∧ IsOpen curveRoom ∧ b ∈ curveRoom ∧
      ∀ {ambient : Set (ComplexSpace (n + q))}, IsOpen ambient → Convex ℝ ambient →
      ∀ {step oldReserve reserve : ℝ}, 0 ≤ step → frameLead ≤ step →
        ∀ (old0 : 0 ≤ oldReserve) (nonnegative : 0 ≤ reserve),
          step + oldReserve + 4 ≤ reserve → 4 ≤ reserve →
      ∀ (a : SelectedColumnAnswer (V.restrict frameCut) old g) (sideFloor : ℝ) {side : ℝ},
        let W := a.working.controls
        let HighReq := W.forSweepOrder cleanupOrder
        let EarlierReq := (HighReq.raiseSideWeight sideFloor).withBackstep
          (W.backstep + oldReserve) (le_add_of_nonneg_right old0)
        ∀ fitBack : HighReq.Refines EarlierReq,
        WindowServesRoomsAt V.chart V.mark order V.power near depth jets EarlierReq side frameLead →
        ambient ⊆ ((near ∩ W.ordinary.larger) ∩ ball (Blueprint.complexify (Fin.append b u)) ρ) ∩
          {z : ComplexSpace (n + q) | (fun j => (z j).re) ∈ V.chart.ordinaryDomain} →
      ∀ {R : PacketRequest m n k b},
        closure R.ordinary.larger ⊆
          ball (Blueprint.complexify b) κ ∩ (L.complexDomain ∩ L.complexInput ⁻¹' ambient) →
        (∀ x : Space n, Blueprint.complexify x ∈ R.ordinary.larger → x ∈ curveRoom) →
        ∃ probe : OrdinaryRoom (n + q) (Fin.append b u), closure probe.larger ⊆ ambient ∧
          ∀ {ι : Type} (A : ControlledPacketTests F b R ι)
            (D : PreparedReferenceData A reserve nonnegative)
            (reads : R.Refines (R.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right nonnegative))),
            (∀ i, A.test i = (D.reference.test i).weaken reads) →
            ∀ {callerNear : Set (ComplexSpace n)},
            TrialControls Gx.graph callerNear W side
              (max (order + 4) (max jets (max jetsBranch (J + 2)))) R →
            Gx.RoomFamily σ A → Gx.RoomBox σ R U → FrameReferences Gx.wideChartCore A →
            D.reference.InAngularRooms → (∀ i, (D.reference.test i).geometry.sidePower ≤ Gx.outer) →
            ∀ {C p broadRadius : ℝ}, 0 ≤ C →
            RoomFamilySheets S σ.realDomain V.chart Gx.room Gx.wide Gx.centre Gx.old Gx.tag U A
              weight Gx.sidePower (J + 3) broad (d + 1) ρ broadRadius C p 0 →
            ∃ (Y : WindowSheetService Gx.graph V (fun φ sign j => pathMark Gx.old S.context.firstBand φ sign j)
                Gx.wide.value (limitJacobian P) ρ W A (d + 1))
              (Z : WindowFrameTrials V.chart ambient order (D.reference.reindex Y.member))
              (long : WindowFrameServing V.chart V.mark V.power EarlierReq Z)
              (H : RateThreshold m) (B : ℝ),
              FloorAfterStarts long.actual ∧
              (∀ i, Y.serving.actual.test i = (long.actual.test i).weaken
                ((W.refines_forSweepOrder cleanupOrder).trans fitBack)) ∧
              Y.serving.actual.threshold = long.actual.threshold ∧
              (∀ i, Z.sign i = Y.trials.sign i ∧ Z.band i = Y.trials.band i ∧ Z.point i = Y.trials.point i) ∧
              Z.box ⊆ closure probe.larger ∧
              (∀ i, (long.actual.test i).geometry.commonStart = (Y.serving.actual.test i).geometry.commonStart - oldReserve) ∧
              (∀ i, ExplicitRulesTo (long.actual.test i).path ((long.actual.test i).workingAnchor - (W.backstep + oldReserve))) ∧
              CommonFar A H ∧ 0 ≤ B ∧
              (∀ i (z : ℂ) sign j, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z →
                H.Ready (A.test i).path z.re →
                Blueprint.complexify (Fin.append ((A.test i).ordinary.real_reference z.re)
                  (Gx.wide.value (packetRealSourcePath (A.test i) z.re))) ∈ probe.smaller) ∧
              ∀ i (z v : ℝ), (A.test i).geometry.commonStart < z → (A.test i).geometry.commonStart < v →
                H.Ready (A.test i).path z → |v - z| ≤ 1 → ∀ t ∈ uIcc z v, ∀ j : Fin (n + q),
                  ContDiffAt ℝ (order + 4 : ℕ) (fun s => compositeOldReference (A.test i) Gx.wide.value s j) t ∧
                  ‖realJet (order + 4) (fun s => (compositeOldReference (A.test i) Gx.wide.value s j : ℂ)) t‖ ≤ B := by
  obtain ⟨κ, room, pos, op, mem, _, _, read⟩ :=
    Gx.exists_selected_member_trials_atCompactCaller_atTrialPower (frameCut := frameCut) (old := old) (g := g)
      (d := d) (ρ := ρ) (depth := depth)
      oldMark one anchors σ branch orders rootOrder orderLarge cleanupOrder less
  exact ⟨κ, room, pos, op, mem, @read near jets frameLead⟩

#print axioms Hilbert16.CleanRoom.SheetGraph.exists_selected_member_trials_atCompactCaller_atTrialPower
#print axioms Hilbert16.CleanRoom.SheetGraph.exists_selected_member_trials_atCompactCaller

end Paired

open Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth

variable {Tag T₀ : Type} {m n n₀ k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q} {b₀ : Space n₀}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {Xw : WideSquare S V.toWideChart} {L : OrdinaryImplicitLimit P} {weight : ℝ}
  {C₀ : PacketCore T₀ F n₀ b₀} {Ko : PacketCore Tag F (n + q) (Fin.append b u)}
  {frameCut : PacketRestriction S.context Ko} {old : Fin v → FrameAtom Ko}
  {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
  (law : ListAnswers (V.restrict frameCut) old g) (a : law.Answer)

/-- Fix the new ordinary room and required jets before choosing the
old answer. The same geometry serves its actual higher earlier trial
and the paired sweep through explicit limiting and real curve domains.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:42–77,795–869`.
-/
theorem _root_.Hilbert16.CleanRoom.SheetGraph.exists_selected_member_trials_atLimitPreimage
    (Gx : SheetGraph Xw L weight) (oldMark : Gx.old = V.mark)
    (one : Xw.square.OneRoomReads) (anchors : PacketRegimeWitness C₀) (σ : Gx.SheetRoom)
    {U : Set (Space n)} {order J jets jetsBranch broad d : ℕ} {ρ branchRadius : ℝ}
    (branch : Xw.square.BranchTestJetsIn Gx.room Gx.wide (J + 2) U jetsBranch branchRadius)
    (orders : order + 3 ≤ J) (rootOrder : broad < J + 3) (orderLarge : m + 6 ≤ order)
    {near room : Set (ComplexSpace (n + q))} {depth : RayDepth V.chart}
    (cleanupOrder : ℕ) {frameLead columnLead radius : ℝ}
    (less : Gx.outer < V.power)
    (opened : IsOpen room) (radius0 : 0 < radius) (ballFit : ball (Blueprint.complexify (Fin.append b u)) radius ⊆ room)
    (sameRoom : ball (Blueprint.complexify (Fin.append b u)) radius ⊆ ball (Blueprint.complexify (Fin.append b u)) ρ) :
    ∃ (κPrimary κPaired : ℝ) (curveRoom : Set (Space n)) (demand : ℕ),
      0 < κPrimary ∧ 0 < κPaired ∧ IsOpen curveRoom ∧ b ∈ curveRoom ∧
      let imageRoom := L.complexDomain ∩ L.complexInput ⁻¹' ball (Blueprint.complexify (Fin.append b u)) (radius / 3)
      let near' := (ball (Blueprint.complexify b) κPrimary ∩ imageRoom) ∩
        ((ball (Blueprint.complexify b) κPaired ∩ imageRoom) ∩
          {z : ComplexSpace n | (fun j => (z j).re) ∈ curveRoom})
      IsOpen near' ∧ Blueprint.complexify b ∈ near' ∧
      demand = max (max (max jetsBranch (J + 2)) jets) (max (order + 4) (max jets (max jetsBranch (J + 2)))) ∧
      ∀ {step oldReserve reserve : ℝ}, 0 ≤ step → frameLead ≤ step → columnLead ≤ step →
        ∀ (old0 : 0 ≤ oldReserve) (nonnegative : 0 ≤ reserve),
          step + oldReserve + 4 ≤ reserve → 16 + step ≤ reserve →
      ∀ (a : SelectedColumnAnswer (V.restrict frameCut) old g) (sideFloor : ℝ) {side sideColumns : ℝ},
        let W := a.working.controls
        let HighReq := W.forSweepOrder cleanupOrder
        let EarlierReq := (HighReq.raiseSideWeight sideFloor).withBackstep
          (W.backstep + oldReserve) (le_add_of_nonneg_right old0)
        ∀ fitBack : HighReq.Refines EarlierReq,
        WindowServesRoomsAt V.chart V.mark order V.power near depth jets EarlierReq side frameLead →
        W.safeIntervalLength ≤ 1 →
        room ⊆ ((near ∩ W.ordinary.larger) ∩ a.good.sweeps.near) ∩
          {z : ComplexSpace (n + q) | (fun j => (z j).re) ∈ V.chart.ordinaryDomain} →
      ∀ {R : PacketRequest m n k b},
        a.columnService R near order jets sideColumns columnLead 13 step reserve →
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
            Nonempty (SelectedMemberColumnCase a Gx Y) ∧
            FloorAfterStarts long.actual ∧
            (∀ i, Y.serving.actual.test i = (long.actual.test i).weaken
              ((W.refines_forSweepOrder cleanupOrder).trans fitBack)) ∧
            Y.serving.actual.threshold = long.actual.threshold ∧
            (∀ i, Z.sign i = Y.trials.sign i ∧ Z.band i = Y.trials.band i ∧ Z.point i = Y.trials.point i) ∧
            Z.box ⊆ ball (Blueprint.complexify (Fin.append b u)) radius ∧
            (∀ i, (long.actual.test i).geometry.commonStart = (Y.serving.actual.test i).geometry.commonStart - oldReserve) ∧
            (∀ i, ExplicitRulesTo (long.actual.test i).path ((long.actual.test i).workingAnchor - (W.backstep + oldReserve))) := by
  have shape := LeftSlack.blockShape_of_saturated anchors.flag_saturated
  obtain ⟨κPrimary, primary0, openPrimary, germPrimary, select⟩ :=
    Gx.exists_reserved_sheetService_atLimitPreimage (M := d + 1)
      (room := room) (near := near) (depth := depth) (jets := jets) (ρ := ρ) (trialPower := Gx.outer)
      oldMark σ anchors branch shape (show order ≤ J by omega) orderLarge less rootOrder radius0
  obtain ⟨κPaired, curveRoom, jPaired, paired0, openCurve, inCurve, openPaired, germPaired, pairedOrder, prepare⟩ :=
    Gx.exists_selectedMemberColumnCase_atLimitPreimage (frameCut := frameCut) (old := old) (g := g) one anchors σ (d := d) (ρ := ρ)
      branch orders rootOrder (near := near) (jets := jets) less opened radius0 ballFit
  let jPrimary := max (max jetsBranch (J + 2)) jets
  let imageRoom := L.complexDomain ∩ L.complexInput ⁻¹' ball (Blueprint.complexify (Fin.append b u)) (radius / 3)
  let primary := ball (Blueprint.complexify b) κPrimary ∩ imageRoom
  let paired := (ball (Blueprint.complexify b) κPaired ∩ imageRoom) ∩
    {z : ComplexSpace n | (fun j => (z j).re) ∈ curveRoom}
  refine ⟨κPrimary, κPaired, curveRoom, max jPrimary jPaired, primary0, paired0, openCurve, inCurve,
    openPrimary.inter openPaired, ⟨germPrimary, germPaired⟩,
    congrArg (max jPrimary) pairedOrder, ?_⟩
  intro step oldReserve reserve step0 stepMain stepColumns old0 nonnegative reserveMain reserveColumns
  intro a sideFloor side sideColumns
  dsimp only
  intro fitBack service safe fitRoom
  let W := a.working.controls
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
    select step0 old0 nonnegative reserveMain fitBack service stepMain mainRoom A D reads literal primaryControls fam fits angular powers C0 sheets
  have lowOrder : W.taylorOrder ≤ HighReq.jetOrder :=
    (le_max_right _ _).trans (le_max_right _ _)
  have late (i : Yhigh.Index) :
      (Yhigh.serving.actual.test i).workingAnchor - W.backstep < (Yhigh.trials.point i).re := by
    have h := Yhigh.serving.before i
    rw [(Yhigh.serving.actual.test i).geometry_backstep] at h
    exact h
  let Y := Yhigh.atLowerOrderCut (W.refines_forSweepOrder cleanupOrder) rfl lowOrder late
  have literalRead (i : Y.Index) : Y.serving.actual.test i =
      (long.actual.test i).weaken ((W.refines_forSweepOrder cleanupOrder).trans fitBack) := by
    change (Yhigh.serving.actual.test i).weaken (W.refines_forSweepOrder cleanupOrder) = _
    rw [congrArg (fun E => E.test i) family]
    exact (long.actual.test i).weaken_trans (W.refines_forSweepOrder cleanupOrder) fitBack
  have threshold : Y.serving.actual.threshold = long.actual.threshold :=
    congrArg ControlledPacketTests.threshold family
  have starts' (i : Y.Index) :
      (long.actual.test i).geometry.commonStart = (Y.serving.actual.test i).geometry.commonStart - oldReserve := by
    have same : (Y.serving.actual.test i).geometry.commonStart = (Yhigh.serving.actual.test i).geometry.commonStart := by
      rw [(Y.serving.actual.test i).geometry_backstep, (Yhigh.serving.actual.test i).geometry_backstep]
      rfl
    rw [same, starts i]
  have caseData := prepare step0 stepColumns (nonnegative := nonnegative) reserveColumns a safe fitRoom serviceColumns A Y pairedControls collar fam fits references D reads literal angular powers C0 sheets
  exact ⟨Y, Z, long, caseData, floor, literalRead, threshold,
    fun i => ⟨(points i).1, (points i).2.1, (points i).2.2.1⟩, inBall, starts', explicit⟩

/-- Fix the new ordinary room and required jets before choosing the
old answer. The same geometry serves its actual higher earlier trial
and the paired sweep at every reply.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:42–77,795–869`.
-/
theorem _root_.Hilbert16.CleanRoom.SheetGraph.exists_selected_member_trials_beforeReserves
    (Gx : SheetGraph Xw L weight) (oldMark : Gx.old = V.mark)
    (one : Xw.square.OneRoomReads) (anchors : PacketRegimeWitness C₀) (σ : Gx.SheetRoom)
    {U : Set (Space n)} {order J jets jetsBranch broad d : ℕ} {ρ branchRadius : ℝ}
    (branch : Xw.square.BranchTestJetsIn Gx.room Gx.wide (J + 2) U jetsBranch branchRadius)
    (orders : order + 3 ≤ J) (rootOrder : broad < J + 3) (orderLarge : m + 6 ≤ order)
    {near room : Set (ComplexSpace (n + q))} {depth : RayDepth V.chart}
    (cleanupOrder : ℕ) {frameLead columnLead radius : ℝ}
    (less : Gx.outer < V.power)
    (opened : IsOpen room) (radius0 : 0 < radius) (ballFit : ball (Blueprint.complexify (Fin.append b u)) radius ⊆ room)
    (sameRoom : ball (Blueprint.complexify (Fin.append b u)) radius ⊆ ball (Blueprint.complexify (Fin.append b u)) ρ) :
    ∃ (near' : Set (ComplexSpace n)) (demand : ℕ), IsOpen near' ∧ Blueprint.complexify b ∈ near' ∧
      demand = max (max (max jetsBranch (J + 2)) jets) (max (order + 4) (max jets (max jetsBranch (J + 2)))) ∧
      ∀ {step oldReserve reserve : ℝ}, 0 ≤ step → frameLead ≤ step → columnLead ≤ step →
        ∀ (old0 : 0 ≤ oldReserve) (nonnegative : 0 ≤ reserve),
          step + oldReserve + 4 ≤ reserve → 16 + step ≤ reserve →
      ∀ (a : SelectedColumnAnswer (V.restrict frameCut) old g) (sideFloor : ℝ) {side sideColumns : ℝ},
        let W := a.working.controls
        let HighReq := W.forSweepOrder cleanupOrder
        let EarlierReq := (HighReq.raiseSideWeight sideFloor).withBackstep
          (W.backstep + oldReserve) (le_add_of_nonneg_right old0)
        ∀ fitBack : HighReq.Refines EarlierReq,
        WindowServesRoomsAt V.chart V.mark order V.power near depth jets EarlierReq side frameLead →
        W.safeIntervalLength ≤ 1 →
        room ⊆ ((near ∩ W.ordinary.larger) ∩ a.good.sweeps.near) ∩
          {z : ComplexSpace (n + q) | (fun j => (z j).re) ∈ V.chart.ordinaryDomain} →
      ∀ {R : PacketRequest m n k b},
        a.columnService R near order jets sideColumns columnLead 13 step reserve →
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
            Nonempty (SelectedMemberColumnCase a Gx Y) ∧
            FloorAfterStarts long.actual ∧
            (∀ i, Y.serving.actual.test i = (long.actual.test i).weaken
              ((W.refines_forSweepOrder cleanupOrder).trans fitBack)) ∧
            Y.serving.actual.threshold = long.actual.threshold ∧
            (∀ i, Z.sign i = Y.trials.sign i ∧ Z.band i = Y.trials.band i ∧ Z.point i = Y.trials.point i) ∧
            Z.box ⊆ ball (Blueprint.complexify (Fin.append b u)) radius ∧
            (∀ i, (long.actual.test i).geometry.commonStart = (Y.serving.actual.test i).geometry.commonStart - oldReserve) ∧
            (∀ i, ExplicitRulesTo (long.actual.test i).path ((long.actual.test i).workingAnchor - (W.backstep + oldReserve))) := by
  obtain ⟨κPrimary, κPaired, curveRoom, demand, _, _, _, _, opened, germ, fixed, serve⟩ :=
    Gx.exists_selected_member_trials_atLimitPreimage (frameCut := frameCut) (old := old) (g := g)
      (d := d) (ρ := ρ) (near := near) (depth := depth) (jets := jets)
      (frameLead := frameLead) (columnLead := columnLead) oldMark one anchors σ branch orders rootOrder
      orderLarge cleanupOrder less opened radius0 ballFit sameRoom
  exact ⟨_, demand, opened, germ, fixed, serve⟩

#print axioms Hilbert16.CleanRoom.SheetGraph.exists_selected_member_trials_atLimitPreimage

#print axioms Hilbert16.CleanRoom.SheetGraph.exists_selectedMemberColumnCase_afterRoom
#print axioms Hilbert16.CleanRoom.SheetGraph.exists_selected_member_trials_beforeReserves

end Hilbert16.CleanRoom.Series
