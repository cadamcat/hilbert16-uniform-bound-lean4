import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.BranchTestJets
import Hilbert16.CleanRoom.Calculus.ComparisonInterpolation
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.OneRoomReads
import Hilbert16.CleanRoom.Calculus.PairedSweepService
import Hilbert16.CleanRoom.Calculus.PreparedColumnCurve
import Hilbert16.CleanRoom.Calculus.PreparedColumnRoom
import Hilbert16.CleanRoom.Calculus.PreparedMemberColumnData
import Hilbert16.CleanRoom.Calculus.PreparedReferenceData
import Hilbert16.CleanRoom.Calculus.RoomFamily
import Hilbert16.CleanRoom.Calculus.RoomFamilySheets
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TerminalBounds
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.TrialControls
import Hilbert16.CleanRoom.Calculus.WideSlotChart
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowServiceStarts
import Hilbert16.CleanRoom.Calculus.WindowSheetService
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # The paired column case from the wide serving

Choose the real jet domain before the controlled family. The same
earlier reference and wide sheet then supply both column values and
the real Taylor bounds on the interval between them.
Source: `03-separation.tex:91–112,149–172`; `04-calculus.tex:101–127,795–855,1077–1086`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth
open Set Metric

variable {Tag T₀ : Type} {m n n₀ k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q} {b₀ : Space n₀}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {Xw : WideSquare S V.toWideChart} {L : OrdinaryImplicitLimit P} {weight : ℝ}
  {C₀ : PacketCore T₀ F n₀ b₀} {Ko : PacketCore Tag F (n + q) (Fin.append b u)}
  {frameCut : PacketRestriction S.context Ko} {old : Fin v → FrameAtom Ko}
  {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}

/-- Fix the target room and derivative order before selecting the old
answer and its side weight. Each answer with the stated old-room and
sweep-room fits uses the same paired geometry.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:42–77,101–127,795–869`.
-/
theorem _root_.Hilbert16.CleanRoom.SheetGraph.exists_preparedMemberColumnCase_in_class
    (Gx : SheetGraph Xw L weight) (law : ListAnswers (V.restrict frameCut) old g)
    (one : Xw.square.OneRoomReads) (anchors : PacketRegimeWitness C₀) (σ : Gx.SheetRoom)
    {U : Set (Space n)} {order J jets jetsBranch broad d : ℕ} {ρ branchRadius : ℝ}
    (branch : Xw.square.BranchTestJetsIn Gx.room Gx.wide (J + 2) U jetsBranch branchRadius)
    (orders : order + 3 ≤ J) (rootOrder : broad < J + 3)
    {near room : Set (ComplexSpace (n + q))} {lead step reserve radius : ℝ}
    (step0 : 0 ≤ step) (stepLead : lead ≤ step) {nonnegative : 0 ≤ reserve} (reserveFits : 16 + step ≤ reserve)
    (less : Gx.outer < V.power)
    (opened : IsOpen room) (radius0 : 0 < radius)
    (ballFit : ball (Blueprint.complexify (Fin.append b u)) radius ⊆ room) :
    ∃ (near' : Set (ComplexSpace n)) (demand : ℕ), IsOpen near' ∧ Blueprint.complexify b ∈ near' ∧
      demand = max (order + 4) (max jets (max jetsBranch (J + 2))) ∧
      ∀ (a : law.Answer) {side : ℝ}, (law.working a).controls.safeIntervalLength ≤ 1 →
        room ⊆ ((near ∩ (law.working a).controls.ordinary.larger) ∩ (law.good a).sweeps.near) ∩
      {z : ComplexSpace (n + q) | (fun j => (z j).re) ∈ V.chart.ordinaryDomain} →
      ∀ {R : PacketRequest m n k b},
        PreparedColumnService law R near order jets side lead 13 step reserve a →
        ∀ {ι : Type} (A : ControlledPacketTests F b R ι)
        (Y : WindowSheetService Gx.graph V (fun φ sign j => pathMark Gx.old S.context.firstBand φ sign j)
          Gx.wide.value (limitJacobian P) ρ (law.working a).controls A (d + 1)),
        TrialControls Gx.graph near' (law.working a).controls side demand R →
        R.collarWindowConstant ≤ (law.working a).controls.collarWindowConstant →
        Gx.RoomFamily σ A → Gx.RoomBox σ R U → FrameReferences Gx.wideChartCore A →
        ∀ (D : PreparedReferenceData A reserve nonnegative)
          (restriction : R.Refines (R.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right nonnegative))),
          (∀ i, A.test i = (D.reference.test i).weaken restriction) → D.reference.InAngularRooms →
          (∀ i, (D.reference.test i).geometry.sidePower ≤ Gx.outer) →
          ∀ {sheetRadius broadRadius C p : ℝ}, 0 ≤ C →
          RoomFamilySheets S σ.realDomain V.chart Gx.room Gx.wide Gx.centre Gx.old Gx.tag U A
            weight Gx.sidePower (J + 3) broad (d + 1) sheetRadius broadRadius C p 0 →
          Nonempty (PreparedMemberColumnCase law Gx Y) := by
  obtain ⟨near', openNear, germ, geometry⟩ :=
    Gx.exists_prepared_column_geometry (C₁ := Gx.wideChartCore) one anchors σ order radius0
  let demand := max (order + 4) (max jets (max jetsBranch (J + 2)))
  refine ⟨near', demand, openNear, germ, rfl, ?_⟩
  intro a side safe fitRoom R service ι A Y controls collar fam roomBox refs D restriction literal angular powers sheetRadius broadRadius C p C0 sheets
  have shape := LeftSlack.blockShape_of_saturated anchors.flag_saturated
  have paths (i : ι) : (D.reference.test i).path = (A.test i).path := by
    rw [literal i]
    rfl
  have enough : 4 ≤ reserve := by linarith
  obtain ⟨gate, curveBound, common, curveBound0, centre, curve⟩ :=
    geometry A fam roomBox (subset_closure.trans controls.close) ((le_max_left _ _).trans controls.jets_le)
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


/-- The wide root gives the actual paired column data for an old
answer. A bound of one for its safe interval allows one fixed span. -/
theorem _root_.Hilbert16.CleanRoom.SheetGraph.exists_preparedMemberColumnCase_withSweepOrder
    (Gx : SheetGraph Xw L weight) (law : ListAnswers (V.restrict frameCut) old g) (a : law.Answer)
    (one : Xw.square.OneRoomReads) (anchors : PacketRegimeWitness C₀) (σ : Gx.SheetRoom)
    {U : Set (Space n)} {order J jets jetsBranch broad d : ℕ} {ρ branchRadius : ℝ}
    (branch : Xw.square.BranchTestJetsIn Gx.room Gx.wide (J + 2) U jetsBranch branchRadius)
    (orders : order + 3 ≤ J) (rootOrder : broad < J + 3)
    {near room : Set (ComplexSpace (n + q))} {side lead step reserve radius : ℝ}
    (step0 : 0 ≤ step) (stepLead : lead ≤ step) {nonnegative : 0 ≤ reserve} (reserveFits : 16 + step ≤ reserve)
    (safe : (law.working a).controls.safeIntervalLength ≤ 1) (less : Gx.outer < V.power)
    (opened : IsOpen room) (radius0 : 0 < radius)
    (ballFit : ball (Blueprint.complexify (Fin.append b u)) radius ⊆ room)
    (fitRoom : room ⊆ ((near ∩ (law.working a).controls.ordinary.larger) ∩ (law.good a).sweeps.near) ∩
      {z : ComplexSpace (n + q) | (fun j => (z j).re) ∈ V.chart.ordinaryDomain}) :
    ∃ (near' : Set (ComplexSpace n)) (demand : ℕ), IsOpen near' ∧ Blueprint.complexify b ∈ near' ∧
      ∀ {R : PacketRequest m n k b},
        PreparedColumnService law R near order jets side lead 13 step reserve a →
        ∀ {ι : Type} (A : ControlledPacketTests F b R ι)
        (Y : WindowSheetService Gx.graph V (fun φ sign j => pathMark Gx.old S.context.firstBand φ sign j)
          Gx.wide.value (limitJacobian P) ρ (law.working a).controls A (d + 1)),
        TrialControls Gx.graph near' (law.working a).controls side demand R →
        R.collarWindowConstant ≤ (law.working a).controls.collarWindowConstant →
        Gx.RoomFamily σ A → Gx.RoomBox σ R U → FrameReferences Gx.wideChartCore A →
        ∀ (D : PreparedReferenceData A reserve nonnegative)
          (restriction : R.Refines (R.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right nonnegative))),
          (∀ i, A.test i = (D.reference.test i).weaken restriction) → D.reference.InAngularRooms →
          (∀ i, (D.reference.test i).geometry.sidePower ≤ Gx.outer) →
          ∀ {sheetRadius broadRadius C p : ℝ}, 0 ≤ C →
          RoomFamilySheets S σ.realDomain V.chart Gx.room Gx.wide Gx.centre Gx.old Gx.tag U A
            weight Gx.sidePower (J + 3) broad (d + 1) sheetRadius broadRadius C p 0 →
          Nonempty (PreparedMemberColumnCase law Gx Y) := by
  obtain ⟨selected, demand, opened', germ, _, serve⟩ :=
    Gx.exists_preparedMemberColumnCase_in_class law one anchors σ (d := d) (ρ := ρ) (nonnegative := nonnegative)
      branch orders rootOrder (near := near) (jets := jets) step0 stepLead reserveFits less opened radius0 ballFit
  exact ⟨selected, demand, opened', germ, serve a safe fitRoom⟩

theorem _root_.Hilbert16.CleanRoom.SheetGraph.exists_preparedMemberColumnCase
    (Gx : SheetGraph Xw L weight) (law : ListAnswers (V.restrict frameCut) old g) (a : law.Answer)
    (one : Xw.square.OneRoomReads) (anchors : PacketRegimeWitness C₀) (σ : Gx.SheetRoom)
    {U : Set (Space n)} {order J jets jetsBranch broad d : ℕ} {ρ branchRadius : ℝ}
    (branch : Xw.square.BranchTestJetsIn Gx.room Gx.wide (J + 2) U jetsBranch branchRadius)
    (orders : order + 3 ≤ J) (rootOrder : broad < J + 3)
    {near room : Set (ComplexSpace (n + q))} {side lead step reserve radius : ℝ}
    (step0 : 0 ≤ step) (stepLead : lead ≤ step) {nonnegative : 0 ≤ reserve} (reserveFits : 16 + step ≤ reserve)
    (safe : (law.working a).controls.safeIntervalLength ≤ 1) (less : Gx.outer < V.power)
    (opened : IsOpen room) (radius0 : 0 < radius)
    (ballFit : ball (Blueprint.complexify (Fin.append b u)) radius ⊆ room)
    (fitRoom : room ⊆ ((near ∩ (law.working a).controls.ordinary.larger) ∩ (law.good a).sweeps.near) ∩
      {z : ComplexSpace (n + q) | (fun j => (z j).re) ∈ V.chart.ordinaryDomain})
    (sweepJet : (law.good a).sweeps.order ≤ (law.working a).controls.jetOrder)
    (sweepTaylor : (law.good a).sweeps.order ≤ (law.working a).controls.taylorOrder) :
    ∃ (near' : Set (ComplexSpace n)) (demand : ℕ), IsOpen near' ∧ Blueprint.complexify b ∈ near' ∧
      ∀ {R : PacketRequest m n k b},
        (WindowServesStartsAt V.chart V.mark order V.power near jets (law.working a).controls side lead ∨
          Nonempty (ReservedColumnService law R near order jets side lead 13 step reserve a)) →
        ∀ {ι : Type} (A : ControlledPacketTests F b R ι)
        (Y : WindowSheetService Gx.graph V (fun φ sign j => pathMark Gx.old S.context.firstBand φ sign j)
          Gx.wide.value (limitJacobian P) ρ (law.working a).controls A (d + 1)),
        TrialControls Gx.graph near' (law.working a).controls side demand R →
        R.backstep + reserve < (law.working a).controls.backstep →
        R.collarWindowConstant ≤ (law.working a).controls.collarWindowConstant →
        Gx.RoomFamily σ A → Gx.RoomBox σ R U → FrameReferences Gx.wideChartCore A →
        ∀ (D : PreparedReferenceData A reserve nonnegative)
          (restriction : R.Refines (R.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right nonnegative))),
          (∀ i, A.test i = (D.reference.test i).weaken restriction) → D.reference.InAngularRooms →
          (∀ i, (D.reference.test i).geometry.sidePower ≤ Gx.outer) →
          ∀ {sheetRadius broadRadius C p : ℝ}, 0 ≤ C →
          RoomFamilySheets S σ.realDomain V.chart Gx.room Gx.wide Gx.centre Gx.old Gx.tag U A
            weight Gx.sidePower (J + 3) broad (d + 1) sheetRadius broadRadius C p 0 →
          Nonempty (PreparedMemberColumnCase law Gx Y) :=
  by
  obtain ⟨near', demand, opened', germ, prepare⟩ :=
    Gx.exists_preparedMemberColumnCase_withSweepOrder law a one anchors σ (d := d) (ρ := ρ)
      (nonnegative := nonnegative) branch orders rootOrder (near := near) (side := side) (jets := jets)
      step0 stepLead reserveFits safe less opened radius0 ballFit fitRoom
  refine ⟨near', demand, opened', germ, ?_⟩
  intro R oldService ι A Y controls clock
  exact prepare (.inl ⟨oldService.imp (fun start => ⟨start, clock⟩) id, sweepJet, sweepTaylor⟩) A Y controls

#print axioms Hilbert16.CleanRoom.SheetGraph.exists_preparedMemberColumnCase_withSweepOrder
#print axioms Hilbert16.CleanRoom.SheetGraph.exists_preparedMemberColumnCase

end Hilbert16.CleanRoom.Series

#print axioms Hilbert16.CleanRoom.SheetGraph.exists_preparedMemberColumnCase_in_class
