import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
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
import Hilbert16.CleanRoom.Calculus.PairedSweepService
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PreparedColumnCurve
import Hilbert16.CleanRoom.Calculus.PreparedColumnRoom
import Hilbert16.CleanRoom.Calculus.PreparedFreeClockOrder
import Hilbert16.CleanRoom.Calculus.PreparedMemberColumnCase
import Hilbert16.CleanRoom.Calculus.PreparedMemberColumnData
import Hilbert16.CleanRoom.Calculus.PreparedMemberHigherSelection
import Hilbert16.CleanRoom.Calculus.PreparedReferenceData
import Hilbert16.CleanRoom.Calculus.PreparedSheetService
import Hilbert16.CleanRoom.Calculus.PreparedSquareSheetTrialsReserve
import Hilbert16.CleanRoom.Calculus.PreparedTrialTubesInRoom
import Hilbert16.CleanRoom.Calculus.RequestSweepOrder
import Hilbert16.CleanRoom.Calculus.RoomFamily
import Hilbert16.CleanRoom.Calculus.RoomFamilySheets
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedClosedTrialRoom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TerminalBounds
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.TrialControls
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideSlotChart
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowServingReads
import Hilbert16.CleanRoom.Calculus.WindowSheetService
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # The common sheet trial room before admission reserves -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom


open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.Series
open scoped Topology

variable {Tag T₀ : Type} {m n n₀ k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q} {b₀ : Space n₀}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {C₀ : PacketCore T₀ F n₀ b₀} {V : ServedChart S.context} {X : WideSquare S V.toWideChart}
  {L : OrdinaryImplicitLimit P} {weight : ℝ} {O : PacketRequest m (n + q) k (Fin.append b u)}
  {near room : Set (ComplexSpace (n + q))} {depth : RayDepth V.chart}
  {order jets J jets₂ broad M : ℕ} {U : Set (Space n)}
  {side frameLead ρ ρ₀ radius : ℝ}

/-- Fix the ordinary room and derivative order before choosing the earlier
intervals of the old trials and of the incoming family. Their literal
readings serve the same marked roots and interpolation segments. The
new ordinary neighbourhood is given by the limiting graph preimage.
Source: `04-calculus.tex:34–77,223–241,795–855,889–977`. -/
theorem SheetGraph.exists_reserved_sheetService_atLimitPreimage (G : SheetGraph X L weight)
    (old : G.old = V.mark) (σ : G.SheetRoom)
    (anchors : PacketRegimeWitness C₀) (branch : X.square.BranchTestJetsIn G.room G.wide (J + 2) U jets₂ ρ₀)
    (shape : LeftSlack.BlockShape F) (orders : order ≤ J) (orderLarge : m + 6 ≤ order)
    {trialPower : ℝ} (less : trialPower < V.power) (rootOrder : broad < J + 3) (radius0 : 0 < radius) :
    ∃ κ : ℝ, 0 < κ ∧
      let near' := ball (Blueprint.complexify b) κ ∩
        (L.complexDomain ∩ L.complexInput ⁻¹' ball (Blueprint.complexify (Fin.append b u)) (radius / 3))
      IsOpen near' ∧ Blueprint.complexify b ∈ near' ∧
      ∀ {step oldReserve reserve : ℝ}, 0 ≤ step →
        ∀ (old0 : 0 ≤ oldReserve) (nonnegative : 0 ≤ reserve), step + oldReserve + 4 ≤ reserve →
      ∀ {O : PacketRequest m (n + q) k (Fin.append b u)} {side frameLead sideFloor : ℝ},
        (fitBack : O.Refines ((O.raiseSideWeight sideFloor).withBackstep (O.backstep + oldReserve) (le_add_of_nonneg_right old0))) →
        WindowServesRoomsAt V.chart V.mark order V.power near depth jets
          ((O.raiseSideWeight sideFloor).withBackstep (O.backstep + oldReserve) (le_add_of_nonneg_right old0)) side frameLead → frameLead ≤ step →
        ball (Blueprint.complexify (Fin.append b u)) radius ⊆
          ((room ∩ near) ∩ (O.ordinary.larger ∩ ball (Blueprint.complexify (Fin.append b u)) ρ)) ∩
            {z : ComplexSpace (n + q) | (fun j => (z j).re) ∈ V.chart.ordinaryDomain} →
      ∀ {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι)
        (D : PreparedReferenceData A reserve nonnegative)
        (reads : R.Refines (R.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right nonnegative))),
        (∀ i, A.test i = (D.reference.test i).weaken reads) →
        TrialControls G.graph near' O side (max (max jets₂ (J + 2)) jets) R → G.RoomFamily σ A → RoomBox σ R U → D.reference.InAngularRooms →
        (∀ i, (D.reference.test i).geometry.sidePower ≤ trialPower) →
        ∀ {C p broadRadius : ℝ}, 0 ≤ C →
        RoomFamilySheets S σ.realDomain V.chart G.room G.wide G.centre G.old G.tag U A
          weight G.sidePower (J + 3) broad M ρ broadRadius C p 0 →
        ∃ (Y : WindowSheetService G.graph V (fun φ sign j => pathMark G.old S.context.firstBand φ sign j)
          G.wide.value (limitJacobian P) ρ O A M)
          (Z : WindowFrameTrials V.chart room order (D.reference.reindex Y.member))
          (long : WindowFrameServing V.chart V.mark V.power
            ((O.raiseSideWeight sideFloor).withBackstep (O.backstep + oldReserve) (le_add_of_nonneg_right old0)) Z),
          FloorAfterStarts long.actual ∧ Y.serving.actual = long.actual.weaken fitBack rfl ∧
          (∀ a, Z.sign a = Y.trials.sign a ∧ Z.band a = Y.trials.band a ∧ Z.point a = Y.trials.point a ∧ Z.input a = Y.trials.input a) ∧
          Z.box ⊆ ball (Blueprint.complexify (Fin.append b u)) radius ∧
          (∀ a, (long.actual.test a).geometry.commonStart = (Y.serving.actual.test a).geometry.commonStart - oldReserve) ∧
          (∀ a, ExplicitRulesTo (long.actual.test a).path
            ((long.actual.test a).workingAnchor - (O.backstep + oldReserve))) := by
  obtain ⟨κ, κ0, opened, contains, read⟩ := G.exists_prepared_readRoom_atLimitPreimage σ radius0
  refine ⟨κ, κ0, opened, contains, ?_⟩
  intro step oldReserve reserve step0 old0 nonnegative enough
  intro O side frameLead sideFloor fitBack service stepLead fit R ι A D reads literal controls fam fits
    angular powers C p broadRadius C0 sheets
  obtain ⟨Hroom, commonRoom, roomAt⟩ := read fam fits controls.close
  have path (i : ι) : (A.test i).path = (D.reference.test i).path := by
    rw [literal i]
    rfl
  have edges (i : ι) (sign : Bool) (p : Fin m) (t : ℝ) :
      ((A.test i).geometry.room sign p).good t - ((A.test i).geometry.room sign p).collarWidth t =
      ((D.reference.test i).geometry.room sign p).good t - ((D.reference.test i).geometry.room sign p).collarWidth t := by
    rw [literal i]
    rfl
  obtain ⟨demand, fixed, select⟩ := exists_reserved_square_sheetTrials
    (room := room) (near := near) (depth := depth) (jets := jets) (ρ := ρ) (nonnegative := nonnegative)
    anchors G.room G.wide branch shape orders step0 old0 enough less radius0
  subst demand
  obtain ⟨H, ν, member, Y, served, Z, long, common, hasFloor, cut, same, longBox, starts, box, trialAt, column, covers⟩ :=
    select fitBack service stepLead fit A D ((le_max_left _ _).trans controls.jets_le) ((le_max_left _ _).trans controls.taylor_le)
      ((le_max_right _ _).trans controls.jets_le) ((le_max_right _ _).trans controls.taylor_le)
      controls.side_le controls.ceilings controls.backstep_lt.le angular powers path edges fam.tuned fam.taylor Hroom commonRoom C C0
  let E := G.sheetServiceAtCut old σ sheets rootOrder C0
    member orderLarge Y served box column commonRoom roomAt ⟨H, common, covers⟩
  refine ⟨E, Z, long, hasFloor, cut, same, longBox, starts, fun a => ?_⟩
  have explicit := D.explicitAtCut (member a)
  exact long.explicitRules a explicit (fun l =>
    FreePath.monotoneOn_freeReferenceLog _ explicit.tuned.follows l)

/-- At the actual earlier cut, a fitted probe supplies the square's
reserved primary sheet service. The probe and the ready-centre
receipt come from the caller, and the same marked trials are read
at the working cut.
Source: `04-calculus.tex:42–77,795–855,889–977`. -/
theorem SheetGraph.exists_reserved_sheetService_onProbe (G : SheetGraph X L weight)
    (old : G.old = V.mark) (σ : G.SheetRoom)
    (anchors : PacketRegimeWitness C₀) (branch : X.square.BranchTestJetsIn G.room G.wide (J + 2) U jets₂ ρ₀)
    (shape : LeftSlack.BlockShape F) (orders : order ≤ J) (orderLarge : m + 6 ≤ order)
    {trialPower : ℝ} (less : trialPower < V.power) (rootOrder : broad < J + 3)
    (probe : OrdinaryRoom (n + q) (Fin.append b u)) :
      ∀ {step oldReserve reserve : ℝ}, 0 ≤ step →
        ∀ (old0 : 0 ≤ oldReserve) (nonnegative : 0 ≤ reserve), step + oldReserve + 4 ≤ reserve →
      ∀ {O : PacketRequest m (n + q) k (Fin.append b u)} {side frameLead sideFloor : ℝ},
        (fitBack : O.Refines ((O.raiseSideWeight sideFloor).withBackstep (O.backstep + oldReserve) (le_add_of_nonneg_right old0))) →
        WindowServesRoomsAt V.chart V.mark order V.power near depth jets
          ((O.raiseSideWeight sideFloor).withBackstep (O.backstep + oldReserve) (le_add_of_nonneg_right old0)) side frameLead → frameLead ≤ step →
        closure probe.larger ⊆
          ((room ∩ near) ∩ (O.ordinary.larger ∩ ball (Blueprint.complexify (Fin.append b u)) ρ)) ∩
            {z : ComplexSpace (n + q) | (fun j => (z j).re) ∈ V.chart.ordinaryDomain} →
      ∀ {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι)
        (D : PreparedReferenceData A reserve nonnegative)
        (reads : R.Refines (R.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right nonnegative))),
        (∀ i, A.test i = (D.reference.test i).weaken reads) →
        ∀ {near' : Set (ComplexSpace n)},
        TrialControls G.graph near' O side (max (max jets₂ (J + 2)) jets) R → G.RoomFamily σ A →
        (∃ H : RateThreshold m, CommonFar A H ∧
          ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z →
            H.Ready (A.test i).path z.re →
            BranchColumn V.chart G.room G.wide U (A.test i) z.re ∧
            packetRealSourcePath (A.test i) z.re ∈ σ.realDomain ∧
            Blueprint.complexify (Fin.append ((A.test i).ordinary.real_reference z.re)
              (G.wide.value (packetRealSourcePath (A.test i) z.re))) ∈ probe.smaller) →
        D.reference.InAngularRooms →
        (∀ i, (D.reference.test i).geometry.sidePower ≤ trialPower) →
        ∀ {C p broadRadius : ℝ}, 0 ≤ C →
        RoomFamilySheets S σ.realDomain V.chart G.room G.wide G.centre G.old G.tag U A
          weight G.sidePower (J + 3) broad M ρ broadRadius C p 0 →
        ∃ (Y : WindowSheetService G.graph V (fun φ sign j => pathMark G.old S.context.firstBand φ sign j)
          G.wide.value (limitJacobian P) ρ O A M)
          (Z : WindowFrameTrials V.chart room order (D.reference.reindex Y.member))
          (long : WindowFrameServing V.chart V.mark V.power
            ((O.raiseSideWeight sideFloor).withBackstep (O.backstep + oldReserve) (le_add_of_nonneg_right old0)) Z),
          FloorAfterStarts long.actual ∧ Y.serving.actual = long.actual.weaken fitBack rfl ∧
          (∀ a, Z.sign a = Y.trials.sign a ∧ Z.band a = Y.trials.band a ∧ Z.point a = Y.trials.point a ∧ Z.input a = Y.trials.input a) ∧
          Z.box ⊆ closure probe.larger ∧
          (∀ a, (long.actual.test a).geometry.commonStart = (Y.serving.actual.test a).geometry.commonStart - oldReserve) ∧
          (∀ a, ExplicitRulesTo (long.actual.test a).path
            ((long.actual.test a).workingAnchor - (O.backstep + oldReserve))) := by
  intro step oldReserve reserve step0 old0 nonnegative enough
  intro O side frameLead sideFloor fitBack service stepLead fit R ι A D reads literal nearRead controls fam read
    angular powers C p broadRadius C0 sheets
  obtain ⟨Hroom, commonRoom, roomAt⟩ := read
  have path (i : ι) : (A.test i).path = (D.reference.test i).path := by
    rw [literal i]
    rfl
  have edges (i : ι) (sign : Bool) (p : Fin m) (t : ℝ) :
      ((A.test i).geometry.room sign p).good t - ((A.test i).geometry.room sign p).collarWidth t =
      ((D.reference.test i).geometry.room sign p).good t - ((D.reference.test i).geometry.room sign p).collarWidth t := by
    rw [literal i]
    rfl
  obtain ⟨demand, fixed, select⟩ := exists_reserved_square_sheetTrials_onRoom
    (room := room) (near := near) (depth := depth) (jets := jets) (ρ := ρ) (nonnegative := nonnegative)
    anchors G.room G.wide branch shape orders step0 old0 enough less probe
  subst demand
  obtain ⟨H, ν, member, Y, served, Z, long, common, hasFloor, cut, same, longBox, starts, box, trialAt, column, covers⟩ :=
    select fitBack service stepLead fit A D ((le_max_left _ _).trans controls.jets_le) ((le_max_left _ _).trans controls.taylor_le)
      ((le_max_right _ _).trans controls.jets_le) ((le_max_right _ _).trans controls.taylor_le)
      controls.side_le controls.ceilings controls.backstep_lt.le angular powers path edges fam.tuned fam.taylor Hroom commonRoom C C0
  let E := G.sheetServiceAtCutOn old σ sheets rootOrder C0
    member orderLarge Y served box column commonRoom roomAt ⟨H, common, covers⟩
  refine ⟨E, Z, long, hasFloor, cut, same, longBox, starts, fun a => ?_⟩
  have explicit := D.explicitAtCut (member a)
  exact long.explicitRules a explicit (fun l =>
    FreePath.monotoneOn_freeReferenceLog _ explicit.tuned.follows l)

#print axioms SheetGraph.exists_reserved_sheetService_onProbe

/-- The selected earlier probe and primary chart trials for a compact
caller fit inside its supplied convex ambient. The actual marked trial
family has the same inputs on the two prescribed cuts.
Source: `04-calculus.tex:42–77,795–855,889–977`. -/
theorem SheetGraph.exists_reserved_sheetService_atCompactCaller (G : SheetGraph X L weight)
    (old : G.old = V.mark) (σ : G.SheetRoom)
    (anchors : PacketRegimeWitness C₀) (branch : X.square.BranchTestJetsIn G.room G.wide (J + 2) U jets₂ ρ₀)
    (shape : LeftSlack.BlockShape F) (orders : order ≤ J) (orderLarge : m + 6 ≤ order)
    {trialPower : ℝ} (less : trialPower < V.power) (rootOrder : broad < J + 3) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ {ambient : Set (ComplexSpace (n + q))}, IsOpen ambient → Convex ℝ ambient →
      ∀ {step oldReserve reserve : ℝ}, 0 ≤ step →
        ∀ (old0 : 0 ≤ oldReserve) (nonnegative : 0 ≤ reserve), step + oldReserve + 4 ≤ reserve →
      ∀ {O : PacketRequest m (n + q) k (Fin.append b u)} {side frameLead sideFloor : ℝ},
        (fitBack : O.Refines ((O.raiseSideWeight sideFloor).withBackstep (O.backstep + oldReserve) (le_add_of_nonneg_right old0))) →
        WindowServesRoomsAt V.chart V.mark order V.power near depth jets
          ((O.raiseSideWeight sideFloor).withBackstep (O.backstep + oldReserve) (le_add_of_nonneg_right old0)) side frameLead → frameLead ≤ step →
        ambient ⊆
          ((room ∩ near) ∩ (O.ordinary.larger ∩ ball (Blueprint.complexify (Fin.append b u)) ρ)) ∩
            {z : ComplexSpace (n + q) | (fun j => (z j).re) ∈ V.chart.ordinaryDomain} →
      ∀ {R : PacketRequest m n k b},
        closure R.ordinary.larger ⊆ ball (Blueprint.complexify b) κ ∩
          (L.complexDomain ∩ L.complexInput ⁻¹' ambient) →
        ∃ probe : OrdinaryRoom (n + q) (Fin.append b u), closure probe.larger ⊆ ambient ∧
          ∀ {ι : Type} (A : ControlledPacketTests F b R ι)
            (D : PreparedReferenceData A reserve nonnegative)
            (reads : R.Refines (R.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right nonnegative))),
            (∀ i, A.test i = (D.reference.test i).weaken reads) →
            ∀ {near' : Set (ComplexSpace n)},
            TrialControls G.graph near' O side (max (max jets₂ (J + 2)) jets) R → G.RoomFamily σ A →
            G.RoomBox σ R U →
            D.reference.InAngularRooms →
            (∀ i, (D.reference.test i).geometry.sidePower ≤ trialPower) →
            ∀ {C p broadRadius : ℝ}, 0 ≤ C →
            RoomFamilySheets S σ.realDomain V.chart G.room G.wide G.centre G.old G.tag U A
              weight G.sidePower (J + 3) broad M ρ broadRadius C p 0 →
            ∃ (Y : WindowSheetService G.graph V (fun φ sign j => pathMark G.old S.context.firstBand φ sign j)
              G.wide.value (limitJacobian P) ρ O A M)
              (Z : WindowFrameTrials V.chart room order (D.reference.reindex Y.member))
              (long : WindowFrameServing V.chart V.mark V.power
                ((O.raiseSideWeight sideFloor).withBackstep (O.backstep + oldReserve) (le_add_of_nonneg_right old0)) Z),
              FloorAfterStarts long.actual ∧ Y.serving.actual = long.actual.weaken fitBack rfl ∧
              (∀ a, Z.sign a = Y.trials.sign a ∧ Z.band a = Y.trials.band a ∧ Z.point a = Y.trials.point a ∧ Z.input a = Y.trials.input a) ∧
              Z.box ⊆ closure probe.larger ∧
              (∀ a, (long.actual.test a).geometry.commonStart = (Y.serving.actual.test a).geometry.commonStart - oldReserve) ∧
              (∀ a, ExplicitRulesTo (long.actual.test a).path
                ((long.actual.test a).workingAnchor - (O.backstep + oldReserve))) := by
  obtain ⟨κ, κ0, pick⟩ := G.exists_preparedProbe_aroundCaller σ
  refine ⟨κ, κ0, ?_⟩
  intro ambient opened convex step oldReserve reserve step0 old0 nonnegative enough
  intro O side frameLead sideFloor fitBack service stepLead fit R callerFit
  obtain ⟨probe, probeFit, trialRead⟩ := pick opened convex (R := R) callerFit
  refine ⟨probe, probeFit, ?_⟩
  intro ι A D reads literal region controls fam roomBox angular powers C p broadRadius C0 sheets
  obtain ⟨Y, Z, long, floor, cut, same, inProbe, starts, explicit⟩ :=
    G.exists_reserved_sheetService_onProbe (room := room) (near := near) (depth := depth) (jets := jets)
      (ρ := ρ) (M := M) old σ anchors branch shape orders orderLarge less rootOrder probe
      step0 old0 nonnegative enough fitBack service stepLead (probeFit.trans fit) A D reads literal
      controls fam (trialRead fam roomBox) angular powers C0 sheets
  exact ⟨Y, Z, long, floor, cut, same, inProbe, starts, explicit⟩

#print axioms SheetGraph.exists_reserved_sheetService_atCompactCaller

/-- Fix the ordinary room and derivative order before choosing the earlier
intervals of the old trials and of the incoming family. Their literal
readings serve the same marked roots and interpolation segments.
Source: `04-calculus.tex:34–77,223–241,795–855,889–977`. -/
theorem SheetGraph.exists_reserved_sheetService_afterRoom (G : SheetGraph X L weight)
    (old : G.old = V.mark) (σ : G.SheetRoom)
    (anchors : PacketRegimeWitness C₀) (branch : X.square.BranchTestJetsIn G.room G.wide (J + 2) U jets₂ ρ₀)
    (shape : LeftSlack.BlockShape F) (orders : order ≤ J) (orderLarge : m + 6 ≤ order)
    {trialPower : ℝ} (less : trialPower < V.power) (rootOrder : broad < J + 3) (radius0 : 0 < radius) :
    ∃ near' : Set (ComplexSpace n), IsOpen near' ∧ Blueprint.complexify b ∈ near' ∧
      ∀ {step oldReserve reserve : ℝ}, 0 ≤ step →
        ∀ (old0 : 0 ≤ oldReserve) (nonnegative : 0 ≤ reserve), step + oldReserve + 4 ≤ reserve →
      ∀ {O : PacketRequest m (n + q) k (Fin.append b u)} {side frameLead sideFloor : ℝ},
        (fitBack : O.Refines ((O.raiseSideWeight sideFloor).withBackstep (O.backstep + oldReserve) (le_add_of_nonneg_right old0))) →
        WindowServesRoomsAt V.chart V.mark order V.power near depth jets
          ((O.raiseSideWeight sideFloor).withBackstep (O.backstep + oldReserve) (le_add_of_nonneg_right old0)) side frameLead → frameLead ≤ step →
        ball (Blueprint.complexify (Fin.append b u)) radius ⊆
          ((room ∩ near) ∩ (O.ordinary.larger ∩ ball (Blueprint.complexify (Fin.append b u)) ρ)) ∩
            {z : ComplexSpace (n + q) | (fun j => (z j).re) ∈ V.chart.ordinaryDomain} →
      ∀ {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι)
        (D : PreparedReferenceData A reserve nonnegative)
        (reads : R.Refines (R.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right nonnegative))),
        (∀ i, A.test i = (D.reference.test i).weaken reads) →
        TrialControls G.graph near' O side (max (max jets₂ (J + 2)) jets) R → G.RoomFamily σ A → RoomBox σ R U → D.reference.InAngularRooms →
        (∀ i, (D.reference.test i).geometry.sidePower ≤ trialPower) →
        ∀ {C p broadRadius : ℝ}, 0 ≤ C →
        RoomFamilySheets S σ.realDomain V.chart G.room G.wide G.centre G.old G.tag U A
          weight G.sidePower (J + 3) broad M ρ broadRadius C p 0 →
        ∃ (Y : WindowSheetService G.graph V (fun φ sign j => pathMark G.old S.context.firstBand φ sign j)
          G.wide.value (limitJacobian P) ρ O A M)
          (Z : WindowFrameTrials V.chart room order (D.reference.reindex Y.member))
          (long : WindowFrameServing V.chart V.mark V.power
            ((O.raiseSideWeight sideFloor).withBackstep (O.backstep + oldReserve) (le_add_of_nonneg_right old0)) Z),
          FloorAfterStarts long.actual ∧ Y.serving.actual = long.actual.weaken fitBack rfl ∧
          (∀ a, Z.sign a = Y.trials.sign a ∧ Z.band a = Y.trials.band a ∧ Z.point a = Y.trials.point a ∧ Z.input a = Y.trials.input a) ∧
          Z.box ⊆ ball (Blueprint.complexify (Fin.append b u)) radius ∧
          (∀ a, (long.actual.test a).geometry.commonStart = (Y.serving.actual.test a).geometry.commonStart - oldReserve) ∧
          (∀ a, ExplicitRulesTo (long.actual.test a).path
            ((long.actual.test a).workingAnchor - (O.backstep + oldReserve))) := by
  obtain ⟨κ, _, opened, germ, serve⟩ :=
    G.exists_reserved_sheetService_atLimitPreimage (room := room) (near := near) (depth := depth)
      (jets := jets) (ρ := ρ) (M := M) old σ anchors branch shape orders orderLarge less rootOrder radius0
  exact ⟨_, opened, germ, serve⟩

#print axioms SheetGraph.exists_reserved_sheetService_atLimitPreimage

end Hilbert16.CleanRoom

namespace Hilbert16.CleanRoom.Series

section Paired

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
theorem _root_.Hilbert16.CleanRoom.SheetGraph.exists_preparedMemberColumnCase_afterRoom
    (Gx : SheetGraph Xw L weight) (law : ListAnswers (V.restrict frameCut) old g)
    (one : Xw.square.OneRoomReads) (anchors : PacketRegimeWitness C₀) (σ : Gx.SheetRoom)
    {U : Set (Space n)} {order J jets jetsBranch broad d : ℕ} {ρ branchRadius : ℝ}
    (branch : Xw.square.BranchTestJetsIn Gx.room Gx.wide (J + 2) U jetsBranch branchRadius)
    (orders : order + 3 ≤ J) (rootOrder : broad < J + 3)
    {near room : Set (ComplexSpace (n + q))} {radius : ℝ}
    {trialPower : ℝ} (less : trialPower < V.power)
    (opened : IsOpen room) (radius0 : 0 < radius)
    (ballFit : ball (Blueprint.complexify (Fin.append b u)) radius ⊆ room) :
    ∃ (near' : Set (ComplexSpace n)) (demand : ℕ), IsOpen near' ∧ Blueprint.complexify b ∈ near' ∧
      demand = max (order + 4) (max jets (max jetsBranch (J + 2))) ∧
      ∀ {lead step reserve : ℝ}, 0 ≤ step → lead ≤ step →
        ∀ {nonnegative : 0 ≤ reserve}, 16 + step ≤ reserve →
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
          (∀ i, (D.reference.test i).geometry.sidePower ≤ trialPower) →
          ∀ {sheetRadius broadRadius C p : ℝ}, 0 ≤ C →
          RoomFamilySheets S σ.realDomain V.chart Gx.room Gx.wide Gx.centre Gx.old Gx.tag U A
            weight Gx.sidePower (J + 3) broad (d + 1) sheetRadius broadRadius C p 0 →
          Nonempty (PreparedMemberColumnCase law Gx Y) := by
  obtain ⟨near', openNear, germ, geometry⟩ :=
    Gx.exists_prepared_column_geometry (C₁ := Gx.wideChartCore) one anchors σ order radius0
  let demand := max (order + 4) (max jets (max jetsBranch (J + 2)))
  refine ⟨near', demand, openNear, germ, rfl, ?_⟩
  intro lead step reserve step0 stepLead nonnegative reserveFits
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
    trialPower := trialPower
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
and the paired sweep at every reply.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:42–77,795–869`.
-/
theorem _root_.Hilbert16.CleanRoom.SheetGraph.exists_prepared_member_trials_beforeReserves
    (Gx : SheetGraph Xw L weight) (oldMark : Gx.old = V.mark)
    (one : Xw.square.OneRoomReads) (anchors : PacketRegimeWitness C₀) (σ : Gx.SheetRoom)
    {U : Set (Space n)} {order J jets jetsBranch broad d : ℕ} {ρ branchRadius : ℝ}
    (branch : Xw.square.BranchTestJetsIn Gx.room Gx.wide (J + 2) U jetsBranch branchRadius)
    (orders : order + 3 ≤ J) (rootOrder : broad < J + 3) (orderLarge : m + 6 ≤ order)
    {near room : Set (ComplexSpace (n + q))} {depth : RayDepth V.chart}
    (cleanupOrder : ℕ) {frameLead columnLead radius : ℝ}
    {trialPower : ℝ} (less : trialPower < V.power)
    (opened : IsOpen room) (radius0 : 0 < radius) (ballFit : ball (Blueprint.complexify (Fin.append b u)) radius ⊆ room)
    (sameRoom : ball (Blueprint.complexify (Fin.append b u)) radius ⊆ ball (Blueprint.complexify (Fin.append b u)) ρ) :
    ∃ (near' : Set (ComplexSpace n)) (demand : ℕ), IsOpen near' ∧ Blueprint.complexify b ∈ near' ∧
      demand = max (max (max jetsBranch (J + 2)) jets) (max (order + 4) (max jets (max jetsBranch (J + 2)))) ∧
      ∀ {step oldReserve reserve : ℝ}, 0 ≤ step → frameLead ≤ step → columnLead ≤ step →
        ∀ (old0 : 0 ≤ oldReserve) (nonnegative : 0 ≤ reserve),
          step + oldReserve + 4 ≤ reserve → 16 + step ≤ reserve →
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
          D.reference.InAngularRooms → (∀ i, (D.reference.test i).geometry.sidePower ≤ trialPower) →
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
  obtain ⟨primary, openPrimary, germPrimary, select⟩ :=
    Gx.exists_reserved_sheetService_afterRoom (M := d + 1)
      (room := room) (near := near) (depth := depth) (jets := jets) (ρ := ρ)
      oldMark σ anchors branch shape (show order ≤ J by omega) orderLarge less rootOrder radius0
  obtain ⟨paired, jPaired, openPaired, germPaired, pairedOrder, prepare⟩ :=
    Gx.exists_preparedMemberColumnCase_afterRoom law one anchors σ (d := d) (ρ := ρ)
      branch orders rootOrder (near := near) (jets := jets) less opened radius0 ballFit
  let jPrimary := max (max jetsBranch (J + 2)) jets
  refine ⟨primary ∩ paired, max jPrimary jPaired, openPrimary.inter openPaired, ⟨germPrimary, germPaired⟩,
    congrArg (max jPrimary) pairedOrder, ?_⟩
  intro step oldReserve reserve step0 stepMain stepColumns old0 nonnegative reserveMain reserveColumns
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



#print axioms Hilbert16.CleanRoom.SheetGraph.exists_prepared_member_trials_beforeReserves

end Hilbert16.CleanRoom.Series
