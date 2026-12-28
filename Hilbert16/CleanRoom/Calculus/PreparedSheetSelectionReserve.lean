import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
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
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PreparedFreeClockOrder
import Hilbert16.CleanRoom.Calculus.PreparedReferenceData
import Hilbert16.CleanRoom.Calculus.PreparedSheetService
import Hilbert16.CleanRoom.Calculus.PreparedSquareSheetTrialsReserve
import Hilbert16.CleanRoom.Calculus.RoomFamily
import Hilbert16.CleanRoom.Calculus.RoomFamilySheets
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedSheetRoomFit
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TerminalBounds
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.TrialControls
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowServingReads
import Hilbert16.CleanRoom.Calculus.WindowSheetService
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # Selecting the served sheet family

The ordinary room and the order for the trials are chosen first.
The earlier roots of a carried family determine its Taylor ball.
The old chart serves one family through all the required inputs,
including the segments between adjacent roots.
Source: `03-separation.tex:91–147`;
`04-calculus.tex:34–77,795–855,889–977,1060–1084`.
-/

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
  {side frameLead step reserve ρ ρ₀ radius : ℝ} {nonnegative : 0 ≤ reserve}

/-- First choose a room and the jet order of the new family. Its
literal earlier preparation and recorded sheets then pay the one
ordinary reply through every sheet and interpolation segment. -/
theorem SheetGraph.exists_reserved_sheetService (G : SheetGraph X L weight)
    (old : G.old = V.mark) (σ : G.SheetRoom)
    (anchors : PacketRegimeWitness C₀) (branch : X.square.BranchTestJetsIn G.room G.wide (J + 2) U jets₂ ρ₀)
    (shape : LeftSlack.BlockShape F) (orders : order ≤ J) (orderLarge : m + 6 ≤ order)
    (step0 : 0 ≤ step) {oldReserve : ℝ} (old0 : 0 ≤ oldReserve) (enough : step + oldReserve + 4 ≤ reserve)
    (less : G.outer < V.power) (rootOrder : broad < J + 3) (radius0 : 0 < radius) :
    ∃ (near' : Set (ComplexSpace n)) (d : ℕ), IsOpen near' ∧ Blueprint.complexify b ∈ near' ∧
      d = max (max jets₂ (J + 2)) jets ∧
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
        TrialControls G.graph near' O side d R → G.RoomFamily σ A → RoomBox σ R U → D.reference.InAngularRooms →
        (∀ i, (D.reference.test i).geometry.sidePower ≤ G.outer) →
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
  obtain ⟨near', opened, contains, read⟩ := G.exists_prepared_readRoom σ radius0
  obtain ⟨demand, fixed, select⟩ := exists_reserved_square_sheetTrials (room := room) (near := near) anchors G.room G.wide branch
    shape orders step0 old0 enough less radius0 (depth := depth) (jets := jets) (ρ := ρ)
  refine ⟨near', max demand jets, opened, contains, congrArg (fun d => max d jets) fixed, ?_⟩
  intro O side frameLead sideFloor fitBack service stepLead fit R ι A D reads literal controls fam fits angular powers C p broadRadius C0 sheets
  obtain ⟨Hroom, commonRoom, roomAt⟩ := read fam fits (subset_closure.trans controls.close)
  have path (i : ι) : (A.test i).path = (D.reference.test i).path := by
    rw [literal i]
    rfl
  have edges (i : ι) (sign : Bool) (p : Fin m) (t : ℝ) :
      ((A.test i).geometry.room sign p).good t - ((A.test i).geometry.room sign p).collarWidth t =
      ((D.reference.test i).geometry.room sign p).good t - ((D.reference.test i).geometry.room sign p).collarWidth t := by
    rw [literal i]
    rfl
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

#print axioms SheetGraph.exists_reserved_sheetService

end Hilbert16.CleanRoom
