import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.PreparedRoomWindowGaps
import Hilbert16.CleanRoom.Calculus.PulledCore
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomFamily
import Hilbert16.CleanRoom.Calculus.RoomServing
import Hilbert16.CleanRoom.Calculus.RoomTrials
import Hilbert16.CleanRoom.Calculus.ScheduledCommonBackgrounds
import Hilbert16.CleanRoom.Calculus.ScheduledCommonGaps
import Hilbert16.CleanRoom.Calculus.ScheduledCommonPoints
import Hilbert16.CleanRoom.Calculus.ScheduledFrameRooms
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedBandJets
import Hilbert16.CleanRoom.Calculus.SolvedWindowByOrder
import Hilbert16.CleanRoom.Calculus.SolvedWindowFrameClass
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.WideSlotChart
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowBoundedOrders
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowRoomTrials
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.RealInputs
import Hilbert16.CleanRoom.Tools.JointLawLocalWindowLift
/-! # The common frame service for the solved chart

The gap room gives a ball in the real ordinary coordinates. Intersect
it with the neighborhood of the pulled back backgrounds. Only the
number of jets needs a maximum through the requested orders.
Source: `03-separation.tex:91–147`, `04-calculus.tex:46–77,223–241,663–694,795–869,927–1004`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.SheetGraph

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination JointGrowth

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {W : WideChart S.context} {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}

set_option maxHeartbeats 2600000 in
theorem commonFrame_of_gaps (G : SheetGraph X L weight) (weight0 : 0 ≤ weight)
    (σ : G.SheetRoom) {Z : PacketCore G.graph.Lift F n b} (slot : G.RoomSlot σ Z)
    (bgCover : ∀ sign j l, LocalLiftedInclusion (solvedBackgrounds G sign j l) (Z.background sign j l))
    (logCover : ∀ sign j l, LocalLiftedInclusion (solvedLogarithms G sign j l) (Z.logarithm sign j l))
    (gaps : G.CommonGaps σ) {nearP : Set (ComplexSpace n)} (localRoom : RealNeighbourhood Z nearP)
    (bounds : ∀ J, WindowBackgroundsIn Z nearP J)
    {C : PacketCore G.graph.Lift F n b} (chart : ServedChart C) (frame : chart.chart = Z)
    (marks : chart.mark = fun φ sign j => pathMark G.old S.context.firstBand φ sign j)
    (identifies : chart.order = 7) (power : chart.power ≤ 2 + (min 4 G.outer - 2) / 3) :
    ∃ U, CommonFrameRooms chart U := by
  classical
  obtain ⟨cap, V, cap0, opened, germ, through⟩ := gaps
  let realPart : ComplexSpace n → Space n := fun y i => (y i).re
  have realContinuous : Continuous realPart := continuous_pi fun i => Complex.continuous_re.comp (continuous_apply i)
  have germ' : Blueprint.complexify b ∈ realPart ⁻¹' (V ∩ σ.ordinary) := ⟨germ, σ.ordinary_contains⟩
  obtain ⟨radius, radius0, fit⟩ :=
    Metric.isOpen_iff.mp ((opened.inter σ.ordinary_open).preimage realContinuous) _ germ'
  let ρ := radius / 2
  have ρ0 : 0 < ρ := half_pos radius0
  have twice : 2 * ρ = radius := by dsimp [ρ]; ring
  have roomInside (x : Space n) (inside : Blueprint.complexify x ∈ (concentricRoom b ρ0).larger) :
      x ∈ V ∩ σ.ordinary := by
    change Blueprint.complexify x ∈ Metric.ball (Blueprint.complexify b) (2 * ρ) at inside
    rw [twice] at inside
    exact fit inside
  have ordinaryGerm : Blueprint.complexify b ∈ (concentricRoom b ρ0).larger :=
    (concentricRoom b ρ0).closure_inside (subset_closure (concentricRoom b ρ0).contains_germ)
  refine ⟨nearP ∩ (concentricRoom b ρ0).larger, ?_⟩
  unfold CommonFrameRooms
  rw [frame, marks, identifies]
  refine ⟨⟨localRoom.opened.inter (concentricRoom b ρ0).larger_open, ⟨localRoom.contains, ordinaryGerm⟩,
    fun x hx => localRoom.real x hx.1⟩, fun J => (bounds J).on_subset inter_subset_left,
    G.firstRayDepth Z, cap, cap0, fun B => ?_⟩
  choose reserve reserve0 join jetsG lead lead0 join0 classes using through
  let order (j t : ℕ) := max j (jetsG t) + max t (jetsG t) + max 24 t + 7
  let jetsAt (i : Fin (B + 1) × Fin (B + 1)) :=
    max (max (bounds (order i.1.val i.2.val + 1)).jets 2) (max 2 (order i.1.val i.2.val))
  refine ⟨Finset.univ.sup jetsAt, fun p low high Q jet taylor angles => ?_⟩
  obtain ⟨angle, actual⟩ := classes Q.taylorOrder Q rfl angles
  let i : Fin (B + 1) × Fin (B + 1) := (⟨Q.jetOrder, Nat.lt_succ_of_le jet⟩, ⟨Q.taylorOrder, Nat.lt_succ_of_le taylor⟩)
  have service := G.roomChart_windowServesWithPreparedCut S.contextData.regime weight0 σ slot bgCover logCover
    low (high.trans power) Q (lead0 Q.taylorOrder) (reserve0 Q.taylorOrder)
    (fun j => ⟨join0 Q.taylorOrder j, angle j⟩) actual ρ0 roomInside (bounds _)
  exact service.restrict_room_raise_jets subset_rfl (Finset.le_sup (f := jetsAt) (Finset.mem_univ i))

theorem commonSolvedFrame {V : ServedChart S.context} {Y : WideSquare S V.toWideChart}
    (G : SheetGraph Y L weight) (weight0 : 0 ≤ weight) {near : Set (ComplexSpace (n + q))}
    (fixed : CommonFrameRooms V near) (points : Y.square.CommonPointReads)
    (mark : G.old = V.mark) (wide : G.power = V.power) (order : V.order ≤ G.order)
    (plan : G.CommonSheets G.wideSheetRoom)
    {C : PacketCore G.graph.Lift F n b} (chart : ServedChart C) (frame : chart.chart = G.wideChartCore)
    (marks : chart.mark = fun φ sign j => pathMark G.old S.context.firstBand φ sign j)
    (identifies : chart.order = 7) (power : chart.power ≤ 2 + (min 4 G.outer - 2) / 3) :
    ∃ U, CommonFrameRooms chart U := by
  have gaps := G.commonGaps G.wideSheetRoom fixed points mark wide order plan
  obtain ⟨U, real, bounds⟩ := G.commonBackgrounds points G.wideChartCore_roomSlot fixed.1 fixed.2.1
  refine G.commonFrame_of_gaps weight0 G.wideSheetRoom G.wideChartCore_roomSlot ?_ ?_
    gaps real bounds chart frame marks identifies power
  · intro sign j l
    unfold solvedBackgrounds
    exact Stage.LocalLiftedInclusion.self _
  · intro sign j l
    unfold solvedLogarithms
    exact Stage.LocalLiftedInclusion.self _

#print axioms commonFrame_of_gaps
#print axioms commonSolvedFrame

end Hilbert16.CleanRoom.SheetGraph
