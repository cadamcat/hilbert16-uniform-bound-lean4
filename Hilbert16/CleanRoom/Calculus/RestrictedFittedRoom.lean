import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.NativeWindowFrameClassDefs
import Hilbert16.CleanRoom.Calculus.RestrictedSlotAtMarks
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.RoomServing
import Hilbert16.CleanRoom.Calculus.SelectedWindowEquationSchedule
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedBoundedRoomCompatibility
import Hilbert16.CleanRoom.Calculus.SolvedRestricted
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.WideSlotChart
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
set_option autoImplicit false

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination JointGrowth

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {X : WideSquare S V.toWideChart} {L : OrdinaryImplicitLimit P} {weight : ℝ}

/-- Choose the service room on the actual restricted first-slot chart
for the finite order bound. It can be taken inside the ordinary room
of the selected solved estimates.
Source: `03-separation.tex:91–147`; `04-calculus.tex:46–77,223–241,663–694,905–1004`. -/
theorem frameCutServedChartOfWide_servesFittedRequests [NeZero v]
    (H : SheetGraph X L weight) (weight0 : 0 ≤ weight)
    {raw : Fin v → RealPacketField Tag F (n + q) (Fin.append b u)}
    {near₀ : Set (ComplexSpace (n + q))} {order₀ : ℕ}
    (cut : PacketRestriction S.context (raw 0).core)
    (listed : ListedOn (V.restrict cut) near₀ order₀ fun e => (raw e).core)
    (clean : Fin v → Bool) (positive : ∀ e, clean e = true → (raw e).core.tree.array.IsPositive)
    (wide : ServedChart H.wideChartCore) (chart : wide.chart = H.wideChartCore)
    (marks : wide.mark = fun φ sign j => pathMark H.old S.context.firstBand φ sign j) (order : wide.order = 7)
    {power : ℝ} (low : 2 < power) (high : power ≤ 2 + (min 4 H.outer - 2) / 3)
    {depth : RayDepth V.chart} (frame : NativeWindowFrameClasses V.toWideChart H.old H.order H.power depth)
    (native : ∀ words, NativeWindowEquationSelections S V.toWideChart H.old H.power words)
    (old : ∀ J, ∃ near : Set (ComplexSpace (n + q)), IsOpen near ∧ Blueprint.complexify (Fin.append b u) ∈ near ∧
      WindowBackgroundsIn V.chart near J)
    (bound : ℕ) {ambient : Set (ComplexSpace n)} (ambientOpen : IsOpen ambient)
    (germ : Blueprint.complexify b ∈ ambient) :
    let slot := frameCutServedChartOfWide H cut listed clean positive wide
    ∃ (cap : Fin m → ℝ) (near : Set (ComplexSpace n)) (depth : RayDepth slot.chart),
      (∀ j, 0 < cap j) ∧ near ⊆ ambient ∧ RealNeighbourhood slot.chart near ∧
      SlowBackgroundsIn slot.chart near slot.order ∧
      ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ bound → Q.taylorOrder ≤ bound →
        (∀ j, Q.maximumJoinEpsilon j ≤ cap j) →
        ∃ jets : ℕ, ServesRoomsWith slot.chart slot.mark slot.order power near depth jets Q := by
  obtain ⟨cap, wideNear, cap0, room, backgrounds, serve⟩ :=
    H.wideChartCore_servesThroughOrders low high weight0 frame native old bound
  change ∃ (cap : Fin m → ℝ) (near : Set (ComplexSpace n)) (depth : RayDepth wide.chart),
    (∀ j, 0 < cap j) ∧ near ⊆ ambient ∧ RealNeighbourhood wide.chart near ∧
    SlowBackgroundsIn wide.chart near wide.order ∧
    ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ bound → Q.taylorOrder ≤ bound →
      (∀ j, Q.maximumJoinEpsilon j ≤ cap j) →
      ∃ jets : ℕ, ServesRoomsWith wide.chart wide.mark wide.order power near depth jets Q
  rw [chart, marks, order]
  refine ⟨cap, wideNear ∩ ambient, H.firstRayDepth H.wideChartCore, cap0, inter_subset_right,
    ⟨room.opened.inter ambientOpen, ⟨room.contains, germ⟩, fun x hx => room.real x hx.1⟩,
    backgrounds.mono inter_subset_left, fun Q hj ht below => ?_⟩
  obtain ⟨jets, service⟩ := serve Q hj ht below
  exact ⟨jets, service.mono inter_subset_left⟩

#print axioms frameCutServedChartOfWide_servesFittedRequests

end Hilbert16.CleanRoom.Series
