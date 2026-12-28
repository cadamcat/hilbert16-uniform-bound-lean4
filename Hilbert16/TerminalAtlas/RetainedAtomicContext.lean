import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.Pending.FlagChartExtensionExists
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.TerminalAtlas.InitialChartField
import Hilbert16.TerminalAtlas.InitialChartFieldOf
/-!
# The initial atomic context with its selected chart frame

The context is constructed from one initial field on an ordinary ball inside
the common room. Its full field witness retains the background atlas,
logarithms, principal lift and constant coefficient arrays.
Source: 04-calculus.tex:90–158; 11-counting.tex:838–871.
-/

noncomputable section

namespace Hilbert16.TerminalAtlas

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.RawPacketCovers Hilbert16.RawPackets Hilbert16.OneRateLayers
open scoped Topology

variable {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}

/-- The initial field and ordinary ball retained before forming its atomic
map context. The free room is the given chart's common free room. -/
structure RetainedAtomicContext (H : AtomicFrameChart A) where
  extension : FlagChartExtension H.coordinates
  initial : InitialChartField H.coordinates extension H.roomFree
  ordinary_room : Metric.ball H.point extension.radius ⊆ H.roomOrdinary

/-- Form the atomic context from the same retained field and extension. -/
def RetainedAtomicContext.toMapContext {H : AtomicFrameChart A}
    (Q : RetainedAtomicContext H) : AtomicMapContext H where
  extension := Q.extension
  field := Q.initial.field
  flag := Q.initial.flag
  ordinaryDomain_frame := Q.initial.ordinary_domain
  room := by
    intro x hx
    rw [Q.initial.real_domain] at hx
    exact ⟨Q.ordinary_room hx.1, hx.2⟩

/-- Construct the retained initial field on a prescribed chart extension
whose ordinary ball lies in the common room. -/
def RetainedAtomicContext.ofExtension (H : AtomicFrameChart A)
    (E : FlagChartExtension H.coordinates)
    (hroom : Metric.ball H.point E.radius ⊆ H.roomOrdinary) :
    RetainedAtomicContext H where
  extension := E
  initial := initialChartFieldOf H.coordinates
    (H.signature.freeNode H.retainedFree).pos E
    H.roomFree_open H.roomFree_subset
    (H.covered.mono fun _ hq => hq.2)
  ordinary_room := hroom

/-- Choose an ordinary ball inside the common room, restrict the chart
extension to that ball, and construct the full initial field there.
Source: 04-calculus.tex:90–158; 11-counting.tex:838–871. -/
def retainedAtomicContext (H : AtomicFrameChart A) : RetainedAtomicContext H := by
  let room := Metric.isOpen_iff.mp H.roomOrdinary_open H.point H.roomOrdinary_contains
  let ε : ℝ := room.choose
  have hε : 0 < ε := room.choose_spec.1
  let E := (nonempty_flagChartExtension H.coordinates).some.restrict ε hε
  exact RetainedAtomicContext.ofExtension H E
    (fun _ ht => room.choose_spec.2
      (Metric.ball_subset_ball
        ((min_le_right _ _).trans (half_le_self hε.le)) ht))

end Hilbert16.TerminalAtlas
