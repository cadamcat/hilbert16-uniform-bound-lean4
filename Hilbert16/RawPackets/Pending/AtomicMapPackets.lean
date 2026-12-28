import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparedScaleLossTransport
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.OneRateLayers.Pending.FlagChartExtensionExists
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.Pending.AffineExponentialAtomMap
import Hilbert16.RawPackets.Pending.BoundedCallAtomFrame
import Hilbert16.RawPackets.Pending.CoordinateAtomMap
import Hilbert16.RawPackets.Pending.OrdinaryAnalyticAtomFrame
import Hilbert16.TerminalAtlas.InitialChartField
import Hilbert16.TerminalAtlas.RetainedAtomicContext
/-! # Atomic packets with full maps when no atom is a jet of a large-clock call

Source: 11-counting.tex:838–871; 04-calculus.tex:95–158,245–354,623–652; 10-terminal.tex:846–946.
-/

noncomputable section

namespace Hilbert16.RawPackets

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.RawPacketCovers

/-- Assemble the atomic packet data from the supplied context and actual
atom array, retaining their fields and full maps literally.
Source: 11-counting.tex:838–871; 04-calculus.tex:90–158,245–354,623–652. -/
def atomicMapPacketsOfAtoms {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (X : AtomicMapContext H)
    (Y : ∀ i : Fin A.count, AtomicMapAtom X (A.atom i)) :
    TerminalAtomicPacketData A := by
  classical
  exact {
    scaleCount := H.scaleCount
    freeCount := H.freeCount
    ordinaryCount := H.ordinaryCount
    signature := H.signature
    point := H.point
    coordinates := H.coordinates
    Tag := OneRateLayers.FlagLift H.signature
    context := X.field
    context_flag := X.flag
    atomic := fun i => (Y i).field
    atomic_flag := fun i => (Y i).flag
    atomic_eval := fun i => (Y i).map.val
    atomic_scale := fun i => (Y i).map.property
    input_room := fun i => (Y i).input_room
    backgroundAtlas := fun i => (Y i).backgroundAtlas
    background := fun i => (Y i).background
    logarithm := fun i => (Y i).logarithm
    lift := fun i => (Y i).lift
    free_domain := fun i => (Y i).free_domain
    map := H.map
    map_continuous := H.map_continuous
    input := H.input
    atomic_identity := fun i x hx hsel => (Y i).value x hx hsel
    ordinary_arguments := H.ordinary_arguments
    selected := H.selected
    selected_open := H.selected_open
    reference_selected := H.reference_selected
    target_room := fun x hx hsel => H.target_room x (X.room x hx).1 (X.room x hx).2 hsel
    subsequence := H.subsequence
    strictMono := H.strictMono
    hit := H.hit
    retainedFree := H.retainedFree
    recover := H.recover
    free_recovery := fun q => (H.free_recovery q).mono <| by
      intro x hH hx hsel hzero
      refine hH (X.room x hx).1 (X.room x hx).2 hsel ?_
      intro j
      have hval : (fun i => (A.atom i).eval (H.map x)) = fun i => (Y i).field.value x := by
        funext i
        exact ((Y i).value x hx hsel).symm
      rw [hval]
      exact hzero j
  }

/-- The assembly stores the supplied context field itself. -/
theorem atomicMapPacketsOfAtoms_context {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (X : AtomicMapContext H)
    (Y : ∀ i : Fin A.count, AtomicMapAtom X (A.atom i)) :
    (atomicMapPacketsOfAtoms H X Y).context = X.field := rfl

/-- The assembly stores each supplied atom field itself. -/
theorem atomicMapPacketsOfAtoms_atomic {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (X : AtomicMapContext H)
    (Y : ∀ i : Fin A.count, AtomicMapAtom X (A.atom i)) (i : Fin A.count) :
    (atomicMapPacketsOfAtoms H X Y).atomic i = (Y i).field := rfl

/- The retained initial field supplies the context before any atomic choice.
The four full-map atom constructors expose their maps and factor transports,
so the final record reads them directly.
Source: 11-counting.tex:838–871; 04-calculus.tex:95–158,245–354,623–652. -/
/-- Construct the bounded-clock atomic packets from the retained initial
context, before choosing any atomic field. The packet data retain the same
literal context field and all original full maps and factor transports.
Source: 11-counting.tex:838–871; 04-calculus.tex:90–158,245–354,623–652. -/
def atomicMapPacketsOfInitialContext {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (hsmall : ∀ i j word, A.atom i = .primitive j word → (H.input j).IsOrdinary) :
    TerminalAtomicPacketData A := by
  classical
  let X := (Hilbert16.TerminalAtlas.retainedAtomicContext H).toMapContext
  have hatom : ∀ i, Nonempty (AtomicMapAtom X (A.atom i)) := by
    intro i
    cases hi : A.atom i with
    | coordinate j => exact coordinateAtom_map H X j
    | primitive j word =>
        exact boundedCallAtom_map H X i j word hi (hsmall i j word hi)
    | affineExponential c v => exact affineExponentialAtom_map H X c v
    | ordinaryAnalytic ar op slot =>
        have hargs := H.ordinary_arguments i
        rw [hi] at hargs
        exact ordinaryAnalyticAtom_map H X ar op slot hargs
  let Y : ∀ i, AtomicMapAtom X (A.atom i) := fun i => Classical.choice (hatom i)
  exact atomicMapPacketsOfAtoms H X Y

/-- The bounded-clock constructor stores the retained initial field itself.
Source: 04-calculus.tex:90–158; 11-counting.tex:838–871. -/
theorem atomicMapPacketsOfInitialContext_context {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (hsmall : ∀ i j word, A.atom i = .primitive j word → (H.input j).IsOrdinary) :
    (atomicMapPacketsOfInitialContext H hsmall).context =
      (Hilbert16.TerminalAtlas.retainedAtomicContext H).toMapContext.field := rfl

/-- **The bounded-clock frame.** If no atom of the presentation is a jet of a large-clock call, the
atomic packets on the selected chart all have full maps from one context, with the factor-transport
sidecar. Source: 11-counting.tex:838–871; 04-calculus.tex:95–158,245–354,623–652. -/
theorem atomicMapPackets_exists {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (hsmall : ∀ i j word, A.atom i = .primitive j word → (H.input j).IsOrdinary) :
    Nonempty (TerminalAtomicPacketData A) := by
  exact ⟨atomicMapPacketsOfInitialContext H hsmall⟩

end Hilbert16.RawPackets
