import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.TerminalModels.Pending.TerminalRecipe.SelectedMonomialConstruction
import Hilbert16.RawPackets.Pending.BoundedCallAtomFrame
import Hilbert16.TerminalAtlas.RetainedAtomicContext
import Hilbert16.PacketCalculus.Pending.PolynomialScaleLossTransport
import Hilbert16.RawPackets.Pending.CoordinateAtomFrame.PolynomialRoom
import Hilbert16.RawPackets.Pending.OrdinaryAnalyticAtomFrame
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

/- The retained initial field supplies the context before any atomic choice.
The four full-map atom constructors expose their maps and factor transports,
so the final record reads them directly.
Source: 11-counting.tex:838–871; 04-calculus.tex:95–158,245–354,623–652. -/

end Hilbert16.RawPackets
