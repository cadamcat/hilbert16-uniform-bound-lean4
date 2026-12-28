import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.FrameChartDefs
/-! # Jets of large-clock calls on the atomic frame

Source: 11-counting.tex:838–871; 10-terminal.tex:846–946; 04-calculus.tex:90–158.
-/

noncomputable section

namespace Hilbert16.RawPackets

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.RawPacketCovers

/- Proof sketch. `hi ▸ hX i j word hi hj` (the chart frame was chosen with the large-clock atoms of the
presentation; this is the case split of the assembly, kept as its own statement).
Source: 11-counting.tex:838–871; 10-terminal.tex:846–946; 04-calculus.tex:90–158. -/
/-- **Large-clock calls.** A jet of a call with the primitive input alternative is, on the chart
frame of `atomicFrameBase_exists`, a chart-frame base packet of the frame library (the
primitive-library kind: no map from the context; its evaluations are its own on chart tests).
Source: 11-counting.tex:838–871; 10-terminal.tex:846–946; 04-calculus.tex:90–158. -/
theorem largeCallAtom_frame {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (X : AtomicFrameContext H)
    (hX : ∀ i j word, A.atom i = .primitive j word → ¬ (H.input j).IsOrdinary →
      Nonempty (AtomicFrameAtom X (A.atom i)))
    (i : Fin A.count) (j : Fin T.callCount) (word : List (Fin (T.call j).argumentCount))
    (hi : A.atom i = .primitive j word) (hj : ¬ (H.input j).IsOrdinary) :
    Nonempty (AtomicFrameAtom X (.primitive j word)) := by
  exact hi ▸ hX i j word hi hj

end Hilbert16.RawPackets
