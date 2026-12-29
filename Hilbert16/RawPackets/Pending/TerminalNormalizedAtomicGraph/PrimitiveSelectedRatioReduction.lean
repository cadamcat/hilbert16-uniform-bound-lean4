import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveBSelectedFiniteRatio
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerGraphRooms
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveBoundedClockReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableGraphRooms
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteClockRatioProduct
/-! # Actual selected ratio regimes resolve the finite-ratio residual additive corner -/

noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- Only an additive or mixed large-clock corner remains. In the residual
additive family, every finite clock-ratio limit has already been reduced
on the actual old sequence, for finite or divergent inner clocks.
Source: 10-terminal.tex:517–555,846–945; 11-counting.tex:724–778. -/
def PrimitiveRemainingSelectedRegime {a : ℕ} (P : AdmittedPrimitive a)
    (sequence : ℕ → Space a) : Prop :=
  (match P.model with
    | .layer _ _ | .stable _ _ => False
    | .additiveB _ _ =>
        Tendsto (fun q => P.model.clock 1 (sequence q) / P.model.clock 0 (sequence q)) atTop atTop
    | _ => True) ∧
    ∃ i : Fin 2, Tendsto (fun q => P.model.clock i (sequence q)) atTop atTop

end Hilbert16.RawPackets
