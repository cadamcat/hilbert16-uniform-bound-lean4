import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.MonomialPacket
import Hilbert16.FrameMaps.Pending.DisplayedMapScaleAssembly
import Hilbert16.FrameMaps.Pending.ScaledOrdinaryFunction
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.Pending.CoordinateAtomMap
/-! # Coordinate atoms on the atomic frame

Source: 11-counting.tex:838–862; 02-flags.tex:109–118,159–188; 04-calculus.tex:245–354.
-/

noncomputable section

namespace Hilbert16.RawPackets

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.RawPacketCovers

/-- **Coordinate atoms.** A coordinate of the enlarged tuple, in its elementary flag form on the chart
(`H.elementary`), is a packet on the context's frame with a full map from the context carrying the
factor-transport sidecar.
Source: 11-counting.tex:838–862; 02-flags.tex:109–118,159–188; 04-calculus.tex:245–354. -/
theorem coordinateAtom_frame {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (X : AtomicFrameContext H) (j : Fin ((a + n + extra) + T.added)) :
    Nonempty (AtomicFrameAtom X (.coordinate j)) := by
  obtain ⟨Y⟩ := coordinateAtom_map H X.toMapContext j
  exact ⟨Y.toFrameAtom⟩

end Hilbert16.RawPackets
