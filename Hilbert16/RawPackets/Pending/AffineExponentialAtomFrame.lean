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
import Hilbert16.RawPackets.Pending.AffineExponentialAtomMap
/-! # Affine exponential atoms on the atomic frame

Source: 11-counting.tex:838–862; 02-flags.tex:159–188; 04-calculus.tex:315–354.
-/

noncomputable section

namespace Hilbert16.RawPackets

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.RawPacketCovers

/- The initial affine normal form H.affine gives a current monomial
multiplied by an ordinary analytic factor. The full-map construction is
exposed in affineExponentialAtom_map.
Source: 11-counting.tex:838–862; 02-flags.tex:109–133; 04-calculus.tex:315–354. -/
/-- **Affine exponential atoms.** An affine exponential of the enlarged coordinates is, on the chart,
a current exponential monomial times an ordinary analytic factor, a packet on the context's frame
with a full map from the context carrying the factor-transport sidecar (exponential-monomial maps
composed with ordinary-analytic ones).
Source: 11-counting.tex:838–862; 02-flags.tex:159–188; 04-calculus.tex:315–354. -/
theorem affineExponentialAtom_frame {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (X : AtomicFrameContext H) (c : ℝ) (v : Space ((a + n + extra) + T.added)) :
    Nonempty (AtomicFrameAtom X (.affineExponential c v)) := by
  obtain ⟨Y⟩ := affineExponentialAtom_map H X.toMapContext c v
  exact ⟨Y.toFrameAtom⟩

end Hilbert16.RawPackets
