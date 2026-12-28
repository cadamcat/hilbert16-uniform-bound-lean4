import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.AtomicFrameConcretePlanSources
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.TerminalAtlas.RootAdapter.Pending.AtomicNativeOccurrence
import Hilbert16.TerminalAtlas.RootAdapter.Pending.NativeOriginReplay
import Hilbert16.TerminalAtlas.RootAdapter.Pending.NativeRecipeReplays
/-! # The replay of the completed original call

The native origin belongs to the literal atomic call. Its replay
on the common refined chart uses that call's original carried table.
Source: `04-calculus.tex:95–127,1107–1137`, `11-counting.tex:838–894`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets

open Hilbert16.Blueprint Hilbert16.LocalElimination Hilbert16.OneRateLayers Hilbert16.RawPacketCovers
open Hilbert16.CleanRoom.Refinement

variable {a n m extra : ℕ} {Sys : OpenSystem a n m} {G : OpenSystem.Generated Sys extra}
  {sequence : ℕ → Space (a + n + extra)} {T : DivergentTerminalGraph G sequence}
  {A : TerminalAtomicPresentation T} {H : AtomicFrameChart A}
  {E : FlagChartExtension H.coordinates} {V : Set (Space H.freeCount)}

/-- The chosen occurrence replays its native source at the projected
arguments before the common ordinary and free rooms are selected. -/
theorem AtomicCallConcretePlanSource.completeOccurrence_replay (Q : AtomicCallConcretePlanSource H E V)
    (forward : PrimitiveLibraryForwardPlanSources (T.call Q.call).primitive.library) :
    NativeRecipeReplay Q.completeOccurrence :=
  NativeDispersalReplay.atOccurrence (nativeDispersalReplay_of_origin Q.origin) _ forward _ Q.completeOccurrence_table

#print axioms AtomicCallConcretePlanSource.completeOccurrence_replay

end Hilbert16.RawPackets
