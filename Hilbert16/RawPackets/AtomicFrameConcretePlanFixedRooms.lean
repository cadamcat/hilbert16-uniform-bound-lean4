import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.AtomicFrameCohort
import Hilbert16.RawPackets.AtomicFrameConcretePlanSources
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.ConcreteChartDispersalFixedRooms
import Hilbert16.RawPackets.FrameChartDefs
/-! # Common chart containment in the original fixed rooms

The same selected cohort sources retain the literal fixed rooms of their
original dispersals and the common complex chart's inclusion in each room.
Source: `04-calculus.tex:90–158`; `11-counting.tex:838–871`.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.RawPacketCovers

variable {a n m extra : ℕ} {S : OpenSystem a n m}
  {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
  {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
  {H : AtomicFrameChart A} {X : AtomicFrameContext H} {P : AtomicFrameCohort X}

/-- A common chart lies inside the actual fixed room of every original
dispersal of these same sources. This data accompanies a source selection. -/
structure AtomicFrameCohortConcretePlanFixedRooms
    (sources : AtomicFrameCohortConcretePlanSources P) where
  room : P.Index → Set (ComplexSpace H.ordinaryCount)
  fixed : ∀ i, ConcreteChartDispersalFixedRoom (sources.original i).dispersal (room i)
  chart_inside : ∀ i, X.extension.domain ⊆ room i

end Hilbert16.RawPackets
