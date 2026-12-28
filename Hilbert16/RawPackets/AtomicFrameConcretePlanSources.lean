import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RealPacketConstructors
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.AtomicFrameCohort
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.ChartFrameCohortPlanTrace
import Hilbert16.RawPackets.ConcreteChartDispersalPlanSources
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
/-! # Concrete original packets of an atomic chart cohort

The original call, library selector, dispersal and restricted packet remain
attached to the same cohort. Real fields retain the whole packet data.
Source: `04-calculus.tex:90–158`; `11-counting.tex:838–871`.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.RawPacketCovers

variable {a n m extra : ℕ} {S : OpenSystem a n m}
  {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
  {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
  {H : AtomicFrameChart A}

/-- One original packet retains the actual call and its input, the array
selected by that call's library, and the whole restricted concrete plan.
Source: `04-calculus.tex:90–158`; `11-counting.tex:838–871`. -/
structure AtomicCallConcretePlanSource (H : AtomicFrameChart A)
    (E : FlagChartExtension H.coordinates) (V : Set (Space H.freeCount)) where
  call : Fin T.callCount
  input : PrimitiveFlagMap (T.call call).primitive.model H.coordinates
  input_identity : ∀ x ∈ H.coordinates.domain,
    input.arguments x = (T.call call).arguments (H.map x)
  word : List (Fin (T.call call).argumentCount)
  originalExtension : FlagChartExtension H.coordinates
  dispersal : ChartDispersal input word
    ((T.call call).primitive.library.packet _ _ _ _ _ H.coordinates input word).core.tree.array
    originalExtension
  origin : ConcreteChartDispersalOrigin dispersal
  packet : ChartFramePacket input word E V
  trace : ChartFrameCohortPlanTrace dispersal packet
  real : ∀ x ∈ packet.core.realDomain, (packet.core.realFunction x).im = 0

/-- The same call's library supplies the selected array. -/
def AtomicCallConcretePlanSource.array
    {E : FlagChartExtension H.coordinates} {V : Set (Space H.freeCount)}
    (Q : AtomicCallConcretePlanSource H E V) : PairedArray H.scaleCount H.ordinaryCount H.point :=
  ((T.call Q.call).primitive.library.packet _ _ _ _ _ H.coordinates Q.input Q.word).core.tree.array

/-- The whole real field is made from this original packet and its data. -/
def AtomicCallConcretePlanSource.field
    {E : FlagChartExtension H.coordinates} {V : Set (Space H.freeCount)}
    (Q : AtomicCallConcretePlanSource H E V) :
    Elimination.RealPacketField (FlagLift H.signature) H.signature H.ordinaryCount H.point :=
  Elimination.RealPacketField.ofCore Q.packet.core Q.packet.data Q.real

/-- The same cohort retains every original packet, including the whole
base packet and each original member core and selected library array.
The context's composite joint plan remains in the cohort's provenance.
Source: `04-calculus.tex:90–158`; `11-counting.tex:838–871`. -/
structure AtomicFrameCohortConcretePlanSources {X : AtomicFrameContext H}
    (P : AtomicFrameCohort X) where
  original : P.Index → AtomicCallConcretePlanSource H X.extension X.freeRoom
  original_core : ∀ i, (original i).packet.core = P.original i
  original_array : ∀ i, (original i).array = P.originalArray i
  base_index : P.Index
  base_packet : HEq (original base_index).packet P.base
  /-- The selected original and the base retain the same core and whole packet data,
  independently of their hidden primitive parameters. -/
  base_core_data :
    (⟨(original base_index).packet.core, (original base_index).packet.data⟩ :
      Σ C : PacketCore (OneRateLayers.FlagLift H.signature) H.signature
        H.ordinaryCount H.point, PacketData C) =
      ⟨P.base.core, P.base.data⟩
  base_array : (original base_index).array = P.baseArray

end Hilbert16.RawPackets
