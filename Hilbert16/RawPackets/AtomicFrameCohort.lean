import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.ChartFrameRealized
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.ChartFrameCohortSource
import Hilbert16.RawPackets.ChartFrameRawSource
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.FrameCohortResponseInstallation
import Hilbert16.RawPackets.JointFrameCore
import Hilbert16.RawPackets.Pending.JointFramePlannedSeeds
/-! # Retained finite cohorts of atomic chart contexts

The original member cores, their retyped frame atoms and the installed common
response remain attached to the same context packet.
Source: `03-separation.tex:78–112`; `04-calculus.tex:46–77,90–158`;
`11-counting.tex:838–871`.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.RawPacketCovers

variable {a n m extra : ℕ} {S : OpenSystem a n m}
  {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
  {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
  {H : AtomicFrameChart A} {X : AtomicFrameContext H}

/-- A finite cohort retains the original concrete source and its exact core
identities through the joint context construction. All planned evaluations
belong to the response installed in this context's packet data.
Source: `03-separation.tex:78–112`; `04-calculus.tex:46–77,90–158`;
`11-counting.tex:838–871`. -/
structure AtomicFrameCohort (X : AtomicFrameContext H) where
  Index : Type
  [finite : Finite Index]
  base : ChartFramePacket X.flagMap X.word X.extension X.freeRoom
  baseArray : PairedArray H.scaleCount H.ordinaryCount H.point
  base_array : base.core.tree.array = baseArray
  baseSource : ChartFrameCohortSource base baseArray
  original : Index → PacketCore (OneRateLayers.FlagLift H.signature)
    H.signature H.ordinaryCount H.point
  originalArray : Index → PairedArray H.scaleCount H.ordinaryCount H.point
  original_array : ∀ i, (original i).tree.array = originalArray i
  rawSource : ∀ i, ChartFrameRawSource X.extension (original i)
  member : Index → FrameAtom X.packet.core
  member_core : ∀ i, (member i).core = original i
  joint_core : letI := Fintype.ofFinite Index
    X.packet.core = jointFrameCore base.core original
  plan_provenance : JointFramePlanProvenance base original X.packet
  realized : ∀ i, ChartFrameRealized X.extension X.freeRoom (member i).core
  history : ∀ (h : X.packet.data.availability.History) (i : Index),
    ∃ Ev : PacketEvaluation (member i).core
      ((X.packet.data.availability.state h).family.test ()),
      Ev.lift = ((X.packet.data.availability.state h).evaluation ()).lift ∧
        ChartFrameBackgroundEvaluation X.extension X.packet.regular Ev
  response : FrameCohortPlannedResponse X.packet.regular X.packet.data
    (fun i => (member i).core)

/-- Membership identifies the entire member core, including its item-domain
lists. Source: `04-calculus.tex:90–158`; `11-counting.tex:838–871`. -/
def AtomicFrameCohort.Contains (P : AtomicFrameCohort X)
    (core : PacketCore (OneRateLayers.FlagLift H.signature)
      H.signature H.ordinaryCount H.point) : Prop :=
  ∃ i : P.Index, (P.member i).core = core

/-- A chart source retains its membership in the context's finite cohort.
Mapped atoms retain their original full map and require no chart membership.
Source: `04-calculus.tex:90–158,245–354`; `11-counting.tex:838–871`. -/
structure AtomicFrameCohortAtom (P : AtomicFrameCohort X)
    (atom : TerminalAtom T.call) extends AtomicFrameAtom X atom where
  chart_member : ∀ c, toAtomicFrameAtom.source = Sum.inl c →
    P.Contains toAtomicFrameAtom.field.core

/-- The full-map alternative passes to the cohort carrier with its original
field and map. Source: `04-calculus.tex:245–354`; `11-counting.tex:838–871`. -/
def AtomicMapAtom.toCohortAtom (P : AtomicFrameCohort X)
    {atom : TerminalAtom T.call} (Y : AtomicMapAtom X.toMapContext atom) :
    AtomicFrameCohortAtom P atom where
  toAtomicFrameAtom := Y.toFrameAtom
  chart_member := by
    intro c hc
    cases hc

end Hilbert16.RawPackets
