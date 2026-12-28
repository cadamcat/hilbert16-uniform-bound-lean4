import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FramePackage.ChartFrameRealized
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparedScaleLossTransport
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalCallFlagInput
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.ChartFrameLibraryPlannedSeeds
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RealPacketConstructors
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPacketCovers.AtomicFrameCompiler
import Hilbert16.RawPackets.FrameChartDefs
/-!
# The parts of the atomic frame of a divergent enlarged terminal tuple

On the selected flag chart the atomic packets are built on one chart frame (an extension `E` of the
chart and an open free room `V`). The context is a chart-frame packet whose real domain lies in the
common room. Large-clock calls are chart-frame packets of their canonical primitive libraries, with
seeds at the context's states: base packets of the frame library, without a map from the context.
Coordinate atoms, bounded-clock calls, affine exponentials and ordinary analytic atoms are packets
with full maps from the context carrying the factor-transport sidecar (exponential-monomial and
ordinary-analytic maps and their compositions).
Source: 11-counting.tex:838–871; 04-calculus.tex:95–158,245–354,623–652; 10-terminal.tex:846–946.
-/

noncomputable section

namespace Hilbert16.RawPackets

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination
open Hilbert16.RawPacketCovers

variable {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}

/-- A call input is the ordinary analytic (bounded-clock) alternative. -/
def _root_.Hilbert16.Blueprint.TerminalCallFlagInput.IsOrdinary {D m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {P : PrimitiveCall D} {C : RealFlagCoordinates F n b}
    {map : Space (n + k) → Space D} : TerminalCallFlagInput P C map → Prop
  | .ordinary .. => True
  | .primitive .. => False

/-- **The context of the atomic frame.** A chart-frame packet on an extension of the selected chart
and an open free room, whose plans have no comparisons, whose availability states are chart-frame
background evaluations on tests with the chart rooms at planned requests, whose real function is
real, whose field has the chart's flag, and whose real domain lies in the common room.
Source: 11-counting.tex:838–871; 04-calculus.tex:90–158; 02-flags.tex:92–188. -/
structure AtomicFrameContext (H : AtomicFrameChart A) where
  extension : OneRateLayers.FlagChartExtension H.coordinates
  freeRoom : Set (Space H.freeCount)
  arity : ℕ
  kernel : ScalarKernel arity
  model : PrimitiveCertificate kernel
  flagMap : PrimitiveFlagMap model H.coordinates
  word : List (Fin arity)
  packet : ChartFramePacket flagMap word extension freeRoom
  comparisons : ∀ R : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point,
    (packet.data.plan R).comparisons = []
  states : ∀ h : packet.data.availability.History,
    ChartFrameBackgroundEvaluation extension packet.regular
        ((packet.data.availability.state h).evaluation ()) ∧
      OneRateLayers.ChartTestRooms extension ((packet.data.availability.state h).family.test ()) ∧
      ∃ R₀, (packet.data.availability.state h).request = (packet.data.plan R₀).working
  /-- Every controlled family in the chart rooms is admitted at the chosen working request.
  The working ordinary room and controls may depend on the finite request.
  Source: 04-calculus.tex:48–77,110–122. -/
  plannedAdmission : ∀ (R : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point)
    (ι : Type) (T : ControlledPacketTests H.signature H.point (packet.data.plan R).working ι),
    (∀ i, OneRateLayers.ChartTestRooms extension (T.test i)) → packet.data.familyRooms R ι T
  /-- The installed response already has the context's chart rooms and backgrounds.
  The index is empty because member evaluations belong to their chart sources.
  Source: 04-calculus.tex:48–77,95–122; 11-counting.tex:864–871. -/
  plannedResponse : ChartFramePlannedResponse packet.regular packet.data
    (fun _ : Empty => packet.core)
  real : ∀ x ∈ packet.core.realDomain, (packet.core.realFunction x).im = 0
  flag : FieldFlagIdentity (RealPacketField.ofCore packet.core packet.data real) H.coordinates
  room : ∀ x ∈ packet.core.realDomain,
    (fun j => x (Fin.castAdd H.freeCount j)) ∈ H.roomOrdinary ∧
      (fun j => x (Fin.natAdd H.ordinaryCount j)) ∈ H.roomFree

/-- The context as a real field. -/
def AtomicFrameContext.field {H : AtomicFrameChart A} (X : AtomicFrameContext H) :
    RealPacketField (OneRateLayers.FlagLift H.signature) H.signature H.ordinaryCount H.point :=
  RealPacketField.ofCore X.packet.core X.packet.data X.real

/-- A real context for full maps, without a primitive packet as an input.
Its ordinary domain is the ball of a chart extension; its real field has the
selected flag and lies in the common room.
Source: 11-counting.tex:838–871; 04-calculus.tex:90–158,623–652. -/
structure AtomicMapContext (H : AtomicFrameChart A) where
  extension : OneRateLayers.FlagChartExtension H.coordinates
  field : RealPacketField (OneRateLayers.FlagLift H.signature) H.signature H.ordinaryCount H.point
  flag : FieldFlagIdentity field H.coordinates
  ordinaryDomain_frame : field.core.ordinaryDomain = Metric.ball H.point extension.radius
  room : ∀ x ∈ field.core.realDomain,
    (fun j => x (Fin.castAdd H.freeCount j)) ∈ H.roomOrdinary ∧
      (fun j => x (Fin.natAdd H.ordinaryCount j)) ∈ H.roomFree

/-- A primitive chart-frame context also supplies the context for full maps. -/
def AtomicFrameContext.toMapContext {H : AtomicFrameChart A} (X : AtomicFrameContext H) :
    AtomicMapContext H where
  extension := X.extension
  field := X.field
  flag := X.flag
  ordinaryDomain_frame := X.packet.ordinaryDomain_frame
  room := X.room

/-- A small atom with its full evaluation map and factor transport exposed.
Source: 11-counting.tex:838–871; 04-calculus.tex:95–158,245–354,623–652. -/
structure AtomicMapAtom {H : AtomicFrameChart A} (X : AtomicMapContext H)
    (atom : TerminalAtom T.call) where
  field : RealPacketField (OneRateLayers.FlagLift H.signature) H.signature H.ordinaryCount H.point
  flag : FieldFlagIdentity field H.coordinates
  cutoff_values :
    (∀ c r s, (X.field.core.cutoff c).value r = (X.field.core.cutoff c).value s) →
      ∀ c r s, (field.core.cutoff c).value r = (field.core.cutoff c).value s
  backgroundAtlas : field.core.backgroundAtlas = X.field.core.backgroundAtlas
  background : field.core.background = X.field.core.background
  logarithm : field.core.logarithm = X.field.core.logarithm
  lift : field.core.realLift = X.field.core.realLift
  free_domain : field.core.freeDomain = X.field.core.freeDomain
  input_room : X.field.core.realDomain ⊆ field.core.realDomain
  value : ∀ x ∈ X.field.core.realDomain, x ∈ H.selected → field.value x = atom.eval (H.map x)
  map : ScaledEvaluationMap X.field.core field.core

/-- An atom on the chart frame, as a chart-frame base packet: its core is the core of a chart-frame
packet on the context's frame, and it is evaluated on the test of every context state with the
state's lifts as a chart-frame background evaluation. Its planned evaluations use the
literal installed context response, on that response's tests and lifts.
Source: 11-counting.tex:838–871; 04-calculus.tex:90–158. -/
def AtomicFrameChartSource {H : AtomicFrameChart A} (X : AtomicFrameContext H)
    (core : PacketCore (OneRateLayers.FlagLift H.signature) H.signature H.ordinaryCount H.point) :
    Prop :=
  ChartFrameRealized X.extension X.freeRoom core ∧
    (∀ h : X.packet.data.availability.History,
      ∃ Ev : PacketEvaluation core ((X.packet.data.availability.state h).family.test ()),
        Ev.lift = ((X.packet.data.availability.state h).evaluation ()).lift ∧
          ChartFrameBackgroundEvaluation X.extension X.packet.regular Ev) ∧
    ChartFramePlannedResponse X.packet.regular X.packet.data (fun _ : Unit => core)

/-- **One atom on the atomic frame.** A real field with the chart's flag, the context's background
atlas, backgrounds, logarithms, lift and free domain, a real domain containing the context's, the
atom's value there, and its source: a chart-frame base packet, or a full map from the context with
the factor-transport sidecar.
Source: 11-counting.tex:838–871; 04-calculus.tex:95–158,245–354,623–652. -/
structure AtomicFrameAtom {H : AtomicFrameChart A} (X : AtomicFrameContext H)
    (atom : TerminalAtom T.call) where
  field : RealPacketField (OneRateLayers.FlagLift H.signature) H.signature H.ordinaryCount H.point
  flag : FieldFlagIdentity field H.coordinates
  cutoff_values : ∀ c r s, (field.core.cutoff c).value r = (field.core.cutoff c).value s
  backgroundAtlas : field.core.backgroundAtlas = X.field.core.backgroundAtlas
  background : field.core.background = X.field.core.background
  logarithm : field.core.logarithm = X.field.core.logarithm
  lift : field.core.realLift = X.field.core.realLift
  free_domain : field.core.freeDomain = X.field.core.freeDomain
  input_room : X.field.core.realDomain ⊆ field.core.realDomain
  value : ∀ x ∈ X.field.core.realDomain, x ∈ H.selected → field.value x = atom.eval (H.map x)
  source : PLift (AtomicFrameChartSource X field.core) ⊕
    ScaledEvaluationMap X.field.core field.core

/-- A full-map atom is an atom on the primitive chart frame. -/
def AtomicMapAtom.toFrameAtom {H : AtomicFrameChart A} {X : AtomicFrameContext H}
    {atom : TerminalAtom T.call} (Y : AtomicMapAtom X.toMapContext atom) :
    AtomicFrameAtom X atom where
  field := Y.field
  flag := Y.flag
  cutoff_values := Y.cutoff_values X.packet.cutoff_values
  backgroundAtlas := Y.backgroundAtlas
  background := Y.background
  logarithm := Y.logarithm
  lift := Y.lift
  free_domain := Y.free_domain
  input_room := Y.input_room
  value := Y.value
  source := Sum.inr Y.map

end Hilbert16.RawPackets
