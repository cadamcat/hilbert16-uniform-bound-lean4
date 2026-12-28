import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.CleanRoom.Calculus.ChartLeaf
import Hilbert16.CleanRoom.Calculus.DispersalChartLeaf
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.PrimitiveTable
import Hilbert16.CleanRoom.RetestRooms
import Hilbert16.CleanRoom.RetestSelection
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Transport
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.AtomicFrameConcretePlanSources
import Hilbert16.RawPackets.ChartFrameCohortPlanTrace
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.TerminalAtlas.RootAdapter.Leaves
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PrimitiveReplay
import Hilbert16.TerminalAtlas.RootAdapter.Pending.TracedRetestPacket
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedCoreFamily
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedRawFamily
/-! # The native replay of the selected original occurrence

The selected atomic call supplies a complete chart packet on its
original core. The occurrence keeps that packet's coefficient table
and its native replay under the projected arguments.
Source: `04-calculus.tex:95–127,1107–1137`, `11-counting.tex:838–894`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OneRateLayers Hilbert16.LocalElimination Hilbert16.RawPacketCovers
open Hilbert16.TerminalAtlas.RootAdapter Hilbert16.PacketCalculus
open Hilbert16.CleanRoom.Joint Hilbert16.CleanRoom.Refinement

variable {a n m extra : ℕ} {Sys : OpenSystem a n m} {G : OpenSystem.Generated Sys extra}
  {sequence : ℕ → Space (a + n + extra)} {T : DivergentTerminalGraph G sequence}
  {A : TerminalAtomicPresentation T} {H : AtomicFrameChart A}
  {E : FlagChartExtension H.coordinates} {V : Set (Space H.freeCount)}

private theorem AtomicCallConcretePlanSource.exists_completeOccurrence (Q : AtomicCallConcretePlanSource H E V) :
    let L := (T.call Q.call).primitive.library
    ∃ w : PrimitiveOccurrence (T.call Q.call).primitive.model Q.input Q.word,
      w.table = table L ∧ w.Realizes Q.field.core := by
  intro L
  let node : Fin H.scaleCount ↪o Fin H.scaleCount := (OrderIso.refl _).toOrderEmbedding
  have kept (i : Fin H.scaleCount) : i ∈ range node := ⟨i, rfl⟩
  have seams : PlanSeams node Q.dispersal := by
    intro R T Ev a _ missed
    exact (missed (kept a.band)).elim
  have raw : RawUnused node Q.dispersal.core.coefficientFamily univ := fun i missed => (missed (kept i)).elim
  obtain ⟨U, core, uniform, _, _, _, _⟩ := Q.trace.retestPacket Q.origin node seams raw
  let w := PrimitiveOccurrence.full (table L) U
  have array : U.core.tree.array = table L H.scaleCount H.ordinaryCount H.freeCount H.signature H.point
      H.coordinates Q.input Q.word := by
    rw [core, Q.trace.core]
    exact Q.trace.shrink.jet.tree_array
  have realizes : w.Realizes U.core :=
    PrimitiveOccurrence.full_realizes (valid_table L) array uniform.2.2.2.2
  refine ⟨w, rfl, ?_⟩
  change w.Realizes Q.packet.core
  rw [← core]
  exact realizes

/-- The selected original call keeps its table and a datum on its exact
core with the full forward estimates. -/
def AtomicCallConcretePlanSource.completeOccurrence (Q : AtomicCallConcretePlanSource H E V) :
    PrimitiveOccurrence (T.call Q.call).primitive.model Q.input Q.word :=
  Q.exists_completeOccurrence.choose

/-- The completed occurrence owns the library table of the selected call. -/
theorem AtomicCallConcretePlanSource.completeOccurrence_table (Q : AtomicCallConcretePlanSource H E V) :
    Q.completeOccurrence.table = table (T.call Q.call).primitive.library :=
  Q.exists_completeOccurrence.choose_spec.1

/-- Its packet realizes the original field on the already selected core. -/
theorem AtomicCallConcretePlanSource.completeOccurrence_realizes (Q : AtomicCallConcretePlanSource H E V) :
    Q.completeOccurrence.Realizes Q.field.core := Q.exists_completeOccurrence.choose_spec.2

#print axioms AtomicCallConcretePlanSource.completeOccurrence_realizes

end Hilbert16.RawPackets
