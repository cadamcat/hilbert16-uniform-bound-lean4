import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRetestField
import Hilbert16.CleanRoom.Calculus.PreparedRetestOrigin
import Hilbert16.CleanRoom.Calculus.PreparedRetestWitness
import Hilbert16.CleanRoom.Calculus.PreparedRouteFlagComposition
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentChart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFixedFree
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFlagRebase
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedGraphRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedRootStart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRebaseClock
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRebasedRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootStart
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledRootRecords
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRetest
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RetestLeaf
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The finite graph recipe at an extension of its current flag -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.OneRateLayers Hilbert16.Retest
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T Tag : Type} {m n k d l : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {c : Space l}

/-- All eligible extensions of the endpoint's own flag may be
requested after its reference corrections have been made. -/
def ScheduledCurrentRetest (E : ScheduledPreparedEndpoint source) : Prop :=
  ∀ (S : FlagSaturation (packetOrdinaryFlag E.field.core E.anchors))
    (f : Fin E.k ↪o Fin S.freeCount), FloorPlan.eligible S f → Nonempty (ScheduledCurrentChart E S f)

variable {recipe : RootCertificate.Recipe P A} (records : ScheduledRootRecords recipe)
  (uniform : UniformRootLaws P.core) (positive : P.Positive)

section Original

variable {Y : Fin (d + 1) → RealPacketField Tag F l c} {B : PacketRegimeWitness (Y 0).core}

/-- Retest at the current flag of a graph over the original primitive
product. Physical ordinary equality is not required.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:103–155,233–239`. -/
theorem ScheduledRootRecords.current_retest_first
    (initial : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core))
    (laws : ScheduledPreparedRouteLaws (recipe.certificate uniform))
    (H : ScheduledPreparedChain (recipe.certificate uniform) (OrderIso.refl (Fin k)).toOrderEmbedding Y B)
    (start : H.initial = (records.start uniform positive initial).endpoint)
    (graph : H.endpoint.GraphRecipe) : ScheduledCurrentRetest H.endpoint := by
  intro S f legal
  obtain ⟨R⟩ := records.rebase_first uniform positive initial H start S f legal
  obtain ⟨D, p, s, hs, size, good, fixed, whole, samples, _, nodes, frees, ⟨test, ok, served, init⟩, ord, free⟩ :=
    records.retest_graph_recipe uniform positive initial laws H start graph R.test R.free R.legal
      (S.strictMono.comp R.strict) R.sequence
  exact R.current_chart (E := H.endpoint) p s hs size good (fun _ => fixed) whole samples nodes frees
    ⟨R.test, R.free, _, recipe.frame.1, recipe.expression, test, ok, served, init, R.rebased_rows⟩ ord free

end Original

section Nested

variable {U : FlagSaturation (packetOrdinaryFlag P.core A)}
  {g : Fin k ↪o Fin U.freeCount} {C₀ : RealFlagCoordinates F n b}
  {flag : T = FlagLift F} {e : Joint.Presented T C₀}
  (old : Joint.PreparedTested (P := P) (A := A) flag e U g)
  (oldEligible : FloorPlan.eligible U g)
  (prior : ScheduledPreparedRecorded old.field.core (fun _ : Fin 1 => old.field.core))
  {Y : Fin (d + 1) → RealPacketField Tag U.signature l c}
  {B : PacketRegimeWitness (Y 0).core}

include records positive in
/-- Use a single test of the composed saturation to replay the recipe
at a further insertion. Previous free residuals may have moved by any
vanishing displacements allowed in the history.
Source: `04-calculus.tex:1121–1137`, `05-elimination.tex:103–155,233–269,387–400`. -/
theorem ScheduledRootRecords.current_retest_nested
    (laws : ScheduledPreparedRouteLaws (recipe.certificate uniform))
    (H : ScheduledPreparedChain (recipe.certificate uniform) g Y B)
    (start : H.initial = scheduledRetestedStart old oldEligible prior)
    (graph : H.endpoint.GraphRecipe) (uncut : H.endpoint.NoCut) :
    ScheduledCurrentRetest H.endpoint := by
  intro S f legal
  obtain ⟨clock, R, align, tail⟩ := scheduled_rebase_nested old oldEligible prior H start S f legal
  obtain ⟨D, p, s, hs, size, good, fixed, whole, samples, _, nodes, frees, ⟨test, ok, served, init⟩, ord, free⟩ :=
    records.retest_nested_graph_recipe uniform positive old oldEligible prior laws H start graph
      R.legal R.retained (S.strictMono.comp R.strict) align tail (Or.inr uncut)
  exact R.current_chart (E := H.endpoint) p s hs size good fixed whole samples nodes frees
    ⟨prepared_compose_saturation U R.test, g.trans R.free, _, recipe.frame.1, recipe.expression,
      test, ok, served, init, R.rebased_rows.comp⟩ ord free

end Nested

#print axioms ScheduledRootRecords.current_retest_first
#print axioms ScheduledRootRecords.current_retest_nested

end Hilbert16.CleanRoom.Route
