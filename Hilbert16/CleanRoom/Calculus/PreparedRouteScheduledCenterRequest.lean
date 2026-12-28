import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterOutput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPhysicalRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterReady
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRepresents
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterSumBound
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFamily
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledVisibleCosts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Threshold
/-! # A conditioned numerical task on the current active chart -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T Tag : Type} {m₀ k₀ n₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {free : Fin k₀ ↪o Fin k}
  {b : Space n} {u : Space 1}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {H : ScheduledPreparedChain source free Y B}
  {i : Fin (d + 1)} {p l : ℕ} {C : ScheduledEvenCenter H i p l}
  {E : ScheduledPreparedEndpoint source} {V : C.VisibleCall} (R : V.Past E)

open Hilbert16.FlagSequences ScheduledComparedLift


/-- The slot being reduced still reads the original even sum.
The inverse and denominator estimates are in a numerical scale
on the original call, transported by the exact hit clock.
Source: `05-elimination.tex:627–658,676–705,784–816`. -/
structure Request (R : V.Past E) (j : Fin (E.d+1)) (ρ : ℕ → ℝ) : Prop where
  graph : E.GraphRecipe
  uncut : E.NoCut
  family : ScheduledRetestFamily E
  degree : E.n ≤ n
  size : E.n + E.k = n + k
  represents : R.Represents j
  tends : Tendsto (scheduledSamples V.lower V.slot) atTop (𝓝 0)
  ready : ∃ (q : ℕ) (S : Rows V q) (N : ℕ), R.Ready S (ρ ∘ R.clock) N

def values (V : C.VisibleCall) (a : ℕ) := |scheduledSamples V.lower V.slot a|

theorem start_request (graph : V.lower.GraphRecipe) (uncut : V.lower.NoCut)
    (family : ScheduledRetestFamily V.lower) (small : Tendsto (scheduledSamples V.lower V.slot) atTop (𝓝 0))
    {ρ : ℕ → ℝ} (pos : ∀ᶠ j in atTop, 0 < ρ j) :
    ∃ (Q : V.Past V.lower) (j : Fin (V.lower.d+1)), Q.Request j ρ := by
  have old : H.endpoint.NoCut := by
    simp only [ScheduledEvenCenter.VisibleCall.lower, ScheduledDerivativeSection.history,
      ScheduledDerivativeSection.ambient, ScheduledPreparedEndpoint.NoCut, ScheduledPreparedEndpoint.path,
      ScheduledPreparedChain.endpoint, ScheduledPreparedChain.path,
      ScheduledPreparedPosition.allSteps_append] at uncut
    exact uncut.1.1.1.1
  obtain ⟨q, S, Q, tick, ready⟩ := starting (V := V) old
  obtain ⟨j, read⟩ := Q.center_slot uncut
  refine ⟨Q, j, graph, uncut, family, le_rfl, rfl, read.mono (fun _ h => h.self_of_nhds), small,
    q, S, 0, ready _ (Q.strict.tendsto_atTop.eventually pos)⟩

namespace Request

variable {R} {j : Fin (E.d+1)} {ρ : ℕ → ℝ} (h : R.Request j ρ)

include h in
theorem samples : ∀ᶠ a in atTop, scheduledSamples E j a = scheduledSamples V.lower V.slot (R.clock a) :=
  h.represents.samples

include h in
theorem small : Tendsto (scheduledSamples E j) atTop (𝓝 0) :=
  (h.tends.comp R.strict.tendsto_atTop).congr' (h.samples.mono fun _ eq => eq.symm)

include h in
theorem visible (sees : Visible V.width (scheduledSamples V.lower V.slot)) :
    Visible (alongFloor V.width R.clock R.strict) (scheduledSamples E j) := by
  refine (sees.reindex R.clock R.strict).of_magnitude ?_
  filter_upwards [h.samples] with a ha
  exact (congrArg (fun t : ℝ => |t|) ha.symm).le

include h in
theorem negligible (tiny : FloorNegligible V.width (scheduledSamples V.lower V.slot)) :
    FloorNegligible (alongFloor V.width R.clock R.strict) (scheduledSamples E j) := by
  intro K
  filter_upwards [h.samples, R.strict.tendsto_atTop.eventually (tiny K)] with a ha bound
  rw [ha]
  exact bound

end Request

#print axioms start_request
#print axioms Request.samples
#print axioms Request.small
#print axioms Request.visible
#print axioms Request.negligible

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
