import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCalibratedPromotion
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCharge
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterIndependent
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterModerate
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPhysicalRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRepresents
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRequest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterScale
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterSumBound
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCharged
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionScales
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLowerBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayRatios
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestSelection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleActive
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleCharge
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleCompose
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleCondition
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleExits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleInstances
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSinglePast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleRestoration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleValues
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledUncutCorrection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledWidthGraph
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.FlagSequences.ExponentTransport
/-! # The selected square after a normalized first-order promotion -/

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


variable {w : Fin (E.d+1)} {Y₀ : ScheduledPromotionReplay E
  (packetOrdinaryFlag E.field.core E.anchors) (scheduledSamples E w)}
  {U : Y₀.Calibrated} (G : U.Solution w)

open private ScheduledRatioGraph.raised_same from Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleCharge

variable {q N : ℕ} (S : Rows V q) (X : ScheduledActiveRows E q)

theorem promoted_condition (uncut : E.NoCut) (z : Fin E.n) (last : z.val+1 = E.n)
    (old : (R.square S X.vary X.unit X.frozen).Conditioned (values V ∘ R.clock) N)
    (charges : R.PaidIn (values V ∘ R.clock))
    (step : ∃ L : ℝ, 0 < L ∧ ∀ᶠ a in atTop,
      let A := G.ratioGraph.jacobian Y₀.paired z (X.slice z) (G.result.anchors.point a)
      A.IsInvertible ∧ ‖A.inverse‖ ≤ L * (values V (R.clock (G.selected a)) ^ 2)⁻¹) :
    ∃ (t : ℕ → ℕ) (ht : StrictMono t) (Q : V.Past (G.result.selectAnchors t ht)),
      (∀ᶠ x in G.result.sourceFilter,
        Q.mark.input =ᶠ[𝓝 x] R.mark.input ∘ G.ratioGraph.projection Y₀.paired) ∧
      Q.ConditionedAt q (fun a => |Q.centerSum ((G.result.selectAnchors t ht).anchors.point a)|) (2+N) := by
  obtain ⟨t, ht, Q, tick, read, paid⟩ := R.first_graph G.ratioGraph uncut Y₀.history Y₀.samples
  have inv := R.first_conditioned S G.ratioGraph z (X.slice z) X.frozen Q
    Y₀.history.2.1 last Y₀.history.1.strict Y₀.samples read old (J := 2) step
  have eq : (fun a => |Q.centerSum ((G.result.selectAnchors t ht).anchors.point a)|) =
      (values V ∘ R.clock) ∘ (Y₀.clock ∘ Y₀.selected) ∘ G.chart.subsequence ∘ t := by
    funext a
    refine (congrArg (fun z : ℝ => |z|) (Q.center_sum_hit a)).trans ?_
    rw [tick]
    rfl
  refine ⟨t, ht, Q, read, ?_⟩
  refine (congrArg (fun σ => Q.ConditionedAt q σ (2+N)) eq).mpr ?_
  refine ⟨?_, _, Q.covers_square S _ _ _, inv⟩
  have safe := (selected_moves G.result (G.uncut (Y₀.history.noCut uncut)) t ht).1
  obtain ⟨β, K, cost, bound⟩ := charges
  have same : HEq (extendScaleCoefficient Y₀.paired.node β) (G.ratioGraph.raised Y₀.paired β) :=
    ScheduledRatioGraph.raised_same G.chart.oldNode G.scale G.node _
  have den := Q.denominators_of_charges safe (β := G.ratioGraph.raised Y₀.paired β) ((paid β cost).change same)
  have along := (G.strict.comp ht).tendsto_atTop
  obtain ⟨_, _, on⟩ := old
  refine den.change (a := K) (along.eventually (on.mono fun _ h => h.1)) ?_
  filter_upwards [along.eventually bound] with a h
  exact h.trans_eq (G.ratioGraph.raised_samples Y₀.paired Y₀.samples β (t a)).symm

#print axioms promoted_condition

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
