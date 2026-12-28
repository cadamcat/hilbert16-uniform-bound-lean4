import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCommonCoordinates
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCommonProjection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEarlierUncut
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveNear
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTerminalCopy
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTerminalEntry
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledWidthProjection
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The earlier chart calibrated at the terminal physical point -/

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

open Hilbert16.FlagSequences


namespace Terminal.Promotion

variable {T₀ : Terminal V} {Q : T₀.Promotion} (I : Q.Earlier)

theorem earlier_near : I.position.before.NearSamples I.position.index (reference I) := by
  have balance : I.position.before.n + I.position.before.k =
      Q.position.position.before.n + Q.position.position.before.k + 1 :=
    (congrArg₂ Nat.add (common I).size.symm (common I).count.symm).trans Q.extension.balance
  have only := scheduled_only_extra I.paired balance I.extra
  have here := (Q.endpoint.chain.suffix_balls Q.uncut I.position I.member).near_samples
  refine scheduled_near_of_extra I.paired only (parameter_reference I) here
    (t := T₀.mark.position.index ∘ Q.base.index) ?_ ?_
  · intro ε pos
    have lower := (T₀.last.chain.suffix_balls T₀.uncut T₀.mark.position T₀.mark.member).near_samples
    filter_upwards [calibrated_inputs I, Q.base.strict.tendsto_atTop.eventually (lower ε pos)] with a eq h
    dsimp only [Function.comp_apply]
    rw [eq]
    exact h
  · intro ε pos
    filter_upwards [Q.base.strict.tendsto_atTop.eventually (T₀.near_physical ε pos)] with a h
    simp only [Function.comp_apply, physical_reference]
    exact h

set_option maxHeartbeats 1000000 in
theorem earlier_projection :
    ∃ (s : ℕ → ℕ) (Z : I.position.before.Correction) (W : ScheduledWidthProjection Q.extension.result Z.result),
      StrictMono s ∧ Z.index = I.position.index ∘ s ∧
        (∀ a, Z.result.anchors.point a = reference I (s a)) ∧
        (∀ a, W.input (Z.result.anchors.point a) = Q.extension.result.anchors.point (Q.clock (Q.actual.index (s a)))) ∧
        W.entry Q.replacement = I.parameter := by
  have good := Q.endpoint.chain.earlier_uncut Q.uncut I.position I.member
  have old := T₀.last.chain.earlier_uncut T₀.uncut _ T₀.mark.member
  have graph := (Q.endpoint.chain.suffix_map _ I.member).choose_spec.2.2.2.2 Q.graphRecipe
  obtain ⟨s, Z, hs, tick, points, _⟩ :=
    (earlier_near I).correct I.position.strict good (Eventually.of_forall fun _ => True.intro)
  have aligns (a) : (common I).input (Z.result.anchors.point a) =
      Q.extension.result.anchors.point (Q.clock (Q.actual.index (s a))) := by
    rw [points]
    exact (common I).recover _
  obtain ⟨W, _, _, _, input, entry⟩ := ScheduledSameChart.projection Q.extension (common I)
    Q.start old graph (I.deep.chronological I.same I.matched.2.2.1) (corresponding I)
    Z (Q.grows.comp (Q.actual.strict.comp hs)) aligns
  exact ⟨s, Z, W, hs, tick, points, fun a => by rw [input]; exact aligns a,
    (congrFun entry _).trans (same_parameter I)⟩

end Terminal.Promotion

#print axioms Terminal.Promotion.earlier_near
#print axioms Terminal.Promotion.earlier_projection

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
