import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterConfiguration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterTarget
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEarlierUncut
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFollowReference
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAmplitude
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFeedback
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFamily
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReturned
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReturnedValues
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReuseInput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTerminalEntry
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTerminalMonomial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTerminalSlope
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledWidthProjection
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.Retest.PrefixSupport
/-! # Opening the parameter of the returned calculation -/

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


namespace Terminal.Promotion.Returned

variable {T₀ : Terminal V} {Q : T₀.Promotion} {I : Q.Earlier} {X : Realization I}
  {R} (J : Returned X R)

theorem positive : 0 < J.μ := by
  have pos := raiseExponent_strictMono J.g.node (Q.strict_width (E := X.change.result) X.projection)
  change raiseExponentAdd J.g.node 0 < _ at pos
  rwa [map_zero] at pos

theorem discrepancy {K : ℝ} (pos : 0 ≤ K) {a : ℕ} (depth : 2 ≤ a)
    (bound : ∀ᶠ j in atTop, dist (R.target j) (J.ref j) ≤ K * J.ρ j ^ a) :
    ∀ᶠ j in atTop, dist (R.target j) (J.ref j) ≤ 1/2 * J.ρ j := by
  have small := J.width_small.const_mul K
  rw [mul_zero] at small
  filter_upwards [bound, J.width_small.eventually (ge_mem_nhds one_pos),
    small.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with j h one half
  refine h.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (J.width_pos j).le one depth) pos).trans ?_)
  rw [sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right half (J.width_pos j).le

set_option maxHeartbeats 1500000 in
/-- The selected correction is made after obtaining the error
estimate. No extra active argument is inserted by this operation.
Source: `05-elimination.tex:836–861`. -/
theorem open_reference (laws : ScheduledPreparedRouteLaws source) (floor : V.TransverseFloor)
    (ok : E.NoCut) (graph : E.GraphRecipe) (family : ScheduledRetestFamily E)
    (bound : ∀ᶠ a in atTop, dist (R.target a) (J.ref a) ≤ 1/2 * J.ρ a) :
    ∃ U : R.Independent J.ρ, U.input.n + U.input.k = R.position.before.n + R.position.before.k ∧
      U.prepared.ratio U.prepared.result.b ≠ 0 ∧ U.width = raiseExponent U.paired.node J.μ ∧
      U.parameter = U.paired.position J.η ∧ U.reference = J.ref := by
  have old := E.chain.earlier_uncut ok R.position R.member
  obtain ⟨s, Z, hs, index, points, value⟩ :=
    (J.near ok bound).correct R.position.strict old (J.signed ok bound)
  have hits (a) : J.g.project (Z.result.anchors.point a) = X.change.result.anchors.point (J.t (s a)) := by
    rw [points]
    exact J.read_reference _
  let B₀ := ScheduledWidthProjection.follow J.g X.change Z J.pass old J.reads
    (J.strict.comp hs) hits
  have ratio := J.relative floor ok bound
  have slope := Q.direct X.projection
  rw [X.parameter] at slope
  obtain ⟨c, pos, direct⟩ := slope
  have send := B₀.direct direct
  refine R.reuse laws ok graph family J.project_reference
    (bound.mono fun a h => ⟨J.width_pos a, h⟩) hs Z index points J.fresh J.positive
    (r := J.r) (B₀.ratio (Q.form X.projection)) (fun _ => Q.nonzero X.projection _)
    (B₀.independent (Q.independent X.projection)) ?_ ?_ ⟨c, pos, send⟩
  · intro a
    unfold scheduledSamples
    rw [points]
    exact value a
  · refine (ratio.comp hs.tendsto_atTop).congr fun a => ?_
    exact congrArg (fun y => R.position.before.field.monomial J.μ y / J.ρ (s a)) (points a).symm

end Terminal.Promotion.Returned

#print axioms Terminal.Promotion.Returned.positive
#print axioms Terminal.Promotion.Returned.discrepancy
#print axioms Terminal.Promotion.Returned.open_reference

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
