import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterNumerical
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCommonCoordinates
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEarlierUncut
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledLineStep
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveNear
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionScales
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReferenceLine
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZero
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceSequences
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTerminalCopy
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTerminalEntry
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTerminalProjection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTerminalWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledWidthProjection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledWidthRatio
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Threshold
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.Retest.PrefixSupport
/-! # The promoted monomial on the active terminal chart -/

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


namespace Terminal.Promotion

variable {T₀ : Terminal V} {Q : T₀.Promotion} (I : Q.Earlier)

theorem distance (high : 1 < p) (floor : V.TransverseFloor) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ j in atTop,
      dist (I.position.input (Q.endpoint.anchors.point j)) (reference I j) ≤ K * Q.width j := by
  obtain ⟨K, pos, on⟩ := V.line.step_bound high
  have hp := Q.positive
  have balance : I.position.before.n + I.position.before.k =
      Q.position.position.before.n + Q.position.position.before.k + 1 :=
    (congrArg₂ Nat.add (common I).size.symm (common I).count.symm).trans Q.extension.balance
  have only := scheduled_only_extra I.paired balance I.extra
  refine ⟨(K+1)*Q.factor, by positivity, ?_⟩
  filter_upwards [calibrated_inputs I, Q.base.strict.tendsto_atTop.eventually (T₀.error 1),
    (T₀.strict.comp Q.base.strict).tendsto_atTop.eventually on] with j eq low step
  rw [dist_comm, width, mul_assoc, mul_div_cancel₀ _ hp.ne', add_mul, one_mul]
  refine (scheduled_dist_of_extra I.paired only (parameter_reference I j)).trans ?_
  rw [physical_reference, eq]
  refine (dist_triangle _ (T₀.center (Q.base.index j)) _).trans (add_le_add ?_ ?_)
  · refine (T₀.mark.paired.line_dist (Fin.last n) (T₀.center (Q.base.index j)) _).trans_le ?_
    rw [floor]
    exact step
  · rw [dist_eq_norm]
    exact low.trans_eq (pow_one _)

variable {s : ℕ → ℕ} (hs : StrictMono s) (Z : I.position.before.Correction)
    (W : ScheduledWidthProjection Q.extension.result Z.result)
    (points : ∀ a, Z.result.anchors.point a = reference I (s a))
    (align : ∀ a, W.input (Z.result.anchors.point a) = Q.extension.result.anchors.point (Q.sampled (s a)))

include hs points align in
theorem earlier_ratio (floor : V.TransverseFloor) :
    Tendsto (fun a => I.position.before.field.monomial (raiseExponent W.node Q.extension.actualExponent)
      (reference I (s a)) / Q.width (s a)) atTop (𝓝 1) := by
  refine ((Q.width_ratio floor).comp hs.tendsto_atTop).congr' ?_
  have on := Z.result.near_self.tendsto_source strictMono_id
  filter_upwards [on.eventually (W.value Q.extension.actualExponent)] with a h
  change _ / Q.width (s a) = _
  rw [← points]
  exact congrArg (· / Q.width (s a)) ((congrArg (Q.extension.result.field.monomial Q.extension.actualExponent)
    (align a).symm).trans h.self_of_nhds.symm)

include hs points align in
set_option maxHeartbeats 800000 in
/-- Moving from the physical reference to the projected terminal
records preserves the strict width. The test only uses the current
monomial on the earlier independent product.
Source: `05-elimination.tex:120–155,836–849,984–1016`. -/
theorem projected_ratio (formation : ScheduledPreparedFormationOn source)
    (high : 1 < p) (floor : V.TransverseFloor) :
    Tendsto (fun a => I.position.before.field.monomial (raiseExponent W.node Q.extension.actualExponent)
      (I.position.input (Q.endpoint.anchors.point (s a))) / Q.width (s a)) atTop (𝓝 1) := by
  have r := earlier_ratio I hs Z W points align floor
  obtain ⟨K, hK, close⟩ := distance I high floor
  let μ := raiseExponent W.node Q.extension.actualExponent
  have pos : 0 < μ := by
    have h := raiseExponent_strictMono W.node Q.extension.actualExponent_positive
    change raiseExponentAdd W.node 0 < _ at h
    rwa [map_zero] at h
  let y (a : ℕ) := I.position.input (Q.endpoint.anchors.point (s a))
  have gap : ∀ᶠ a in atTop, dist (y a) (reference I (s a)) ≤
      (K*2) * I.position.before.field.monomial μ (reference I (s a)) := by
    filter_upwards [hs.tendsto_atTop.eventually close,
      r.eventually (le_mem_nhds (by norm_num : (1:ℝ)/2 < 1))] with a h le
    rw [mul_assoc]
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hK.le)
    calc
      Q.width (s a) = 2 * (1/2 * Q.width (s a)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((le_div_iff₀ (Q.width_pos (s a))).mp le) zero_le_two
  have ok := Q.endpoint.chain.earlier_uncut Q.uncut I.position I.member
  have near : I.position.before.NearSamples (I.position.index ∘ s) (reference I ∘ s) :=
    fun ε hε => hs.tendsto_atTop.eventually (earlier_near I ε hε)
  have old := (Q.endpoint.chain.suffix_balls Q.uncut I.position I.member).near_samples
  have small := near.width_ratio (I.position.strict.comp hs) ok formation pos (mul_pos hK zero_lt_two)
    (y := y) gap (by
      filter_upwards [hs.tendsto_atTop.eventually (old 1 one_pos), near 1 one_pos] with a h g i
      exact (h.2 i).trans (g.2 i).symm)
  have both := small.2.mul r
  rw [one_mul] at both
  exact both.congr fun a => div_mul_div_cancel₀ (Real.exp_pos _).ne'

end Terminal.Promotion

#print axioms Terminal.Promotion.distance
#print axioms Terminal.Promotion.earlier_ratio
#print axioms Terminal.Promotion.projected_ratio

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
