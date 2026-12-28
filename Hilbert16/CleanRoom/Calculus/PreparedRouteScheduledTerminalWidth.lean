import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterNumerical
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalDerivative
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCalibratedPromotion
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterScale
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionScales
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayRatios
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZero
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTerminalEntry
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Threshold
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The absolute transverse width at the physical reference -/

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

variable {T₀ : Terminal V} (Q : T₀.Promotion)

def factor := |Q.calibrated.factor Q.extension.result.b|

theorem positive : 0 < Q.factor := by
  apply abs_pos.mpr
  unfold ScheduledPromotionReplay.Calibrated.factor
  exact mul_ne_zero (by cases Q.extension.sign <;> simp [lateralSign]) (Real.exp_pos _).ne'

def sampled := Q.clock ∘ Q.actual.index

theorem sampled_strict : StrictMono Q.sampled := Q.grows.comp Q.actual.strict

def width (a : ℕ) := V.width.value (T₀.clock (Q.base.index a)) / Q.factor

theorem width_pos (a : ℕ) : 0 < Q.width a := div_pos (V.width.positive _) Q.positive

theorem width_small : Tendsto Q.width atTop (𝓝 0) := by
  have limit := (V.width.tends_zero.comp (T₀.strict.comp Q.base.strict).tendsto_atTop).div_const Q.factor
  rw [zero_div] at limit
  exact limit

theorem width_visible : Visible (alongFloor V.width (T₀.clock ∘ Q.base.index)
    (T₀.strict.comp Q.base.strict)) Q.width := by
  let δ := alongFloor V.width (T₀.clock ∘ Q.base.index) (T₀.strict.comp Q.base.strict)
  refine ⟨2, by omega, ?_⟩
  filter_upwards [δ.tends_zero.eventually (ge_mem_nhds (inv_pos.mpr Q.positive))] with a h
  change δ.value a ^ 2 ≤ |Q.width a|
  rw [abs_of_pos (Q.width_pos a), sq, width, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left h (δ.positive _).le

theorem signed_value (a : ℕ) :
    T₀.w (Q.base.index a) = Q.calibrated.factor
      (packetOrdinaryInput (Q.extension.result.anchors.point (Q.sampled a))) *
      Q.extension.result.field.monomial Q.extension.actualExponent
        (Q.extension.result.anchors.point (Q.sampled a)) := by
  have eq := Q.calibrated.exact (Q.sampled a)
  rw [Q.aligned]
  refine eq.trans ?_
  unfold ScheduledPromotionReplay.Calibrated.factor
  ring

theorem width_ratio (floor : V.TransverseFloor) :
    Tendsto (fun j => Q.extension.result.field.monomial Q.extension.actualExponent
      (Q.extension.result.anchors.point (Q.sampled j)) / Q.width j) atTop (𝓝 1) := by
  have cont : Continuous Q.calibrated.factor := by unfold ScheduledPromotionReplay.Calibrated.factor; fun_prop
  have converges := ((cont.tendsto Q.extension.result.b).comp
    Q.extension.result.anchors.ordinary_converges).abs.comp Q.sampled_strict.tendsto_atTop
  have limit := (tendsto_const_nhds (x := Q.factor)).div converges Q.positive.ne'
  change Tendsto _ _ (𝓝 (Q.factor / Q.factor)) at limit
  rw [div_self Q.positive.ne'] at limit
  refine limit.congr fun a => ?_
  let x := Q.extension.result.anchors.point (Q.sampled a)
  let m := Q.extension.result.field.monomial Q.extension.actualExponent x
  have pos : 0 < m := Real.exp_pos _
  have full : V.width.value (T₀.clock (Q.base.index a)) = m * |Q.calibrated.factor (packetOrdinaryInput x)| := by
    refine (floor _).trans ((V.ambient_width _).trans ?_)
    change |T₀.w (Q.base.index a)| = _
    rw [Q.signed_value, abs_mul, mul_comm, abs_of_pos pos]
  change Q.factor / |Q.calibrated.factor (packetOrdinaryInput x)| = m / (_ / Q.factor)
  rw [full, div_div_eq_mul_div, mul_div_mul_left _ _ pos.ne']

end Terminal.Promotion

#print axioms Terminal.Promotion.positive
#print axioms Terminal.Promotion.sampled_strict
#print axioms Terminal.Promotion.width_pos
#print axioms Terminal.Promotion.width_small
#print axioms Terminal.Promotion.width_visible
#print axioms Terminal.Promotion.signed_value
#print axioms Terminal.Promotion.width_ratio

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
