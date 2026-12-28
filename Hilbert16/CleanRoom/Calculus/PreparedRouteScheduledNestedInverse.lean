import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAdjoinedPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAdjoinedReplay
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterConfiguration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCorrectedWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterFrontInput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterHeld
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterJetClock
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPastLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPhysicalRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterReady
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRealized
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterReturn
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterScaled
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterStationary
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredDemand
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredResponse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledHeldInverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedLocation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedParent
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedRecords
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedReturn
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedTrace
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledParameterPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledParameterRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPhysicalInverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAllColumns
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAmplitude
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLowerBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionComposition
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleActive
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleExits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
/-! # The inverse price and derivative of the returning records -/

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


variable {Tag' : Type} {m' k' n' d' : ℕ} {F' : FlagSignature m' k'} {free' : Fin k₀ ↪o Fin k'}
    {b' : Space n'} {u' : Space 1}
    {Y' : Fin (d'+1) → RealPacketField Tag' F' (n'+1) (Fin.append b' u')}
    {B' : PacketRegimeWitness (Y' 0).core} {H' : ScheduledPreparedChain source free' Y' B'}
    {i' : Fin (d'+1)} {p' l' : ℕ} {C' : ScheduledEvenCenter H' i' p' l'} {V' : C'.VisibleCall}


namespace Terminal.Parent.Location.Trace

variable {T₀ : Terminal V} {Q : V'.Past H.endpoint} {β : Space m} {S : T₀.Parent Q β}
    {D : S.terminal.Supply} {I : S.terminal.Occurrence D} {K : T₀.Occurrence (S.lower D)}
    {R} {L : S.Location I K} {J : Records K R}
    {ρ : ℕ → ℝ} {U : R.Independent ρ} {q N t order : ℕ}
    {Y₁ : Rows V q} {X : ScheduledParameterRows E q J.ξ}
    (Z : L.Trace J) (G : U.Paired Z.prior) (A₁ : U.Realized (R.parameterSquare Y₁ X) N order t)

namespace Return

variable {Z G A₁} (W : Z.Return G A₁)


open ContinuousLinearMap

variable {q₀ N₀ M : ℕ} (Y₀ : Rows V' q₀)

set_option maxHeartbeats 1300000 in
theorem inverse (formation : ScheduledPreparedFormationOn source) (old : H.endpoint.NoCut)
    (scale : U.Scaled J.ρ M) (fresh : U.parameter ∉ range U.paired.position)
    (ready : Q.Ready Y₀ (V'.width.value ∘ Q.clock) N₀) :
    W.past.WithParameter Y₀ W.records.ξ W.records.ρ ((2*(M+1))*(4*N+1) + 2*N₀) := by
  obtain ⟨C₁, pos, on⟩ := A₁.scaled_inverse formation scale old fresh
  obtain ⟨_, X₀, B₀, hB, initial⟩ := ready
  refine ⟨C₁*B₀, mul_pos pos hB, ?_⟩
  filter_upwards [W.strict.tendsto_atTop.eventually on, W.observed Y₀, W.cost_le,
    (A₁.atInput_strict.comp W.strict).tendsto_atTop.eventually initial] with j lift read low h
  refine ⟨W.records.positive j, fun v => ?_⟩
  rw [Q.square_jacobian] at h
  let L₀ := fderiv ℝ (Q.observe Y₀) (H.endpoint.anchors.point (A₁.atInput (W.s j))) ∘L X₀.vary
  let u := L₀.inverse v
  obtain ⟨d, held, keep, hit, cap⟩ := lift (X₀.vary u) (X₀.frozen u)
  refine ⟨d, held, keep, (read d).trans ?_, ?_⟩
  · exact (congrArg (fderiv ℝ (Q.observe Y₀)
      (H.endpoint.anchors.point (A₁.atInput (W.s j)))) hit).trans (h.2.1.self_apply_inverse v)
  · have hw := W.records.positive j
    have inv : ‖L₀.inverse‖ ≤ B₀ * (W.records.ρ j ^ (2*N₀))⁻¹ := by
      rw [pow_mul]
      exact h.2.2.trans (mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos (pow_pos hw _) _)
        (pow_le_pow_left₀ (pow_pos hw _).le low N₀)) hB.le)
    have step : ‖X₀.vary u‖ ≤ B₀ * (W.records.ρ j ^ (2*N₀))⁻¹ * ‖v‖ :=
      ((X₀.vary.le_of_opNorm_le X₀.unit u).trans_eq (one_mul _)).trans (L₀.inverse.le_of_opNorm_le inv _)
    have eq : J.ρ (A₁.selected (W.s j)) = W.records.ρ j := congrFun W.cost.symm _
    rw [eq] at cap
    refine cap.trans ((mul_le_mul_of_nonneg_left step (by positivity)).trans_eq ?_)
    rw [pow_add, mul_inv]
    ring

private theorem component {m : ℕ} {x y : Space m} {K : ℝ} (h : ‖x - y‖ ≤ K) (j : Fin m) :
    ‖x j - y j‖ ≤ K := (norm_le_pi_norm (x-y) j).trans h

set_option maxHeartbeats 1600000 in
theorem response (formation : ScheduledPreparedFormationOn source) (front : U.Front)
    (ok : E.NoCut) (old : H.endpoint.NoCut) (orderPos : 1 ≤ order)
    (parameter : U.parameter ∉ range U.paired.position) (scale : U.Scaled J.ρ M)
    {a b₁ : ℕ} (bound : R.WithParameter Y₁ J.ξ J.ρ b₁)
    (depth : t = a+(2*(M+1))*(4*N+1)+b₁)
    (response : R.Response Y₁ J.ξ (Pi.single (J.g.position K.parameter) 1) J.ρ (a+(2*(M+1))*(4*N+1))) :
    W.past.Response Y₀ W.records.ξ (Pi.single (W.records.g.position I.parameter) 1) W.records.ρ a := by
  obtain ⟨C₁, pos, stationary⟩ := A₁.stationary G formation front ok old orderPos parameter
    scale bound J.fresh Z.held depth response
  refine ⟨C₁, pos, ?_⟩
  filter_upwards [W.strict.tendsto_atTop.eventually stationary, W.observed Y₀] with j h read
  obtain ⟨d, held, unit, hit, cap⟩ := h
  refine ⟨d, held, unit, (read d).trans ?_, fun i _ => ?_⟩
  · exact (congrArg (fderiv ℝ (Q.observe Y₀)
      (H.endpoint.anchors.point (A₁.atInput (W.s j)))) hit).trans (map_zero _)
  · have eq : J.ρ (A₁.selected (W.s j)) = W.records.ρ j := congrFun W.cost.symm _
    rw [eq, ← Z.g.comp_position G.g I.parameter] at cap
    exact component cap i

end Return

end Terminal.Parent.Location.Trace

#print axioms Terminal.Parent.Location.Trace.Return.inverse
#print axioms Terminal.Parent.Location.Trace.Return.response

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
