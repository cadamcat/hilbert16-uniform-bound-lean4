import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterRatio
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCalibratedPromotion
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterConfiguration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterFit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterIndependent
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterModerate
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterOpening
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPromotion
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPromotionReference
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRealized
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterScale
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterTarget
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterThickness
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentChart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEarlierWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionScales
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLowerBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayParameter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayRatios
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledResidualDirection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessOpening
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledWidthRatio
import Hilbert16.CleanRoom.Calculus.PreparedRouteWidthTransport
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
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # The exact calibrated lift for both independent substitutions -/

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

namespace Fit

variable {R} {ν : FlagExponent E.m} {c : ℝ} (U : R.Fit ν c) (O : U.Opening)
  (J : ScheduledCalibratedInput O.retest.result (O.retest.paired.slot (R.paired.slot V.widthSlot))
    (raiseExponent O.retest.paired.node (scheduledWidthExponent U.node ν l)) (fun x => c + x O.axis))

theorem small (formation : ScheduledPreparedFormationOn source) (ok : E.NoCut)
    (pos : 0 < ν) (hl : 0 < l) : Tendsto (baseWidth E ν l) atTop (𝓝 0) := by
  let e := (OrderIso.refl (Fin E.m)).toOrderEmbedding
  have strict := prepared_center_width_exponent_pos e ν pos l hl
  have near : E.NearSamples id E.anchors.point :=
    fun _ h => Eventually.of_forall fun _ => ⟨mem_ball_self h, fun _ => rfl⟩
  refine ((ok.monomial_decay formation strict).1.comp (near.tendsto_source strictMono_id)).congr fun a => ?_
  exact scheduled_width_read (E := E) (D := E) e ν l _ _ (fun _ => rfl)

theorem realize (laws : ScheduledPreparedRouteLaws source) (uncut : H.endpoint.NoCut)
    (graph : E.GraphRecipe) (ok : E.NoCut) (high : 1 < p) (pos : 0 < ν) (hl : 0 < l)
    (denom : R.Denominators (baseWidth E ν l)) {q N : ℕ} (W : Lower E R.position q)
    (reach : Covers (R := R) W) (conditioned : W.Conditioned (baseWidth E ν l) N)
    (order t : ℕ) (positive : 1 ≤ order) :
    Nonempty ((U.independent O J ok).Realized W N order t) := by
  obtain ⟨K, hK, close⟩ := U.close high
  have moderate := (U.independent O J ok).moderate laws.formation ok (small laws.formation ok pos hl)
    (Eventually.of_forall fun _ => Real.rpow_pos_of_pos (Real.exp_pos _) _) hK close denom
  exact (U.independent O J ok).realize W O.fresh_direction rfl laws uncut graph ok moderate reach conditioned order t positive

end Fit

namespace PromotionReference

variable {R} (U : R.PromotionReference)
  {Q : ScheduledPromotionReplay U.change.result
    (packetOrdinaryFlag U.change.result.field.core U.change.result.anchors) U.values}
  (Y₀ : Q.Calibrated) (prior : ScheduledRebasedStart Q.extension Q.result)
  {ξ : Fin (Q.result.n+Q.result.k)} (h : Q.Replacement ξ)
  (J : ScheduledCalibratedInput Q.result (Q.paired.slot (R.paired.slot V.widthSlot))
    Q.actualExponent Y₀.factor)

theorem realize (laws : ScheduledPreparedRouteLaws source) (uncut : H.endpoint.NoCut)
    (graph : E.GraphRecipe) (ok : E.NoCut) (high : 1 < p)
    (denom : R.Denominators (V.width.value ∘ R.clock)) {q N : ℕ} (W : Lower E R.position q)
    (reach : Covers (R := R) W) (conditioned : W.Conditioned (V.width.value ∘ R.clock) N)
    (order t : ℕ) (positive : 1 ≤ order) :
    Nonempty ((U.independent Y₀ ok prior h J).Realized W (2*N) order t) := by
  have hp := U.positive Y₀
  have zero := V.width.tends_zero.comp R.strict.tendsto_atTop
  have le : ∀ᶠ j in atTop, U.scaled Y₀ j ^ 2 ≤ V.width.value (R.clock j) :=
    rescale hp (fun j => V.width.positive (R.clock j)) zero
  have small : Tendsto (U.scaled Y₀) atTop (𝓝 0) := by
    have h := zero.div_const (U.unitValue Y₀)
    rw [zero_div] at h
    exact h
  have pos : ∀ᶠ j in atTop, 0 < U.scaled Y₀ j :=
    Eventually.of_forall fun _ => div_pos (V.width.positive _) hp
  obtain ⟨K, hK, close⟩ := U.close Y₀ high
  have moderate := (U.independent Y₀ ok prior h J).moderate laws.formation ok small pos hK close
    (denom.change pos le)
  exact (U.independent Y₀ ok prior h J).realize W h.fresh rfl laws uncut graph ok moderate reach
    (change_conditioning W conditioned pos le) order t positive

end PromotionReference

#print axioms Fit.small
#print axioms Fit.realize
#print axioms PromotionReference.realize

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
