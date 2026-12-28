import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCalibratedPromotion
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledProjectedWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionScales
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFeedback
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayParameter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayRatios
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceSequences
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTerminalWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledWidthProjection
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.Retest.PrefixSupport
/-! # The calibrated transverse slope on a later product -/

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
    (U : ScheduledWidthProjection Q.extension.result E)

def μ := raiseExponent U.node Q.extension.actualExponent
def ratio (x : Space E.n) := Q.calibrated.factor (x ∘ U.ordinary)

theorem strict_width : 0 < Q.μ U := by
  have pos := raiseExponent_strictMono U.node Q.extension.actualExponent_positive
  change raiseExponentAdd U.node 0 < _ at pos
  rwa [map_zero] at pos

theorem form : ScheduledRatio (Q.ratio U) :=
  U.ratio (.promotion (lateralSign Q.extension.sign) Q.extension.constant Q.calibrated.weights)

theorem nonzero (x) : Q.ratio U x ≠ 0 :=
  mul_ne_zero (by cases Q.extension.sign <;> simp [lateralSign]) (Real.exp_pos _).ne'

theorem independent (x y : Space E.n) (eq : ∀ i : Fin E.n, i.val + 1 < E.n → x i = y i) :
    Q.ratio U x = Q.ratio U y :=
  U.independent (Q.calibrated.independent (D := Q.change.result)
    (w := T₀.mark.paired.slot V.widthSlot) T₀.mark.transverse) x y eq

/-- The direct column is evaluated on the independent product at
which the final transverse solve will be made. The same lower
constant works after any intervening passive insertions.
Source: `05-elimination.tex:103–155,345–378,836–861`. -/
theorem direct :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in E.sourceFilter, c * E.field.monomial (Q.μ U) x ≤
      |fderiv ℝ (ScheduledRatio.amplitude E (Q.μ U) (Q.ratio U)) x (Pi.single (U.entry Q.replacement) 1)| := by
  obtain ⟨c, pos, lower⟩ := Q.calibrated.parameter_derivative Q.inserted Q.old Q.start
  exact ⟨c, pos, U.direct lower⟩

theorem calibration {s : ℕ → ℕ}
    (copy : ∀ a, U.input (E.anchors.point a) = Q.extension.result.anchors.point (Q.sampled (s a))) :
    ∀ᶠ a in atTop, T₀.w (Q.base.index (s a)) = Q.ratio U (packetOrdinaryInput (E.anchors.point a)) *
      E.field.monomial (Q.μ U) (E.anchors.point a) := by
  have on := E.near_self.tendsto_source strictMono_id
  filter_upwards [on.eventually (U.amplitude Q.extension.actualExponent Q.calibrated.factor)] with a h
  have eq := h.self_of_nhds
  rw [Function.comp_apply, copy] at eq
  exact (Q.signed_value _).trans eq.symm

theorem limit_at {s : ℕ → ℕ} (hs : StrictMono s) (floor : V.TransverseFloor)
    (copy : ∀ a, U.input (E.anchors.point a) = Q.extension.result.anchors.point (Q.sampled (s a))) :
    Tendsto (fun a => E.field.monomial (Q.μ U) (E.anchors.point a) / Q.width (s a)) atTop (𝓝 1) := by
  refine ((Q.width_ratio floor).comp hs.tendsto_atTop).congr' ?_
  have on := E.near_self.tendsto_source strictMono_id
  filter_upwards [on.eventually (U.value Q.extension.actualExponent)] with a h
  have eq := h.self_of_nhds
  rw [Function.comp_apply, copy] at eq
  exact congrArg (· / Q.width (s a)) eq.symm

end Terminal.Promotion

#print axioms Terminal.Promotion.strict_width
#print axioms Terminal.Promotion.form
#print axioms Terminal.Promotion.nonzero
#print axioms Terminal.Promotion.independent
#print axioms Terminal.Promotion.direct
#print axioms Terminal.Promotion.calibration
#print axioms Terminal.Promotion.limit_at

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
