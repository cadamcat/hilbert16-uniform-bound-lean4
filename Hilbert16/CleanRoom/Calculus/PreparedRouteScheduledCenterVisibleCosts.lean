import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterNumerical
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterActive
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterBoundedLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterConfiguration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCorrectedWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterJetClock
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRealized
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterReduced
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterSlotOrder
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparisonGerms
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledQuotientPower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAmplitude
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZero
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceSequences
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledVisibleCosts
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledWidthRatio
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Threshold
/-! # Width estimates at the corrected active input -/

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


theorem visible_parent {δ : NumericalWidth}
    (choice : (V.TransverseFloor ∧ Visible (alongFloor δ V.line.clock V.line.strict) V.line.transverse) ∨
      (V.width.value = δ.value ∘ V.line.clock ∧ FloorNegligible V.width V.line.transverse)) :
    Visible (alongFloor δ V.line.clock V.line.strict) V.width.value := by
  rcases choice with ⟨direct, sees⟩ | ⟨inherited, _⟩
  · exact sees.of_magnitude (Eventually.of_forall fun a => by rw [direct a, abs_abs])
  · refine ⟨1, one_pos, Eventually.of_forall fun a => ?_⟩
    rw [pow_one, abs_of_pos (V.width.positive _), inherited]
    exact le_rfl

namespace Lift

variable {R} (U : R.Lift)

theorem actual_visible (formation : ScheduledPreparedFormationOn source)
    {δ : NumericalWidth} (sees : Visible (alongFloor δ V.line.clock V.line.strict) V.width.value) :
    Visible (alongFloor δ U.actual.atInput U.actual.atInput_strict) U.actual.value := by
  have start := (sees.reindex R.clock R.strict).trans_width (θ := alongFloor V.width R.clock R.strict) U.visible
  have later := start.reindex U.actual.selected U.actual.strict
  exact later.shift_ratio (fun a => U.pos _) (U.actual.ratio formation)

theorem bounded_input (formation : ScheduledPreparedFormationOn source) (high : 1 < p) :
    ∀ᶠ a in atTop, |(Y i).value (B.point (U.actual.atInput a))| ≤ U.actual.value a := by
  have on := U.result.near_self.tendsto_source strictMono_id
  have limit := (U.actual.uncut.operand_limit U.reduced.read U.reduced.limit).comp on
  have small : Tendsto U.actual.value atTop (𝓝 0) :=
    (U.actual.uncut.monomial_decay formation U.actual.exponent_pos).1.comp on
  refine scheduled_magnitude_bound (x := U.actual.value) (y := fun a => (Y i).value (B.point (U.actual.atInput a)))
    (fun _ => Real.exp_pos _) small high (limit.congr' ?_)
  filter_upwards [on.eventually U.reduced.identity] with a h
  refine h.self_of_nhds.trans ?_
  rw [U.actual.read, ← U.hits]

end Lift

#print axioms visible_parent
#print axioms Lift.actual_visible
#print axioms Lift.bounded_input

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
