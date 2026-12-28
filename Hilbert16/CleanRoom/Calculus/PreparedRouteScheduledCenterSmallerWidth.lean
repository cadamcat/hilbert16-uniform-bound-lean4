import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterRatio
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterConfiguration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCorrectedWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRealized
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRootRatio
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterThickness
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEarlierWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAmplitude
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayCentralZero
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayComparisonInput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayDiscrepancy
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySeparation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayWidthAgreement
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # The lower monomial at the promoted transverse scale -/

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


namespace Independent

variable {R} {ρ : ℕ → ℝ} (U : R.Independent ρ)
  {order target : ℕ} (L : U.Lift order target)

theorem trial_ratio (formation : ScheduledPreparedFormationOn source) (depth : 1 ≤ target) :
    Tendsto (fun a => L.trialWidth a / ρ (L.pair.clock a)) atTop (𝓝 1) := by
  obtain ⟨_, _, limit⟩ := U.readings L
  obtain ⟨ε, error⟩ := U.accurate_reference L
  have near := (L.calibrated_gap R.member U.prepared.form formation U.prepared.positive
    U.prepared.calibrated depth error).1
  have lim := near.mul limit
  rw [one_mul] at lim
  exact lim.congr fun a => div_mul_div_cancel₀ (Real.exp_pos _).ne'

/-- The lower monomial is smaller on the entire ordinary
product. Test it first at the trial points, where the old
coordinates are the exact inputs of the lower chart.
Source: `05-elimination.tex:295–304,387–400,818–834`. -/
theorem smaller_width (formation : ScheduledPreparedFormationOn source) (depth : 1 ≤ target)
    (graph : E.GraphRecipe) (pos : ∀ a, 0 < ρ a) {ν : FlagExponent E.m} (strict : 0 < ν)
    (hl : 0 < l)
    (limit : Tendsto (fun a => Fit.baseWidth E ν l a / ρ a) atTop (𝓝 0)) :
    Tendsto (fun x => preparedCenterRoot E.field ν l (L.pair.input x) /
      monomialValue L.result.field L.pair.width x) L.result.sourceFilter (𝓝 0) := by
  obtain ⟨e, _, _, _, _, _, _, _, hμ, read⟩ :=
    scheduled_earlier_width graph L.pair.center R.position R.member ν strict l hl
  have trial := (limit.comp L.pair.strict.tendsto_atTop).div (U.trial_ratio L formation depth) one_ne_zero
  rw [zero_div] at trial
  have test : Tendsto (fun a => R.position.before.field.monomial (scheduledWidthExponent e ν l)
      (L.central (L.pair.comparisonPoint a)) / L.trialWidth a) atTop (𝓝 0) := by
    refine trial.congr fun a => ?_
    rw [central, Function.comp_apply, L.pair.comparison_selected, (read _ (E.anchors.admissible _)).2.2]
    exact div_div_div_cancel_right₀ (pos (L.pair.clock a)).ne' _ _
  have full := L.central_zero formation R.member R.solved R.transverse U.aligned U.prepared.form depth
    hμ L.pair.comparison_limit test
  refine full.congr' ?_
  filter_upwards [(L.pair.maps.tendsto_source L.pair.strict).eventually L.pair.center.source_inside] with x hx
  exact congrArg (· / monomialValue L.result.field L.pair.width x) (read _ hx).2.2

end Independent

#print axioms Independent.trial_ratio
#print axioms Independent.smaller_width

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
