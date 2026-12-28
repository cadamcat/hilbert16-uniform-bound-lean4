import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalDerivative
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterConfiguration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCorrectedWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRealized
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterScaled
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterTarget
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPhysicalDist
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAmplitude
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayDiscrepancy
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayEndpoint
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayWidthAgreement
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
/-! # The retained argument at the corrected sample -/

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


namespace Independent.Realized

variable {R} {ρ : ℕ → ℝ} {U : R.Independent ρ}
  {q N t order : ℕ} {W : Lower E R.position q} (J : U.Realized W N order t)

def sample (a : ℕ) := J.replay.physical (J.correction.result.anchors.point a)

theorem sample_hit (a : ℕ) :
    R.paired.project (J.sample a) = V.ambient.endpoint.anchors.point (R.clock (J.selected a)) :=
  (J.points a).1

theorem sample_dist (standard : U.reference = R.target) (a : ℕ) :
    dist (J.sample a) (R.target (J.selected a)) ≤ J.cost * J.replay.referenceWidth (J.correction.index a) ^ t := by
  obtain ⟨_, read, _⟩ := U.readings J.replay
  have eq : U.argument.input (J.replay.reference (J.correction.index a)) = R.target (J.selected a) :=
    (read _).trans (congrFun standard _)
  rw [← eq]
  refine le_trans ?_ (J.points a).2.records
  refine scheduled_physical_dist R.paired U.argument R.passive (Fin.last n) rfl
    (J.replay.complete.admissible _ (J.correction.result.anchors.admissible a))
    (U.prepared.result.anchors.admissible _) ?_
  rw [eq, R.project_target]
  exact J.sample_hit _

theorem sample_error (standard : U.reference = R.target) {σ : ℕ → ℝ} {M a : ℕ}
    (scale : U.Scaled σ M) (depth : a ≤ t) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ j in atTop, dist (J.sample j) (R.target (J.selected j)) ≤ B * σ (J.selected j) ^ a := by
  obtain ⟨_, _, limit⟩ := U.readings J.replay
  have cost := J.positive
  refine ⟨J.cost * 4^t, by positivity, ?_⟩
  filter_upwards [J.correction.strict.tendsto_atTop.eventually
      (limit.eventually (ge_mem_nhds (by norm_num : (1:ℝ) < 2))),
    J.strict.tendsto_atTop.eventually U.discrepancy, J.strict.tendsto_atTop.eventually scale.major,
    J.strict.tendsto_atTop.eventually (scale.small.eventually (ge_mem_nhds one_pos))] with j ratio pos le low
  have eq : J.replay.referenceWidth (J.correction.index j) ≤ 2 * ρ (J.selected j) :=
    (div_le_iff₀ pos.1).mp ratio
  have h : J.replay.referenceWidth (J.correction.index j) ≤ 4 * σ (J.selected j) := by
    linarith only [eq, le]
  have hp : 0 < J.replay.referenceWidth (J.correction.index j) := Real.exp_pos _
  refine (J.sample_dist standard j).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hp.le h t).trans ?_) cost.le
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (scale.positive _).le low depth) (by positivity)

end Independent.Realized
#print axioms Independent.Realized.sample_hit
#print axioms Independent.Realized.sample_dist
#print axioms Independent.Realized.sample_error

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
