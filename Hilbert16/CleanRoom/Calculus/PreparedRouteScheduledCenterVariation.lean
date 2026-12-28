import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterConfiguration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCorrectedWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterHeld
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPhysicalRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRealized
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledParameterPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledParameterRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPhysicalInverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixForward
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRecordColumn
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAmplitude
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayExtendColumns
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayExternal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLowerBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceSequences
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
/-! # The compensated exogenous direction in a new replay -/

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


variable {q N : ℕ} {ξ : Fin (E.n+E.k)} (S : Rows V q) (X : ScheduledParameterRows E q ξ)

def compensated (a : ℕ) := scheduledCompensation ((R.parameterColumn S X).physical a)

theorem compensated_bound {ρ : ℕ → ℝ} (small : Tendsto ρ atTop (𝓝 0)) (ok : E.NoCut)
    (bound : R.WithParameter S ξ ρ N) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ a in atTop, ‖R.compensated S X a‖ ≤ B * (ρ a ^ N)⁻¹ := by
  obtain ⟨K, pos, on⟩ := R.conditioned_parameter S X bound
  obtain ⟨L, hL, forward⟩ := ok.common_forward 1
  refine ⟨1 + K*L, by positivity, ?_⟩
  filter_upwards [on, small.eventually (ge_mem_nhds one_pos),
    (E.near_self.tendsto_source strictMono_id).eventually forward] with a h low cap
  let U := R.parameterColumn S X
  have inv : ‖(U.physical a ∘L ContinuousLinearMap.inl ℝ (Space q) ℝ).inverse‖ ≤
      K * (ρ a ^ N)⁻¹ := by rw [U.lower]; exact h.2.2
  have step : ‖U.vary (0,1)‖ ≤ 1 := by
    refine (U.vary.le_of_opNorm_le U.unit _).trans ?_
    rw [one_mul, Prod.norm_def, norm_zero, norm_one, max_eq_right zero_le_one]
  have estimate : ‖U.physical a (0,1)‖ ≤ L := by
    have le : ‖fderiv ℝ R.position.input (E.anchors.point a)‖ ≤ L := by
      rw [← norm_iteratedFDeriv_one]
      exact (cap.2 _ R.member).2.2 1 le_rfl le_rfl
    have size := ((fderiv ℝ R.position.input (E.anchors.point a)).le_of_opNorm_le le _).trans
      (mul_le_of_le_one_right hL.le step)
    exact (pi_norm_le_iff_of_nonneg hL.le).mpr fun j =>
      (norm_le_pi_norm _ ((R.parameterSquare S X).rows j)).trans size
  refine (scheduled_compensation_bound _ inv estimate).trans ?_
  rw [add_mul, one_mul, mul_right_comm K]
  exact add_le_add ((one_le_inv₀ (pow_pos h.1 _)).mpr (pow_le_one₀ h.1.le low)) le_rfl

namespace Independent.Realized

variable {R S X} {ρ : ℕ → ℝ} {U : R.Independent ρ} {t order : ℕ}
    (J : U.Realized (R.parameterSquare S X) N order t)

def initialDirection (a : ℕ) :=
  J.replay.pair.extendDirections X.vary 0 (R.compensated S X (J.selected a))

theorem initial_frozen (a : ℕ) : ScheduledFrozen J.correction.result (J.initialDirection a) :=
  J.replay.pair.extension_frozen X.vary 0 X.frozen _

theorem initial_input (a : ℕ) :
    J.replay.pair.input (J.initialDirection a) = X.vary (R.compensated S X (J.selected a)) :=
  J.replay.pair.extended _ _ _

theorem initial_parameter (a : ℕ) : J.initialDirection a J.parameter = 1 :=
  (congrFun (J.initial_input a) ξ).trans (X.parameter _)

theorem parameter_active (i) :
    J.parameter ≠ Fin.natAdd J.correction.result.n (J.correction.result.oldFree i) := by
  intro eq
  have h := J.initial_parameter 0
  rw [eq, J.initial_frozen 0 i] at h
  exact zero_ne_one h

theorem initial_bound {σ : ℕ → ℝ} {B : ℕ} (small : Tendsto σ atTop (𝓝 0)) (ok : E.NoCut)
    (bound : R.WithParameter S ξ σ B) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ a in atTop, ‖J.initialDirection a‖ ≤ K * (σ (J.selected a) ^ B)⁻¹ := by
  obtain ⟨K, pos, on⟩ := R.compensated_bound S X small ok bound
  refine ⟨K, pos, ?_⟩
  have unit := J.replay.pair.unit_extension X.vary 0 X.unit (by rw [norm_zero]; exact zero_le_one)
  filter_upwards [J.strict.tendsto_atTop.eventually on] with a h
  exact (((J.replay.pair.extendDirections X.vary 0).le_of_opNorm_le unit _).trans_eq (one_mul _)).trans h

end Independent.Realized

#print axioms compensated_bound
#print axioms Independent.Realized.initial_frozen
#print axioms Independent.Realized.initial_input
#print axioms Independent.Realized.initial_parameter
#print axioms Independent.Realized.parameter_active
#print axioms Independent.Realized.initial_bound

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
