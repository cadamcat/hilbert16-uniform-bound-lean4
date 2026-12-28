import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalDerivative
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterConfiguration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCorrectedWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterJetMatch
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPhysicalRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRealized
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterTarget
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterVariation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledParameterPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledParameterRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPhysicalInverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRecordColumn
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAllColumns
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAmplitude
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayComparisonInput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayDerivativeMotion
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayDiscrepancy
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayEndpoint
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayExternal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPhysicalColumn
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
/-! # The retained column at the corrected physical sample -/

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
    {q N t order : ℕ} {ξ : Fin (E.n+E.k)} {S : Rows V q} {X : ScheduledParameterRows E q ξ}
    (J : U.Realized (R.parameterSquare S X) N order t)

private theorem pay_variation {x : ℝ} (pos : 0 < x) (M L : ℝ) {a B t : ℕ} (depth : t = a+B) :
    M * (8*x)^t * (L * (x^B)⁻¹) = M * 8^t * L * x^a := by
  rw [mul_pow, depth, pow_add x]
  field_simp

set_option maxHeartbeats 1300000 in
theorem initial_rows (formation : ScheduledPreparedFormationOn source) (ok : E.NoCut)
    (orderPos : 1 ≤ order) {σ : ℕ → ℝ} (small : Tendsto σ atTop (𝓝 0))
    (major : ∀ᶠ a in atTop, ρ a ≤ 2 * σ a)
    {B a : ℕ} (depth : t = a+B)
    (bound : R.WithParameter S ξ σ B)
    (direction : Space (R.position.before.n+R.position.before.k))
    (response : R.Response S ξ direction σ a) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ j in atTop, ∀ i, retainedRow R.position i →
      ‖fderiv ℝ J.replay.physical (J.correction.result.anchors.point j)
        (J.initialDirection j) i - direction i‖ ≤ K * σ (J.selected j) ^ a := by
  obtain ⟨K, hK, close⟩ := R.accurate_parameter S X bound direction response
  obtain ⟨L, hL, size⟩ := J.initial_bound small ok bound
  obtain ⟨M, hM, control⟩ := J.square.corrected_columns J.correction R.member orderPos J.positive
    (by omega : t ≤ (4*N+4+t)+4*N) (fun j => (J.points j).2)
  refine ⟨M * 8^t * L + K, by positivity, ?_⟩
  filter_upwards [J.strict.tendsto_atTop.eventually close, size, control,
    J.strict.tendsto_atTop.eventually major, J.strict.tendsto_atTop.eventually U.discrepancy,
    (J.ratio formation).eventually (ge_mem_nhds (by norm_num : (1:ℝ) < 2)),
    (J.ratio_trial formation).eventually (le_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
    J.tends_replay.eventually (Coordinates.physical_column J.replay R.member)]
    with j lower norm column high pos near ratio read i hi
  let w := J.replay.trialWidth (J.correction.index j)
  have hw : 0 < w := Real.exp_pos _
  have low : w ≤ 8 * σ (J.selected j) := by
    have left := (le_div_iff₀ hw).mp ratio
    have right := (div_le_iff₀ pos.1).mp near
    linarith only [left, right, high]
  have hp : 0 < σ (J.selected j) := by linarith only [low, hw]
  have gap := column (J.initialDirection j) i hi
  rw [J.initial_input, ← Real.norm_eq_abs] at gap
  rw [(read _).1 i hi, add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (gap.trans ?_) (lower i hi))
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.le low t) hM.le)
    norm (norm_nonneg _) (by positivity)).trans_eq ?_
  exact pay_variation hp M L depth


end Independent.Realized

#print axioms Independent.Realized.initial_rows

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
