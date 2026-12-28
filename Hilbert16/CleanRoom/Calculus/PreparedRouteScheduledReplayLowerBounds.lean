import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRecordColumn
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayComparisonInput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayDiscrepancy
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayEndpoint
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayInvert
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayTangent
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # Transport of lower conditioning from the center calculation -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledComparedLift

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.Retest Hilbert16.FlagSequences Hilbert16.EliminationCharts

variable {p : ScheduledPreparedPosition source (E.n+E.k)}
  {w : Fin (p.before.d+1)} {extra order target : ℕ} {X : ScheduledTransverseInput p.before D w extra}
  {ν : FlagExponent D.m} {r : Space D.n → ℝ} {s : ℕ → ℕ}
  (R : ScheduledComparedLift E D p X ν r s order target)

open ContinuousLinearMap

variable {q d : ℕ}

namespace Lower

variable {R} (B : Lower E p q) (C : R.Coordinates q d)

def Conditioned (ρ : ℕ → ℝ) (N : ℕ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ a in atTop, 0 < ρ a ∧ (B.jacobian a).IsInvertible ∧
    ‖(B.jacobian a).inverse‖ ≤ K * (ρ a ^ N)⁻¹

private theorem scale_bound {x w K : ℝ} (pos : 0 < x) (width : 0 < w)
    (hk : 0 < K) (le : w ≤ 2*x) (N : ℕ) :
    K * (x^N)⁻¹ ≤ K * 2^N * (w^N)⁻¹ := by
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hk.le
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos width N), inv_mul_le_iff₀ (pow_pos pos N), mul_comm, ← mul_pow]
  exact pow_le_pow_left₀ width.le le _

/-- In a fresh direction the old compensated column vanishes.
The entire center hypothesis for inversion therefore follows from
the old square at its original samples.
Source: `05-elimination.tex:333–345,367–381,750–767,818–834`. -/
theorem transfer (rows : C.lower = B.rows)
    (indep : ∀ v, R.pair.input (C.includeInputs v) = B.vary v.1) (zero : C.reference = 0)
    {ρ : ℕ → ℝ} {N : ℕ} (conditioned : B.Conditioned ρ N)
    (limit : Tendsto (fun a => R.trialWidth a / ρ (R.pair.clock a)) atTop (𝓝 1)) (accuracy : ℕ) :
    ∃ L : ℝ, ∀ᶠ a in atTop,
      let x := R.pair.comparisonPoint a
      (C.lowerCenter x ∘L inl ℝ (Space q) ℝ).IsInvertible ∧
      ‖(C.lowerCenter x ∘L inl ℝ (Space q) ℝ).inverse‖ ≤ L * (R.trialWidth a ^ N)⁻¹ ∧
      ‖C.recordCenter x (scheduledCompensation (C.lowerCenter x)) - C.reference‖ ≤
        L * R.trialWidth a ^ accuracy := by
  obtain ⟨K, pos, on⟩ := conditioned
  refine ⟨K * 2^N, ?_⟩
  filter_upwards [R.pair.strict.tendsto_atTop.eventually on,
    limit.eventually (ge_mem_nhds (by norm_num : (1:ℝ) < 2))] with a ha le
  have hw : 0 < R.trialWidth a := Real.exp_pos _
  obtain ⟨eq, col⟩ := B.at_sample C rows indep a
  dsimp only
  rw [eq, col, zero, sub_zero, norm_zero]
  exact ⟨ha.2.1, ha.2.2.trans (scale_bound ha.1 hw pos ((div_le_iff₀ ha.1).mp le) N), by positivity⟩

end Lower

#print axioms Lower.transfer

end Hilbert16.CleanRoom.Route.ScheduledComparedLift
