import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRecordColumn
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAllColumns
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayComparisonInput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayDiscrepancy
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayExternal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayInvert
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLowerBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayTangent
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # Transporting the compensated column to the proposed physical square -/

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

open private scale_bound from Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLowerBounds

namespace External

variable {R} {B : Lower E p q} (U : B.External) (C : R.Coordinates q d)

theorem transfer (rows : C.lower = B.rows)
    (proj : ∀ v, R.pair.input (C.includeInputs v) = U.vary v)
    {ρ : ℕ → ℝ} {N t : ℕ} (conditioned : B.Conditioned ρ N)
    (record : U.Accurate (fun i => C.direct (row X i)) ρ t)
    (limit : Tendsto (fun a => R.trialWidth a / ρ (R.pair.clock a)) atTop (𝓝 1)) :
    ∃ L : ℝ, ∀ᶠ a in atTop,
      let x := R.pair.comparisonPoint a
      (C.lowerCenter x ∘L inl ℝ (Space q) ℝ).IsInvertible ∧
      ‖(C.lowerCenter x ∘L inl ℝ (Space q) ℝ).inverse‖ ≤ L * (R.trialWidth a ^ N)⁻¹ ∧
      ‖C.recordCenter x (scheduledCompensation (C.lowerCenter x)) - C.reference‖ ≤
        L * R.trialWidth a ^ t := by
  obtain ⟨K, pos, on⟩ := conditioned
  obtain ⟨M, hM, close⟩ := record
  let L := max (K * 2^N) (M * 2^t)
  refine ⟨L, ?_⟩
  filter_upwards [R.pair.strict.tendsto_atTop.eventually (on.and close),
    limit.eventually (ge_mem_nhds (by norm_num : (1:ℝ) < 2)),
    limit.eventually (le_mem_nhds (by norm_num : (1:ℝ)/2 < 1))] with a ha upper lower
  have hw : 0 < R.trialWidth a := Real.exp_pos _
  obtain ⟨⟨positive, reg, inv⟩, recs⟩ := ha
  have le : ρ (R.pair.clock a) ≤ 2 * R.trialWidth a := by
    linarith only [(le_div_iff₀ positive).mp lower]
  obtain ⟨eq, col⟩ := U.at_sample C rows proj a
  dsimp only
  rw [eq, col, U.lower]
  refine ⟨reg, inv.trans ((scale_bound positive hw pos ((div_le_iff₀ positive).mp upper) N).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))), ?_⟩
  have bound : M * ρ (R.pair.clock a) ^ t ≤ L * R.trialWidth a ^ t := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ positive.le le t) hM.le).trans ?_
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hw.le _)
  apply (pi_norm_le_iff_of_nonneg ((mul_nonneg hM.le (pow_nonneg positive.le t)).trans bound)).mpr
  intro j
  exact (recs (C.records j) (C.kept j)).trans bound

end External

end Lower

#print axioms Lower.External.transfer

end Hilbert16.CleanRoom.Route.ScheduledComparedLift
