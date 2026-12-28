import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRecordColumn
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayComparisonInput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayDiscrepancy
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFeedback
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayInvert
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayMatrixPower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayTangent
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayUniformBlocks
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayWidthAgreement
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # The physical inverse at the trial points -/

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

namespace Coordinates

variable {R} (C : R.Coordinates q d)

/-- Only the inverse of the lower block and a record estimate
for the center calculation are needed at the projected inputs.
The exponent of the full inverse is independent of the requested
record accuracy.
Source: `05-elimination.tex:333–388,847–861`. -/
theorem trial_inverse (member : p ∈ E.path) (orderPos : 1 ≤ order)
    (form : ScheduledRatio r) (formation : ScheduledPreparedFormationOn source) (positive : 0 < ν)
    {c K : ℝ} (pos : 0 < c) {N accuracy : ℕ} (depth : target = accuracy + 4*N) (precision : 1 ≤ accuracy)
    (direct : ∀ᶠ y in D.sourceFilter,
      c * D.field.monomial ν y ≤ |fderiv ℝ (ScheduledRatio.amplitude D ν r) y C.direct|)
    (lower : ∀ᶠ a in atTop,
      let x := R.pair.comparisonPoint a
      (C.lowerCenter x ∘L inl ℝ (Space q) ℝ).IsInvertible ∧
      ‖(C.lowerCenter x ∘L inl ℝ (Space q) ℝ).inverse‖ ≤ K * (R.trialWidth a ^ N)⁻¹ ∧
      ‖C.recordCenter x (scheduledCompensation (C.lowerCenter x)) - C.reference‖ ≤ K * R.trialWidth a ^ accuracy) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ a in atTop,
      let L := C.jacobian (R.pair.comparisonPoint a)
      L.IsInvertible ∧ ‖L.inverse‖ ≤ B * (R.trialWidth a ^ (4*N+1))⁻¹ := by
  obtain ⟨L, hL, costs⟩ := C.forward_bounds member
  let M := max K L
  have large : 0 < M := hL.trans_le (le_max_right _ _)
  have applied := C.invert member orderPos form formation positive pos large.le depth precision direct
  refine ⟨max 1 (scheduledInverseCost M c), le_max_left _ _, ?_⟩
  filter_upwards [lower, R.pair.comparison_limit.eventually costs,
    R.pair.comparison_limit.eventually applied, R.trial_small.eventually (ge_mem_nhds one_pos)]
    with a h bound here unit
  let x := R.pair.comparisonPoint a
  let ρ := R.trialWidth a
  have strict : 0 < ρ := Real.exp_pos _
  have one : 1 ≤ (ρ^N)⁻¹ := (one_le_inv₀ (pow_pos strict N)).mpr (pow_le_one₀ strict.le unit)
  have major : L ≤ M * (ρ^N)⁻¹ := (le_max_right K L).trans (le_mul_of_one_le_right large.le one)
  obtain ⟨⟨A, eq⟩, inv, record⟩ := h
  have inverse : ‖A.symm.toContinuousLinearMap‖ ≤ M * (ρ^N)⁻¹ := by
    rw [← eq, inverse_equiv] at inv
    exact inv.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  obtain ⟨_, _, regular, cost⟩ :=
    here A eq inverse (bound.1.trans major) (bound.2.1.trans major) (bound.2.2.trans major)
      (record.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg strict.le _)))
  exact ⟨regular, cost.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (inv_nonneg.mpr (pow_pos strict _).le))⟩

#print axioms trial_inverse

end Coordinates

end Hilbert16.CleanRoom.Route.ScheduledComparedLift
