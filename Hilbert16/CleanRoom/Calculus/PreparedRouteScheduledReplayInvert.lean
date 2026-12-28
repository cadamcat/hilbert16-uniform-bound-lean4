import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentDivisor
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRecordColumn
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayBlocks
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFeedback
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayMatrixPower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySchur
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayTangent
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # Power conditioning of the completed transverse lift -/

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

def lowerCenter (x : Space (R.result.n+R.result.k)) := R.centerBlock x C.includeInputs C.lower
def recordCenter (x : Space (R.result.n+R.result.k)) := R.centerBlock x C.includeInputs C.records
def jacobian (x : Space (R.result.n+R.result.k)) := (C.lowerBlock x).prod (C.lastRow x)

/-- A single power pays the three available block bounds. The
fourfold loss is fixed before requesting the record precision.
Only the center lower inverse is assumed. The full inverse is
obtained after the differentiated record comparison.
Source: `05-elimination.tex:319–345,354–388`. -/
theorem invert (member : p ∈ E.path) (orderPos : 1 ≤ order)
    (form : ScheduledRatio r) (formation : ScheduledPreparedFormationOn source) (positive : 0 < ν)
    {c K : ℝ} (pos : 0 < c) (nonneg : 0 ≤ K) {N accuracy : ℕ}
    (depth : target = accuracy + 4*N) (precision : 1 ≤ accuracy)
    (direct : ∀ᶠ y in D.sourceFilter,
      c * D.field.monomial ν y ≤ |fderiv ℝ (ScheduledRatio.amplitude D ν r) y C.direct|) :
    ∀ᶠ x in R.result.sourceFilter,
      let ρ := monomialValue R.result.field R.pair.width x
      ∀ (A : Space q ≃L[ℝ] Space q),
      A.toContinuousLinearMap = C.lowerCenter x ∘L inl ℝ (Space q) ℝ →
      ‖A.symm.toContinuousLinearMap‖ ≤ K * (ρ^N)⁻¹ →
      ‖C.recordCenter x‖ ≤ K * (ρ^N)⁻¹ →
      ‖C.lowerBlock x (0, 1)‖ ≤ K * (ρ^N)⁻¹ →
      ‖C.lastRow x ∘L inl ℝ (Space q) ℝ‖ ≤ K * (ρ^N)⁻¹ →
      ‖C.recordCenter x (scheduledCompensation (C.lowerCenter x)) - C.reference‖ ≤ K * ρ^accuracy →
      ‖C.recordBlock x (scheduledCompensation (C.lowerBlock x)) - C.reference‖ ≤
        (K + (1+K^2) * (2*(1+K^2))) * ρ^accuracy ∧
      c * ρ / 4 ≤ |C.lastRow x (scheduledCompensation (C.lowerBlock x))| ∧
      (C.jacobian x).IsInvertible ∧
      ‖(C.jacobian x).inverse‖ ≤ scheduledInverseCost K c * (ρ^(4*N+1))⁻¹ := by
  let L := K + (1+K^2) * (2*(1+K^2))
  have hl : 0 ≤ L := by unfold L; positivity
  have limits := R.pair.uncut.monomial_zero R.pair.positive
  have lim := (limits.pow (accuracy + 3*N)).const_mul K
  rw [zero_pow (show accuracy + 3*N ≠ 0 by omega), mul_zero] at lim
  have before := (R.sends.tendsto_source R.strict).eventually direct
  have costs := R.inverse_records member orderPos C.includeInputs C.unit C.lower C.old C.records C.kept depth
  filter_upwards [R.pair.uncut.source_inside, costs, R.schur form formation positive pos hl,
    before, limits.eventually (ge_mem_nhds one_pos), lim.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with x hx bounds last lower unit small
  intro ρ A eq inv records column row old
  have width : 0 < ρ := Real.exp_pos _
  have gap : K * (ρ^N)⁻¹ * ρ^target ≤ 1/2 := by
    rw [show target = N + (accuracy + 3*N) by omega, pow_add, mul_assoc K, ← mul_assoc ((ρ^N)⁻¹),
      inv_mul_cancel₀ (pow_pos width N).ne', one_mul]
    exact small
  obtain ⟨⟨B, eqB, bound⟩, diff⟩ := bounds A K eq inv records column gap
  have regular : (C.lowerBlock x ∘L inl ℝ (Space q) ℝ).IsInvertible := by
    change (R.replayBlock x C.includeInputs C.lower ∘L inl ℝ (Space q) ℝ).IsInvertible
    rw [← eqB]
    exact isInvertible_equiv
  have cost : ‖(C.lowerBlock x ∘L inl ℝ (Space q) ℝ).inverse‖ ≤ 2 * (K * (ρ^N)⁻¹) := by
    unfold lowerBlock
    rw [← eqB, inverse_equiv]
    exact bound
  let v := scheduledCompensation (C.lowerBlock x)
  have variation : ‖C.recordBlock x v - C.reference‖ ≤ L * ρ^accuracy := by
    let u := C.recordCenter x (scheduledCompensation (C.lowerCenter x))
    have gap : ‖C.recordBlock x v - u‖ ≤ (1+K^2) * (2*(1+K^2)) * ρ^accuracy := diff
    have triangle : ‖C.recordBlock x v - C.reference‖ ≤ ‖C.recordBlock x v - u‖ + ‖u - C.reference‖ := by
      simpa only [dist_eq_norm] using dist_triangle (C.recordBlock x v) u C.reference
    refine triangle.trans ?_
    unfold L
    rw [add_mul, add_comm (K * _)]
    exact add_le_add gap old
  have dir : c * ρ ≤ |fderiv ℝ (ScheduledRatio.amplitude D ν r) (R.complete.map x) C.direct| := by
    exact (congrArg (c * ·) (R.width x hx)).trans_le lower
  have error := (C.compensation form hx regular).trans (variation.trans (mul_le_mul_of_nonneg_left
    (pow_le_of_le_one width.le unit (by omega : accuracy ≠ 0)) hl))
  have schur : c * ρ / 4 ≤ |C.lastRow x v| := (last (C.includeInputs v) C.direct dir error).2.2
  exact ⟨variation, schur, scheduled_compensated_power (C.lowerBlock x) (C.lastRow x)
    width unit pos nonneg N regular cost column row schur⟩

#print axioms invert

end Coordinates

end Hilbert16.CleanRoom.Route.ScheduledComparedLift
