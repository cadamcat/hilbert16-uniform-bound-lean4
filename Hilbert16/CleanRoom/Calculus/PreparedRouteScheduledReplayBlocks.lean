import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentDivisor
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRecordColumn
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRecordPower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAllColumns
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # Retained derivative blocks before transverse inversion -/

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

def centerBlock (x : Space (R.result.n+R.result.k))
    (J : Space q × ℝ →L[ℝ] Space (R.result.n+R.result.k)) (i : Fin d → Fin (p.before.n+p.before.k)) :
    Space q × ℝ →L[ℝ] Space d :=
  coordinateSelector i ∘L
    (fderiv ℝ p.input (R.pair.input x) ∘L (R.pair.input ∘L J))

def replayBlock (x : Space (R.result.n+R.result.k))
    (J : Space q × ℝ →L[ℝ] Space (R.result.n+R.result.k)) (i : Fin d → Fin (p.before.n+p.before.k)) :
    Space q × ℝ →L[ℝ] Space d :=
  coordinateSelector (fun j => row X (i j)) ∘L
    (fderiv ℝ R.complete.map x ∘L J)

theorem block_difference (member : p ∈ E.path) (positive : 1 ≤ order)
    (J : Space q × ℝ →L[ℝ] Space (R.result.n+R.result.k)) (unit : ‖J‖ ≤ 1)
    (i : Fin d → Fin (p.before.n+p.before.k)) (earlier : ∀ j, retainedRow p (i j)) :
    ∀ᶠ x in R.result.sourceFilter, ∀ v, ‖R.replayBlock x J i v - R.centerBlock x J i v‖ ≤
      monomialValue R.result.field R.pair.width x ^ target * ‖v‖ := by
  have cmp := R.all_columns member positive i earlier
  filter_upwards [cmp] with x h v
  have small : ‖J v‖ ≤ ‖v‖ := (J.le_of_opNorm_le unit v).trans_eq (one_mul _)
  exact (h (J v)).trans (mul_le_mul_of_nonneg_left small (pow_nonneg (Real.exp_pos _).le _))

/-- The comparison is evaluated on the derivatives of the complete
maps at the same independent inputs, including the transverse
equation. Both the lower inverse estimate and the record difference
precede any use of a full physical inverse.
Source: `05-elimination.tex:333–347,367–381`. -/
theorem inverse_records (member : p ∈ E.path) (positive : 1 ≤ order)
    (J : Space q × ℝ →L[ℝ] Space (R.result.n+R.result.k)) (unit : ‖J‖ ≤ 1)
    (i : Fin q → Fin (p.before.n+p.before.k)) (earlier : ∀ j, retainedRow p (i j))
    (l : Fin d → Fin (p.before.n+p.before.k)) (records : ∀ j, retainedRow p (l j))
    {N accuracy : ℕ} (depth : target = accuracy + 4*N) :
    ∀ᶠ x in R.result.sourceFilter,
      let ρ := monomialValue R.result.field R.pair.width x
      let Y := R.centerBlock x J i
      let Z := R.replayBlock x J i
      let P := R.centerBlock x J l
      let Q := R.replayBlock x J l
      ∀ (A : Space q ≃L[ℝ] Space q) (K : ℝ),
      A.toContinuousLinearMap = Y ∘L inl ℝ (Space q) ℝ →
      ‖A.symm.toContinuousLinearMap‖ ≤ K * (ρ^N)⁻¹ →
      ‖P‖ ≤ K * (ρ^N)⁻¹ → ‖Z (0, 1)‖ ≤ K * (ρ^N)⁻¹ →
      K * (ρ^N)⁻¹ * ρ^target ≤ 1/2 →
      (∃ B : Space q ≃L[ℝ] Space q, B.toContinuousLinearMap = Z ∘L inl ℝ (Space q) ℝ ∧
        ‖B.symm.toContinuousLinearMap‖ ≤ 2 * (K * (ρ^N)⁻¹)) ∧
      ‖Q (scheduledCompensation Z) - P (scheduledCompensation Y)‖ ≤
        (1+K^2) * (2*(1+K^2)) * ρ^accuracy := by
  subst target
  have small := (R.pair.uncut.monomial_zero R.pair.positive).eventually (ge_mem_nhds one_pos)
  filter_upwards [R.block_difference member positive J unit i earlier,
    R.block_difference member positive J unit l records, small] with x h g hx
  intro ρ Y Z P Q A K eq inv bound direct gap
  exact scheduled_record_column_power Y Z P Q A eq (Real.exp_pos _) hx N accuracy inv bound direct h g gap

#print axioms block_difference
#print axioms inverse_records

end Hilbert16.CleanRoom.Route.ScheduledComparedLift
