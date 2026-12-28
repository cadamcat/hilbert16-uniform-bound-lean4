import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRecordColumn
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayComparisonInput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayCorrected
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayDiscrepancy
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayDisplacement
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFeedback
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayIdentify
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayInvert
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySquareHit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySquareRoom
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayTangent
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayTrialInverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayWidthAgreement
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledWidthRatio
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # Exact placement of the calibrated replay -/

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

private theorem combine_errors {ρ w A B M e x y : ℝ} (pos : 0 < ρ) (unit : ρ ≤ 1) (actual : 0 < w)
    (close : w ≤ 2*ρ) (ha : 0 ≤ A) (hb : 0 ≤ B) (hM : 0 ≤ M)
    {t N s : ℕ} (depth : t ≤ s)
    (corr : x ≤ A * (B * w ^ ((N+1)+(t+1))))
    (gap : y ≤ 3^s * ρ^s + e) (ref : e ≤ M * ρ^s) :
    x + y ≤ (A * B * 2^((N+1)+(t+1)) + (3^s + M)) * ρ^t := by
  have hm : 0 ≤ 3^s + M := by positivity
  rw [add_mul]
  refine add_le_add (corr.trans ?_) (gap.trans ?_)
  · rw [← mul_assoc, mul_assoc (A*B)]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ actual.le close _).trans (by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one pos.le unit (by omega)) (by positivity)))
      (mul_nonneg ha hb)
  · refine (add_le_add le_rfl ref).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one pos.le unit depth) hm

/-- The selected square is still invertible at the corrected
input. Both the independent displacement and the record error
are retained for subsequent changes of coordinates.
Source: `05-elimination.tex:383–400,788–816`. -/
structure Corrected (C : R.Coordinates q d) (N t : ℕ) (M : ℝ) (i : ℕ) (y : Space (R.result.n+R.result.k)) : Prop where
  hit : C.projection (R.complete.map y) = C.desired i
  records : dist (R.complete.map y) (R.reference i) ≤ M * R.referenceWidth i ^ t
  displacement : dist y (R.pair.comparisonPoint i) ≤ M * R.trialWidth i ^ ((N+1)+(t+1))
  regular : (C.jacobian y).IsInvertible
  inverse : ‖(C.jacobian y).inverse‖ ≤ M * (R.trialWidth i ^ N)⁻¹

/-- At the same sample indices the complete forward map has the
desired physical output, and its record displacement has the requested
power. The inverse of the lower block is used before the physical
inverse. Both losses precede the choice of the replay accuracy.
Source: `05-elimination.tex:319–400,847–861`. -/
theorem placement (member : p ∈ E.path) (orderPos : 1 ≤ order) (fixed : C.Frozen)
    (form : ScheduledRatio r) (formation : ScheduledPreparedFormationOn source) (positive : 0 < ν)
    (calibrated : ∀ a, scheduledSamples D (X.slot w) a =
      r (packetOrdinaryInput (D.anchors.point a)) * D.field.monomial ν (D.anchors.point a))
    {c K M : ℝ} (pos : 0 < c) (nonneg : 0 ≤ M) {N t : ℕ}
    (depth : target = (4*N+4+t) + 4*N)
    (direct : ∀ᶠ y in D.sourceFilter,
      c * D.field.monomial ν y ≤ |fderiv ℝ (ScheduledRatio.amplitude D ν r) y C.direct|)
    (lower : ∀ᶠ a in atTop,
      let x := R.pair.comparisonPoint a
      (C.lowerCenter x ∘L inl ℝ (Space q) ℝ).IsInvertible ∧
      ‖(C.lowerCenter x ∘L inl ℝ (Space q) ℝ).inverse‖ ≤ K * (R.trialWidth a ^ N)⁻¹ ∧
      ‖C.recordCenter x (scheduledCompensation (C.lowerCenter x)) - C.reference‖ ≤
        K * R.trialWidth a ^ (4*N+4+t))
    {ε : ℕ → ℝ}
    (error : ∀ᶠ a in atTop, 0 ≤ ε a ∧ ε a ≤ R.referenceWidth a ∧ R.ReferenceError a (ε a))
    (bound : ∀ᶠ a in atTop, ε a ≤ M * R.referenceWidth a ^ target) :
    ∃ (L : ℝ) (y : ℕ → Space (R.result.n+R.result.k)), 0 < L ∧ R.result.NearSamples id y ∧
      ∀ᶠ a in atTop, C.Corrected (4*N+1) t L a (y a) := by
  obtain ⟨B, large, inverse⟩ :=
    C.trial_inverse member orderPos form formation positive pos depth (by omega) direct lower
  have enough : 1 ≤ target := by omega
  have residual := C.residual member form formation positive calibrated le_rfl enough nonneg error bound
  let L := 1 + M * 2^target
  have hl : 0 < L := by unfold L; positivity
  have pay : ∀ᶠ a in atTop,
      ‖C.desired a - C.trialSquare a 0‖ ≤ L * R.trialWidth a ^
        ((4*N+1) + ((4*N+1)+1) + (t+1)) := by
    rw [show (4*N+1) + ((4*N+1)+1) + (t+1) = target by omega]
    exact residual
  obtain ⟨A, y, ha, near, hits⟩ := C.select_hits fixed large hl.le inverse pay
  obtain ⟨ratio, gap⟩ := R.calibrated_gap member form formation positive calibrated enough error
  have small : Tendsto R.referenceWidth atTop (𝓝 0) :=
    (X.uncut.monomial_decay formation positive).1.comp (R.reference_near.tendsto_source R.strict)
  have hb : 0 < B := zero_lt_one.trans_le large
  let cost := A * (2*B*L) * 2^(((4*N+1)+1)+(t+1)) + (3^target + M)
  let K' := max cost (max (2*B*L) (2*B))
  have hk : cost ≤ K' := le_max_left _ _
  have hb' : max (2*B*L) (2*B) ≤ K' := le_max_right _ _
  refine ⟨K', y, lt_of_lt_of_le (by unfold cost; positivity) hk, near, ?_⟩
  filter_upwards [hits, gap, bound, small.eventually (ge_mem_nhds one_pos),
    ratio.eventually (ge_mem_nhds (by norm_num : (1:ℝ) < 2))] with a h mismatch ref unit compare
  have hp : 0 < R.referenceWidth a := Real.exp_pos _
  have actual : 0 < R.trialWidth a := Real.exp_pos _
  refine ⟨h.1, ?_, h.2.1.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hb') (by positivity)),
    h.2.2.2.1, h.2.2.2.2.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hb') (by positivity))⟩
  refine le_trans ((dist_triangle _ (R.trial a) _).trans ?_) (mul_le_mul_of_nonneg_right hk (by positivity))
  exact combine_errors hp unit actual ((div_le_iff₀ hp).mp compare) ha.le
    (by positivity : 0 ≤ 2*B*L) nonneg (by omega : t ≤ target) h.2.2.1 mismatch ref

#print axioms placement

end Coordinates

end Hilbert16.CleanRoom.Route.ScheduledComparedLift
