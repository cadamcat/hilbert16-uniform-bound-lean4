import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBackgroundBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAllColumns
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayComparisonInput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayDiscrepancy
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySlice
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySquareMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayTangent
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayWidthAgreement
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixJetBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # Bounds on the physical square around the trial inputs -/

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

def projection : Space (D.n+D.k) →L[ℝ] Space q × ℝ :=
  (coordinateSelector (𝕜 := ℝ) (fun j => row X (C.lower j))).prod (.proj (Fin.castAdd D.k X.axis))

theorem projection_bound : ‖C.projection‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul, Prod.norm_def]
  exact max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun j =>
    norm_le_pi_norm v (row X (C.lower j))) (norm_le_pi_norm v _)

def Frozen : Prop :=
  ∀ v i, C.includeInputs v (Fin.natAdd R.result.n (R.result.oldFree i)) = 0

def trialSquare (a : ℕ) := C.physicalSquare (R.pair.comparisonPoint a)
def desired (a : ℕ) := C.projection (R.reference a)

theorem discrepancy (a : ℕ) :
    ‖C.desired a - C.trialSquare a 0‖ ≤ dist (R.trial a) (R.reference a) := by
  have eq : C.trialSquare a 0 = C.projection (R.trial a) := by
    change C.projection (R.complete.map (C.inputAt (R.pair.comparisonPoint a) 0)) = _
    rw [C.input_zero]
    rfl
  rw [eq, desired, ← map_sub, dist_comm, dist_eq_norm]
  exact (C.projection.le_of_opNorm_le C.projection_bound _).trans_eq (one_mul _)

theorem nearby (fixed : C.Frozen) {δ : ℕ → ℝ} (small : Tendsto δ atTop (𝓝 0))
    {test : Space (R.result.n+R.result.k) → Prop} (event : ∀ᶠ x in R.result.sourceFilter, test x) :
    ∀ᶠ a in atTop, ∀ z ∈ ball (0 : Space q × ℝ) (δ a),
      test (C.inputAt (R.pair.comparisonPoint a) z) := by
  filter_upwards [R.pair.comparison_near.on_balls strictMono_id small event] with a on z hz
  refine on _ ⟨mem_ball.mpr ((C.jump _ z).trans_lt (mem_ball_zero_iff.mp hz)), ?_⟩
  intro i
  exact add_eq_left.mpr (fixed z i)

/-- The affine restriction to physical inputs has uniform bounds
at every requested order on a shrinking ball around the actual
trial input. The radius can be fixed independently of the bounds.
Source: `05-elimination.tex:184–229,319–337,383–400`. -/
theorem square_room (fixed : C.Frozen) {δ : ℕ → ℝ} (small : Tendsto δ atTop (𝓝 0)) (k : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ a in atTop,
      ContDiffOn ℝ k (C.trialSquare a) (ball 0 (δ a)) ∧
      ∀ j, 1 ≤ j → j ≤ k → ∀ x ∈ ball 0 (δ a), ‖iteratedFDeriv ℝ j (C.trialSquare a) x‖ ≤ B := by
  obtain ⟨L, pos, jets⟩ := R.forward k
  have smooth : ContDiffOn ℝ k R.complete.map R.result.field.core.realDomain :=
    fun x hx => (R.complete.analytic x hx).contDiffAt.contDiffWithinAt
  refine ⟨L, pos, ?_⟩
  filter_upwards [C.nearby fixed small (R.pair.uncut.source_inside.and jets)] with a room
  have facts (z : Space q × ℝ) (hz : z ∈ ball 0 (δ a)) :=
    scheduled_product_slice_jets R.complete.map _ R.result.field.core.realDomain_open k smooth
      C.includeInputs C.projection (R.pair.comparisonPoint a) C.unit C.projection_bound z (room z hz).1
  exact ⟨fun z hz => (facts z hz).1.contDiffWithinAt,
    fun j hj le z hz => ((facts z hz).2 j le).trans ((room z hz).2 j hj le)⟩

#print axioms projection_bound
#print axioms discrepancy
#print axioms nearby
#print axioms square_room

end Coordinates

end Hilbert16.CleanRoom.Route.ScheduledComparedLift
