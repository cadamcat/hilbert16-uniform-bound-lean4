import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBackgroundBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledProductInverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayInvert
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySlice
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySquareMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySquareRoom
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayTangent
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixJetBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # Image neighborhoods with preassigned inverse powers -/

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
  {u : ℕ → ℕ} {z : ℕ → Space (R.result.n+R.result.k)} {ρ : ℕ → ℝ}

/-- The product square near a selected input inherits the full
forward estimates of the complete replay. Every point tested here
has its original free coordinates fixed.
Source: `05-elimination.tex:403–426,486–506,566–590`. -/
theorem square_at (fixed : C.Frozen) (hu : StrictMono u) (near : R.result.NearSamples u z)
    (small : Tendsto ρ atTop (𝓝 0)) (k : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ a in atTop,
      ContDiffOn ℝ k (C.physicalSquare (z a)) (ball 0 (ρ a)) ∧
      ∀ j, 1 ≤ j → j ≤ k → ∀ v ∈ ball 0 (ρ a), ‖iteratedFDeriv ℝ j (C.physicalSquare (z a)) v‖ ≤ B := by
  obtain ⟨L, _, on⟩ := R.forward k
  refine ⟨max 1 L, le_max_left _ _, ?_⟩
  have smooth : ContDiffOn ℝ k R.complete.map R.result.field.core.realDomain :=
    fun x hx => (R.complete.analytic x hx).contDiffAt.contDiffWithinAt
  filter_upwards [near.on_balls hu small (R.pair.uncut.source_inside.and on)] with a room
  have holds (v : Space q × ℝ) (hv : v ∈ ball 0 (ρ a)) :=
    room (C.inputAt (z a) v) ⟨mem_ball.mpr ((C.jump _ _).trans_lt (mem_ball_zero_iff.mp hv)),
      fun i => add_eq_left.mpr (fixed v i)⟩
  have facts (v : Space q × ℝ) (hv : v ∈ ball 0 (ρ a)) :=
    scheduled_product_slice_jets R.complete.map _ R.result.field.core.realDomain_open k smooth
      C.includeInputs C.projection (z a) C.unit C.projection_bound v (holds v hv).1
  exact ⟨fun v hv => (facts v hv).1.contDiffWithinAt,
    fun j hj le v hv => ((facts v hv).2 j le).trans (((holds v hv).2 j hj le).trans (le_max_right _ _))⟩

/-- After correcting the samples, retain the inverse on a
physical image ball with every exponent fixed before the
accuracy-dependent constants.
Source: `05-elimination.tex:383–426,566–590,649–673`. -/
theorem image (fixed : C.Frozen) (hu : StrictMono u) (near : R.result.NearSamples u z)
    {N : ℕ} {L : ℝ} (pos : ∀ᶠ a in atTop, 0 < ρ a) (small : Tendsto ρ atTop (𝓝 0))
    (inverse : ∀ᶠ a in atTop, (C.jacobian (z a)).IsInvertible ∧
      ‖(C.jacobian (z a)).inverse‖ ≤ L * (ρ a ^ N)⁻¹)
    (k margin : ℕ) (request : 2 ≤ k) :
    ∃ B : ℕ → ℝ, (∀ j, 0 < B j) ∧ ∀ᶠ a in atTop,
      Nonempty (ScheduledLocalInverse (C.physicalSquare (z a)) (ρ a) N k margin (max 1 L) B) := by
  have δ := small.pow (N+1+margin)
  rw [zero_pow (show N+1+margin ≠ 0 by omega)] at δ
  obtain ⟨K, hK, room⟩ := C.square_at fixed hu near δ k
  refine scheduled_product_inverse request pos small _ (le_max_left _ _) hK room ?_
  filter_upwards [inverse, pos, (near.tendsto_source hu).eventually R.pair.uncut.source_inside]
    with a inv hp on
  rw [(C.at_center on).1]
  exact ⟨inv.1, inv.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

end Coordinates

#print axioms Coordinates.square_at
#print axioms Coordinates.image

end Hilbert16.CleanRoom.Route.ScheduledComparedLift
