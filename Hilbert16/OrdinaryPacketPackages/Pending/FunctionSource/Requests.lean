import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Coordinate.Evaluate
import Hilbert16.OrdinaryPacketPackages.Coordinate.Requests
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinatePrepareShape
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateRequestFacts
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Input
import Hilbert16.OrdinaryPacketPackages.RequestRooms
/-! # Preparing finite ordinary function requests inside a fixed compact room -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages.FunctionSource

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m n k : ℕ} {b : Space n} {F : FlagSignature m k}

theorem Input.exists_radius (A : Input n b) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall (fun j => (b j : ℂ)) (2 * r) ⊆ A.domain := by
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp (A.isOpen.mem_nhds A.contains)
  refine ⟨δ / 4, by positivity, ?_⟩
  intro x hx
  apply hδU
  rw [Metric.mem_ball]
  have hx' := Metric.mem_closedBall.mp hx
  linarith

/-- The fixed argument radius precedes all finite requests and all tests. -/
def Input.radius (A : Input n b) : ℝ := min A.exists_radius.choose 1

theorem Input.radius_pos (A : Input n b) : 0 < A.radius :=
  lt_min A.exists_radius.choose_spec.1 one_pos

theorem Input.radius_le_one (A : Input n b) : A.radius ≤ 1 := min_le_right _ _

theorem Input.closedBall_subset (A : Input n b) :
    Metric.closedBall (fun j => (b j : ℂ)) (2 * A.radius) ⊆ A.domain :=
  (Metric.closedBall_subset_closedBall
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))).trans
    A.exists_radius.choose_spec.2

/-- List the parent label and add the zero-child fringe use, then cut the ordinary room
by the fixed argument ball. -/
def Input.prepare (A : Input n b) (R : PacketRequest m n k b) : PacketRequest m n k b :=
  requestWithRoom (coordinateSource R) (ballRoom R.ordinary A.radius A.radius_pos)

/-- Cutting the ordinary room into the argument ball keeps the paid coordinate items. -/
theorem Input.prepare_heldItemsCovered (A : Input n b) {R Q : PacketRequest m n k b}
    (kept : HeldItemsCovered R Q) : HeldItemsCovered (A.prepare R) (A.prepare Q) := by
  obtain ⟨labels, uses, normalizations, transitions, earlierTransitions⟩ :=
    coordinateSource_heldItemsCovered kept
  exact ⟨labels, uses, normalizations, transitions, earlierTransitions⟩

#print axioms Input.prepare_heldItemsCovered

theorem Input.refines (A : Input n b) (R : PacketRequest m n k b) :
    R.Refines (A.prepare R) := by
  have h := (coordinateRequestFacts m n k b).refines R
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, _, _, h14⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    inter_subset_left, inter_subset_left, h14⟩

theorem Input.controlsSame (A : Input n b) (R : PacketRequest m n k b) :
    (A.prepare R).ControlsSame R :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Input.prepare_mono (A : Input n b) {R R' : PacketRequest m n k b}
    (h : R.Refines R') : (A.prepare R).Refines (A.prepare R') := by
  obtain ⟨labels, joins, words, uses, side, eps, tr, norm, jet, tay, back, hs, hl, req⟩ :=
    coordinateSource_mono h
  exact ⟨labels, joins, words, uses, side, eps, tr, norm, jet, tay, back,
    fun _ hx => ⟨hs hx.1, hx.2⟩, fun _ hx => ⟨hl hx.1, hx.2⟩, req⟩

theorem Input.prepare_growthExtension (A : Input n b) {R R' : PacketRequest m n k b}
    (h : R.GrowthExtension R') : (A.prepare R).GrowthExtension (A.prepare R') :=
  ⟨A.prepare_mono h.refines, h.retainedJoins, h.derivatives, h.maximumJoinEpsilon,
    h.normalizations, h.jetOrder, h.taylorOrder, h.backstep, h.angularBufferPowers,
    h.safeIntervalLength, h.collarWindowConstant⟩

theorem Input.prepare_raiseSideWeight (A : Input n b) (R : PacketRequest m n k b) (W : ℝ) :
    A.prepare (R.raiseSideWeight W) = (A.prepare R).raiseSideWeight W := rfl

theorem Input.prepare_sameShape (A : Input n b) {R R' : PacketRequest m n k b}
    (h : R.SameGrowthShape R') : (A.prepare R).SameGrowthShape (A.prepare R') :=
  coordinatePrepare_sameShape h

/-- Every full band domain of a prepared test has its ordinary inputs in the
fixed compact argument ball. -/
theorem Input.input_mem_closedBall (A : Input n b) {R O : PacketRequest m n k b}
    (hPO : (A.prepare R).Refines O) (T : PacketTest F n b O)
    (sign : Bool) (j : Fin m) (z : ℂ) (hz : z ∈ (T.geometry.room sign j).domain) :
    T.ordinary.value z ∈ Metric.closedBall (fun j => (b j : ℂ)) (2 * A.radius) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hl, _⟩ := hPO
  exact Metric.ball_subset_closedBall (hl (T.room_ordinary_range hz).2).2

end Hilbert16.OrdinaryPacketPackages.FunctionSource
