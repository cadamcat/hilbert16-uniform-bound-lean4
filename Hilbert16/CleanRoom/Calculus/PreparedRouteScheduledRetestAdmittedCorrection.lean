import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestSelection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestCorrectionLift
/-! # Moving retained free inputs on a common real product -/

noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedRetention

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {B : PacketRegimeWitness P.core} {source : RootCertificate P B}
  {E D : ScheduledPreparedEndpoint source} (p : ScheduledPreparedRetention E D)
  {sub : ℕ → ℕ}

/-- Only the displacement of the retained free inputs counts towards
the width of the free part of the common product.
Source: `04-calculus.tex:1121–1133`; `05-elimination.tex:254–269,439–477`. -/
theorem free_displacement_le (x : Space (D.n + D.k)) (u : Space (E.n + E.k)) :
    dist (packetFreeInput (x + p.liftCorrection u)) (packetFreeInput x) ≤ ‖packetFreeInput u‖ := by
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro i
  change ‖x (Fin.natAdd D.n i) + p.liftCorrection u (Fin.natAdd D.n i) - x (Fin.natAdd D.n i)‖ ≤ _
  rw [add_sub_cancel_left]
  by_cases kept : i ∈ range p.free
  · obtain ⟨j, rfl⟩ := kept
    have read := congrFun (p.project_liftCorrection u) (Fin.natAdd E.n j)
    simp only [project, Fin.append_right] at read
    rw [read]
    exact norm_le_pi_norm (packetFreeInput u) j
  · rw [p.liftCorrection_addedFree u kept, norm_zero]
    exact norm_nonneg _

/-- Choose the widths on the actual clock before specifying a
correction. The ordinary radius is common to the whole tail. The
positive free widths may shrink along this clock.
Source: `04-calculus.tex:1121–1135`; `05-elimination.tex:254–269,387–400`. -/
theorem correction_width {compare : Fin (E.d + 1) → Prop} (same : p.SameStage sub compare) :
    ∃ width : ℕ → ℝ, (∀ a, 0 < width a) ∧ ∀ offset : ℕ → Space (E.n + E.k),
      (∀ᶠ a in atTop, ‖packetFreeInput (offset (sub a))‖ < width a) →
      p.CorrectionRoom (fun a => D.anchors.point a + p.liftCorrection (offset (sub a))) := by
  obtain ⟨r, hr, common⟩ := same.common
  obtain ⟨N, late⟩ := eventually_atTop.mp common
  let width (a : ℕ) := if h : N ≤ a then (late a h).choose else 1
  have positive (a : ℕ) : 0 < width a := by
    unfold width
    split
    · exact (late a ‹N ≤ a›).choose_spec.1
    · exact one_pos
  refine ⟨width, positive, fun offset small => ⟨r, hr, ?_⟩⟩
  filter_upwards [eventually_ge_atTop N, small] with a ha bound
  refine ⟨ball (D.field.freeInput (D.anchors.point a)) (width a), isOpen_ball,
    (convex_ball _ _).isPreconnected, mem_ball_self (positive a),
    (p.free_displacement_le _ _).trans_lt bound, ?_⟩
  rw [show width a = (late a ha).choose from dite_eq_left ha]
  exact (late a ha).choose_spec.2

end Hilbert16.CleanRoom.ScheduledPreparedRetention
