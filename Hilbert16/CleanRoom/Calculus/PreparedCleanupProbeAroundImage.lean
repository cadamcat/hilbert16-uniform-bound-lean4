import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.JointLawOuterRoom
/-! # A probe room around the compact branch image -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Metric Hilbert16.Blueprint

variable {n : ℕ} {b : Space n}

/-- The closed convex hull of a compact branch image controls whether
one ordinary probe can fit around it in a specified open service domain.
Source: `03-separation.tex:91–112`; `04-calculus.tex:42–77,839–869`. -/
theorem cleanupProbeRoom_exists_iff_closedConvexHull_subset
    {K U : Set (ComplexSpace n)} (compact : IsCompact K)
    (base : (fun j => (b j : ℂ)) ∈ K) (opened : IsOpen U) :
    (∃ room : OrdinaryRoom n b, K ⊆ room.smaller ∧ closure room.larger ⊆ U) ↔
      closure (convexHull ℝ K) ⊆ U := by
  constructor
  · rintro ⟨room, keeps, fits⟩
    exact (closure_mono (convexHull_min keeps room.smaller_convex)).trans
      (room.closure_inside.trans (subset_closure.trans fits))
  · intro inside
    let box := closure (convexHull ℝ K)
    obtain ⟨r, bounded⟩ := compact.isBounded.subset_closedBall (0 : ComplexSpace n)
    have boxCompact : IsCompact box :=
      (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
        (closure_minimal (convexHull_min bounded (convex_closedBall _ _)) isClosed_closedBall)
    have boxConvex : Convex ℝ box := (convex_convexHull ℝ K).closure
    have boxBase : (fun j => (b j : ℂ)) ∈ box := subset_closure (subset_convexHull ℝ K base)
    obtain ⟨margin, margin0, thick⟩ := boxCompact.exists_cthickening_subset_open opened inside
    have width : 0 < margin / 3 := by positivity
    refine ⟨outerRoom box boxCompact boxConvex boxBase width,
      (subset_convexHull ℝ K).trans
        (subset_closure.trans (outerRoom_smaller box boxCompact boxConvex boxBase width)), ?_⟩
    change closure (thickening (3 * (margin / 3)) box) ⊆ U
    rw [show 3 * (margin / 3) = margin by ring]
    exact (closure_thickening_subset_cthickening _ _).trans thick

/-- A compact branch image inside an open convex ambient room fits in the
smaller part of one ordinary probe room whose larger closure stays inside
that ambient room. The compact image itself may be nonconvex.
Source: `03-separation.tex:91–112`; `04-calculus.tex:42–77,839–869`. -/
theorem exists_cleanupProbeRoom_aroundCompactImage
    {K U : Set (ComplexSpace n)} (compact : IsCompact K)
    (base : (fun j => (b j : ℂ)) ∈ K) (opened : IsOpen U) (convex : Convex ℝ U)
    (inside : K ⊆ U) :
    ∃ room : OrdinaryRoom n b, K ⊆ room.smaller ∧ closure room.larger ⊆ U := by
  apply (cleanupProbeRoom_exists_iff_closedConvexHull_subset compact base opened).mpr
  obtain ⟨ε, positive, fit⟩ := compact.exists_cthickening_subset_open opened inside
  let shifts : Set (ComplexSpace n) :=
    ⋂ v : ball (0 : ComplexSpace n) ε, (fun x => x + (v : ComplexSpace n)) ⁻¹' U
  have convexShifts : Convex ℝ shifts :=
    convex_iInter fun v => convex.translate_preimage_left v.1
  have inShifts : K ⊆ shifts := by
    intro x hx
    refine mem_iInter.mpr fun v => ?_
    change x + v.1 ∈ U
    apply fit
    refine mem_cthickening_of_dist_le (x + v.1) x ε K hx ?_
    have near : ‖v.1‖ < ε := by simpa only [mem_ball, dist_eq_norm, sub_zero] using v.2
    rw [dist_eq_norm, show x + v.1 - x = v.1 by abel]
    exact near.le
  let hull := convexHull ℝ K
  have hullIn : hull ⊆ shifts := convexHull_min inShifts convexShifts
  intro x hx
  obtain ⟨y, hy, near⟩ := Metric.mem_closure_iff.mp hx ε positive
  let v : ball (0 : ComplexSpace n) ε :=
    ⟨x - y, by simpa only [mem_ball, dist_eq_norm, sub_zero] using near⟩
  have read := mem_iInter.mp (hullIn hy) v
  change y + (x - y) ∈ U at read
  rwa [show y + (x - y) = x by abel] at read

#print axioms cleanupProbeRoom_exists_iff_closedConvexHull_subset
#print axioms exists_cleanupProbeRoom_aroundCompactImage

end Hilbert16.CleanRoom.JointGrowth
