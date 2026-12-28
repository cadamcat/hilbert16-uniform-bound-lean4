import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # An ordinary room around a compact convex set

The thickenings of a compact convex set holding the ordinary point form an ordinary room whose smaller part contains the
set, and whose larger part lies in any open set containing the set, for small thickenings.
Source: `04-calculus.tex:46–50`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Metric Hilbert16.Blueprint

variable {n : ℕ} {b : Space n}

/-- The room of the thickenings of a compact convex set holding the ordinary point, by one and three times a step. -/
def outerRoom (K : Set (ComplexSpace n)) (compact : IsCompact K) (convex : Convex ℝ K)
    (germ : (fun j => (b j : ℂ)) ∈ K) {δ : ℝ} (positive : 0 < δ) : OrdinaryRoom n b where
  smaller := thickening δ K
  larger := thickening (3 * δ) K
  smaller_open := isOpen_thickening
  larger_open := isOpen_thickening
  smaller_convex := convex.thickening _
  larger_convex := convex.thickening _
  contains_germ := self_subset_thickening positive K germ
  compact_closure := (compact.cthickening (r := δ)).of_isClosed_subset isClosed_closure
    (closure_thickening_subset_cthickening _ _)
  larger_compact_closure := (compact.cthickening (r := 3 * δ)).of_isClosed_subset isClosed_closure
    (closure_thickening_subset_cthickening _ _)
  closure_inside := (closure_thickening_subset_cthickening δ K).trans
    (cthickening_subset_thickening' (by positivity) (by linarith) K)
  slack := δ
  slack_positive := positive
  slack_ball := fun x held y near => by
    have wide := ((closure_thickening_subset_cthickening δ K).trans
      (cthickening_subset_thickening' (by positivity : (0 : ℝ) < 2 * δ) (by linarith) K)) held
    obtain ⟨z, hz, close⟩ := mem_thickening_iff.mp wide
    refine mem_thickening_iff.mpr ⟨z, hz, ?_⟩
    have step := dist_triangle y x z
    rw [mem_ball] at near
    linarith

theorem outerRoom_smaller (K : Set (ComplexSpace n)) (compact : IsCompact K) (convex : Convex ℝ K)
    (germ : (fun j => (b j : ℂ)) ∈ K) {δ : ℝ} (positive : 0 < δ) :
    K ⊆ (outerRoom K compact convex germ positive).smaller :=
  self_subset_thickening positive K

/-- Around a compact convex set holding the ordinary point inside an open set, a room has the set in its smaller part
and its larger part in the open set. -/
theorem exists_outerRoom {K U : Set (ComplexSpace n)} (compact : IsCompact K) (convex : Convex ℝ K)
    (germ : (fun j => (b j : ℂ)) ∈ K) (opened : IsOpen U) (inside : K ⊆ U) :
    ∃ room : OrdinaryRoom n b, K ⊆ room.smaller ∧ room.larger ⊆ U := by
  obtain ⟨ε, εPos, thick⟩ := compact.exists_thickening_subset_open opened inside
  have δPos : 0 < ε / 3 := by positivity
  refine ⟨outerRoom K compact convex germ δPos, outerRoom_smaller K compact convex germ δPos, ?_⟩
  change thickening (3 * (ε / 3)) K ⊆ U
  rw [show 3 * (ε / 3) = ε by ring]
  exact thick

#print axioms outerRoom
#print axioms exists_outerRoom

end Hilbert16.CleanRoom.JointGrowth
