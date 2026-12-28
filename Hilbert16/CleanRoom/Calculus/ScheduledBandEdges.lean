import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.ScheduledBandGeometry
import Hilbert16.CleanRoom.Calculus.ScheduledBandRegion
import Hilbert16.CleanRoom.Calculus.ScheduledFringeEdge
import Hilbert16.Separation.RateDefects
/-! # Edge estimates from the preceding gap and the final transition

At the bottom edge the jet in the preceding band is continuous.
Just above this edge the gap transfers the estimate into the
current room. The upper edge uses its own closed fringe estimate,
or the ordinary terminal transition at the last band.
Source: `03-separation.tex:115–147,1199–1209`,
`04-calculus.tex:494–537,561–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  (G : AngularGeometry P) (s : Bool) {j : Fin m} {a b η : ℝ} {w : ℂ}

theorem bandEdgePoint (w : ℂ) (start : G.commonStart < w.re)
    (edge : signedHeight s w = (G.room s j).good w.re - (G.room s j).collarWidth w.re) :
    w ∈ (G.room s j).belowSide ∧ w ∉ (G.room s j).fringe ∧ 0 < signedHeight s w ∧
      AtFringeEdge (G.room s j) w ∧ signedHeight s w < (G.room s j).side w.re := by
  have begun : (G.room s j).start < w.re := by rwa [G.common_start]
  obtain ⟨low, mid, top⟩ := (G.room s j).ordered w.re begun
  have small := (G.room s j).collar_small w.re begun
  have width := (G.room s j).side_positive w.re begun
  have collar := (G.room s j).collar_positive w.re begun
  exact ⟨⟨⟨begun, edge.symm ▸ low, by linarith⟩, by linarith⟩,
    fun h => edge.le.not_gt h.2.1, by linarith [small.1, small.2], edge.ge, by linarith⟩

theorem bandSlab_bottom (start : G.commonStart < a) {p : Fin m} (next : p.val + 1 = j.val)
    {f g : ℂ → ℂ} (tol : 0 < η)
    (edge : ∀ w : ℂ, w.re ∈ Icc a b → w ∈ (G.room s p).belowSide →
      w ∉ (G.room s p).fringe → 0 < signedHeight s w → AtFringeEdge (G.room s p) w →
      ContinuousAt g w ∧ ‖g w‖ ≤ η / 3)
    (gap : ∀ z ∈ (bandSlab G s j a b).points, z ∈ (G.room s p).fringe → ‖f z - g z‖ ≤ η / 3) :
    (bandSlab G s j a b).LowerEstimate f η := by
  have identify (u : ℝ) (past : G.commonStart < u) :
      (G.room s j).lower u = (G.room s p).good u - (G.room s p).collarWidth u := by
    have pos : 0 < j.val := by omega
    rw [G.entering_boundary s j pos u past]
    rw [show (⟨j.val - 1, by omega⟩ : Fin m) = p from Fin.ext (by simp; omega)]
  intro w re height
  have past := start.trans_le re.1
  have same := (show signedHeight s w = (G.room s j).lower w.re from height).trans (identify w.re past)
  obtain ⟨below, inside, positive, atEdge, side⟩ := bandEdgePoint G s w past same
  obtain ⟨cont, small⟩ := edge w re below inside positive atEdge
  have rise : Continuous (signedHeight s) := continuous_const.mul Complex.continuous_im
  have close := rise.continuousAt.eventually_lt
    ((G.room s p).continuous_side.comp Complex.continuous_re).continuousAt side
  have smallNear := cont.norm.eventually (gt_mem_nhds (show ‖g w‖ < 2 * η / 3 by linarith))
  filter_upwards [smallNear, close, (bandRoom_domain_isOpen _).mem_nhds below.1] with z h smallSide room
  intro pt
  have top : (G.room s p).good z.re - (G.room s p).collarWidth z.re < signedHeight s z :=
    (identify z.re (start.trans_le pt.1.1)).symm.trans_lt pt.2.1
  have diff := gap z pt ⟨room, top, smallSide.le⟩
  change ‖g z‖ < 2 * η / 3 at h
  linarith [norm_le_norm_sub_add (f z) (g z)]

theorem bandSlab_top (start : G.commonStart < a) {f : ℂ → ℂ}
    (edge : ∀ w : ℂ, w.re ∈ Icc a b → w ∈ (G.room s j).belowSide →
      w ∉ (G.room s j).fringe → 0 < signedHeight s w → AtFringeEdge (G.room s j) w → ‖f w‖ ≤ η)
    (last : j.val + 1 = m → ∀ w : ℂ, w.re ∈ Icc a b → w ∈ (G.room s j).fringe → ‖f w‖ ≤ η) :
    ∀ w ∈ (bandSlab G s j a b).points, signedHeight s w = (bandSlab G s j a b).upper w.re → ‖f w‖ ≤ η := by
  intro w pt eq
  have past := start.trans_le pt.1.1
  by_cases next : j.val + 1 < m
  · rw [bandSlab_upper G s j a b w.re past next] at eq
    obtain ⟨below, inside, positive, atEdge, _⟩ := bandEdgePoint G s w past eq
    exact edge w pt.1 below inside positive atEdge
  · simp only [bandSlab, dite_eq_right next] at eq
    have hz := bandSlab_points G s j start pt
    have collar := (G.room s j).collar_positive w.re hz.1.1
    exact last (by omega) w pt.1 ⟨hz.1, by linarith, hz.2⟩

#print axioms bandSlab_bottom
#print axioms bandSlab_top

end Hilbert16.CleanRoom.Route
