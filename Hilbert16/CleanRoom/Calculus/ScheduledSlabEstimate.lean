import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.ScheduledBandMaximum
import Hilbert16.CleanRoom.Calculus.ScheduledBandRegion
import Hilbert16.Separation.RateDefects
/-! # The single-band comparison between two vertical cuts

The error and the centered logarithm only need regularity in the
current room. The preceding edge is handled by its local estimate.
Source: `03-separation.tex:337–377,435–499,1199–1209`,
`04-calculus.tex:540–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Separation Hilbert16.Blueprint

namespace BandSlab

structure Controls (B : BandSlab) (f L : ℂ → ℂ) (p : ℝ → ℝ) (K start : ℝ) : Prop where
  strip : ∀ w ∈ B.points, start < w.re ∧ |w.im| ≤ 1
  smooth : ∀ w ∈ B.points, ContDiffAt ℝ 1 f w
  coordinate : ∀ w ∈ B.points, ContDiffAt ℝ 1 L w
  defect : ∀ w ∈ B.points, ‖pathDefect f w‖ ≤ K * Real.exp (-w.re)
  logDefect : ∀ w ∈ B.points, ‖pathDefect L w‖ ≤ K * Real.exp (-w.re)
  angle : ∀ w ∈ B.points, |(L w).im| ≤ Real.pi / 4
  re : ∀ w ∈ B.points, |(L w).re - p w.re| ≤ 1

set_option maxHeartbeats 1500000 in
theorem estimate {K η : ℝ} (nonneg : 0 ≤ K) (tol : 0 < η) :
    ∃ start : ℝ, ∀ {B : BandSlab} {f L : ℂ → ℂ} {p : ℝ → ℝ} {A : ℝ},
      B.Controls f L p K start → 0 < A → 0 ≤ p B.left → 0 ≤ p B.right →
      B.LowerEstimate f η →
      (∀ w ∈ B.points, signedHeight B.sign w = B.upper w.re → ‖f w‖ ≤ η) →
      (∀ w ∈ B.points, w.re = B.left ∨ w.re = B.right → ‖f w‖ ≤ Real.exp (A * Real.exp (p w.re))) →
      ∀ z ∈ B.points, z.re ∈ Ioo B.left B.right →
        3 * p B.left ≤ p z.re → 3 * (Real.log (2 * (A + η⁻¹)) + 4) ≤ p z.re →
        6 * p z.re + 5 * Real.log (2 * (A + η⁻¹)) + 30 ≤ p B.right →
        ‖f z‖ ≤ (2 * Real.exp 2 + 1) * η := by
  obtain ⟨start, maximum⟩ := bandMaximum nonneg tol
  refine ⟨start, ?_⟩
  intro B f L p A controls pos left0 right0 bottom top ends z hz inside early large later
  have enough (small : ‖f z‖ ≤ η) : ‖f z‖ ≤ (2 * Real.exp 2 + 1) * η := by
    linarith [mul_pos (Real.exp_pos 2) tol]
  rcases hz.2.2.eq_or_lt with edge | below
  · exact enough (top z hz edge)
  rcases le_or_gt ‖f z‖ η with small | big
  · exact enough small
  have bad : z ∈ B.large f η := ⟨inside, hz.2.1, below, big⟩
  have cont (w) (h : w ∈ B.points) := (controls.smooth w h).continuousAt
  have cl := B.closure_large bottom
  refine maximum (B.open_large cont) (B.bounded fun w hw => (controls.strip w hw).2)
    (fun w hw => controls.strip w (B.large_subset hw))
    (fun w hw => (controls.smooth w (B.large_subset hw)).contDiffWithinAt)
    (fun w hw => (cont w (cl hw)).continuousWithinAt)
    (fun w hw => (controls.coordinate w (B.large_subset hw)).contDiffWithinAt)
    (fun w hw => (controls.coordinate w (cl hw)).continuousAt.continuousWithinAt)
    (fun w hw => controls.defect w (B.large_subset hw)) (fun w hw => controls.logDefect w (B.large_subset hw))
    (fun w hw => controls.angle w (cl hw)) pos left0 right0 ?_ z bad (controls.re z hz) early large later
  intro w hw
  have point := cl (frontier_subset_closure hw)
  have re := abs_le.mp (controls.re w point)
  rcases B.boundary cont bottom top w hw with small | first | last
  · exact Or.inl small
  · rw [← first]
    exact Or.inr (Or.inl ⟨by linarith, ends w point (Or.inl first)⟩)
  · rw [← last]
    exact Or.inr (Or.inr ⟨by linarith, ends w point (Or.inr last)⟩)

#print axioms estimate

end BandSlab
end Hilbert16.CleanRoom.Route
