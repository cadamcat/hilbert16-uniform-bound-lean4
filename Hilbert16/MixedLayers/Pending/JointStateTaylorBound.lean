import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastHomologicalDefs
import Hilbert16.MixedLayers.GeometricGevreyDefs
import Hilbert16.MixedLayers.Pending.GevreyCauchyCoefficient
noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- Source: `08-mixed.tex:836–850,1084–1092,1130–1135`.

Fix y=(h,eta) in the parameter box. The slice v -> F(h,v,eta) is analytic on closedBall0(B), since B<R, by composition with its affine inclusion into the original room. Its norm is bounded by M there. Apply the already proved gevrey_cauchy_coefficient with radius B and constant M. Its normalized Taylor coefficient is definitionally stateJointTaylorCoefficient. The same M works for every y; do not use a function-dependent analytic approximation constant.
Constants: exact uniform M/B^m, with ONLY a state-radius margin B<R; no h/eta loss. -/
theorem stateJointTaylorCoefficient_bound (S : MixedSpec)
    (rho R B M : ℝ) (U : Set (ComplexSpace S.ordinaryDimension))
    (hB : 0 < B) (hBR : B < R) (hM : 0 ≤ M)
    (F : StateHomologicalPoint S → ℂ) (hF : AnalyticOnNhd ℂ F (stateHomologicalRoom S rho R U))
    (hbound : ∀ x ∈ stateHomologicalRoom S rho R U, ‖F x‖ ≤ M) :
    ∀ m y, y ∈ Metric.ball (0 : ℂ) rho ×ˢ U →
      ‖stateJointTaylorCoefficient S F m y‖ ≤ M / B ^ m := by
  intro m y hy
  rcases y with ⟨h, η⟩
  have hy' : h ∈ Metric.ball (0 : ℂ) rho ∧ η ∈ U := by
    simpa using hy
  let slice : ℂ → ℂ := fun v => F (h, v, η)
  have hline : AnalyticOnNhd ℂ (fun v : ℂ => (h, v, η)) Set.univ := by
    have hfst : AnalyticOnNhd ℂ (fun _ : ℂ => h) Set.univ := analyticOnNhd_const
    have hstate : AnalyticOnNhd ℂ (fun v : ℂ => v) Set.univ := analyticOnNhd_id
    have heta : AnalyticOnNhd ℂ (fun _ : ℂ => η) Set.univ := analyticOnNhd_const
    exact hfst.prod (hstate.prod heta)
  have hslice_pre : AnalyticOnNhd ℂ slice
      ((fun v : ℂ => (h, v, η)) ⁻¹' stateHomologicalRoom S rho R U) := by
    change AnalyticOnNhd ℂ (F ∘ fun v : ℂ => (h, v, η)) _
    exact hF.comp (hline.mono (Set.subset_univ _)) (fun _ hv => hv)
  have hslice : AnalyticOnNhd ℂ slice (Metric.closedBall (0 : ℂ) B) := by
    apply hslice_pre.mono
    intro v hv
    have hvB : dist v (0 : ℂ) ≤ B := Metric.mem_closedBall.mp hv
    have hvNorm : ‖v‖ ≤ B := by simpa using hvB
    have hvlt : ‖v‖ < R := lt_of_le_of_lt hvNorm hBR
    have hvR : v ∈ Metric.ball (0 : ℂ) R := by simpa using hvlt
    simp [stateHomologicalRoom, hy'.1, hvR, hy'.2]
  have hcoeff := gevrey_cauchy_coefficient slice B M hB hM hslice (by
    intro v hv
    have hvlt : ‖v‖ < R := lt_of_le_of_lt hv hBR
    have hvR : v ∈ Metric.ball (0 : ℂ) R := by simpa using hvlt
    exact hbound (h, v, η) (by simp [stateHomologicalRoom, hy'.1, hvR, hy'.2])) m
  simpa [stateJointTaylorCoefficient, slice, gevreyTaylorCoefficient] using hcoeff

end Hilbert16.MixedLayers
