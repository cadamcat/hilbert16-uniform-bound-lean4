import Mathlib.Analysis.Complex.CauchyIntegral
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.JetCoefficientAnalytic
/-! # Directional Cauchy estimates on ordinary balls -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedChargeExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem norm_fderiv_le_of_sphere_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : E → ℂ} {z v : E} {R M : ℝ} (hR : 0 < R) (hv : v ≠ 0)
    (hf : DifferentiableOn ℂ f (Metric.closedBall z R))
    (hM : ∀ w ∈ Metric.sphere z R, ‖f w‖ ≤ M) :
    ‖fderiv ℂ f z v‖ ≤ M * ‖v‖ / R := by
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set r : ℝ := R / ‖v‖ with hr
  have hrpos : 0 < r := div_pos hR hvpos
  let l : ℂ → E := fun t => z + t • v
  have hl : ∀ t : ℂ, ‖t‖ ≤ r → l t ∈ Metric.closedBall z R := by
    intro t ht
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
    calc ‖t‖ * ‖v‖ ≤ r * ‖v‖ := mul_le_mul_of_nonneg_right ht hvpos.le
      _ = R := by rw [hr]; field_simp
  have hlin : HasDerivAt l v 0 := by
    have h1 : HasDerivAt (fun t : ℂ => t • v) ((1 : ℂ) • v) 0 :=
      (hasDerivAt_id (0 : ℂ)).smul_const v
    simpa [l] using h1.const_add z
  have hfz : DifferentiableAt ℂ f z :=
    hf.differentiableAt (Metric.closedBall_mem_nhds z hR)
  have hfz' : HasFDerivAt f (fderiv ℂ f z) (l 0) := by
    simpa [l] using hfz.hasFDerivAt
  have hcomp : HasDerivAt (f ∘ l) (fderiv ℂ f z v) 0 := hfz'.comp_hasDerivAt (0 : ℂ) hlin
  have hgdiff : DifferentiableOn ℂ (f ∘ l) (Metric.ball (0 : ℂ) r) := by
    intro t ht
    have ht' : ‖t‖ ≤ r := by
      rw [Metric.mem_ball, dist_zero_right] at ht
      exact ht.le
    have hmem : l t ∈ Metric.closedBall z R := hl t ht'
    have hlt : DifferentiableAt ℂ l t := by
      simp only [l]
      fun_prop
    exact (hf (l t) hmem).comp t hlt.differentiableWithinAt
      (fun s hs => hl s (by
        rw [Metric.mem_ball, dist_zero_right] at hs
        exact hs.le))
  have hcont : ContinuousOn (f ∘ l) (Metric.closedBall (0 : ℂ) r) := by
    intro t ht
    have ht' : ‖t‖ ≤ r := by
      rw [Metric.mem_closedBall, dist_zero_right] at ht
      exact ht
    have hmem : l t ∈ Metric.closedBall z R := hl t ht'
    have hlt : ContinuousAt l t := by
      simp only [l]
      fun_prop
    exact ((hf (l t) hmem).continuousWithinAt).comp hlt.continuousWithinAt
      (fun s hs => hl s (by
        rw [Metric.mem_closedBall, dist_zero_right] at hs
        exact hs))
  have hd : DiffContOnCl ℂ (f ∘ l) (Metric.ball (0 : ℂ) r) :=
    ⟨hgdiff, by
      rw [closure_ball (0 : ℂ) hrpos.ne']
      exact hcont⟩
  have hC : ∀ t ∈ Metric.sphere (0 : ℂ) r, ‖(f ∘ l) t‖ ≤ M := by
    intro t ht
    have hnorm : ‖t‖ = r := by rwa [Metric.mem_sphere, dist_zero_right] at ht
    have hsph : l t ∈ Metric.sphere z R := by
      rw [Metric.mem_sphere, dist_eq_norm]
      simp only [l, add_sub_cancel_left, norm_smul]
      rw [hnorm, hr]
      field_simp
    exact hM (l t) hsph
  have key := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hrpos hd hC
  rw [hcomp.deriv] at key
  calc ‖fderiv ℂ f z v‖ ≤ M / r := key
    _ = M * ‖v‖ / R := by rw [hr]; field_simp

theorem norm_fderiv_ball_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {z : E} {R M : ℝ} (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (Metric.ball z R))
    (hM : ∀ u ∈ Metric.ball z R, ‖f u‖ ≤ M) {w : E} (hw : w ∈ Metric.ball z (R / 2)) (v : E) :
    ‖fderiv ℂ f w v‖ ≤ 2 * M * ‖v‖ / R := by
  have hw' : dist w z < R / 2 := hw
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM z (Metric.mem_ball_self hR))
  by_cases hv : v = 0
  · simp [hv]
  · have hdiff : DifferentiableOn ℂ f (Metric.closedBall w (R / 2)) := by
      intro u hu
      have hu' : u ∈ Metric.ball z R := by
        rw [Metric.mem_closedBall] at hu
        rw [Metric.mem_ball]
        have := dist_triangle u w z
        linarith
      exact ((hf u hu').differentiableAt).differentiableWithinAt
    have hsph : ∀ u ∈ Metric.sphere w (R / 2), ‖f u‖ ≤ M := by
      intro u hu
      apply hM u
      rw [Metric.mem_sphere] at hu
      rw [Metric.mem_ball]
      have := dist_triangle u w z
      linarith
    have key := norm_fderiv_le_of_sphere_bound (by positivity : (0 : ℝ) < R / 2) hv hdiff hsph
    calc ‖fderiv ℂ f w v‖ ≤ M * ‖v‖ / (R / 2) := key
      _ = 2 * M * ‖v‖ / R := by field_simp

end Hilbert16.MixedLayers.MixedChargeExpansion
