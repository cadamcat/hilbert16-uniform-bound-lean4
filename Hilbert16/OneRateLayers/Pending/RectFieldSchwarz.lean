import Mathlib.Analysis.Complex.Schwarz
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.PassageSetup
/-!
# Schwarz bound of the rectified field in the fast variables
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. If `E = 0` use `R.zero_fast`. Otherwise let `u = ‖E‖⁻¹ • E` and `g t = R.field (x, t • u)` on `ball (0 : ℂ) R.fastRadius`: it is differentiable there (`R.field_analytic`, `‖t • u‖ = ‖t‖`), `g 0 = 0`, and maps into `ball 0 (2 * R.bound)` (`R.bounded`, `R.bound_positive`). `Complex.dist_le_div_mul_dist_of_mapsTo_ball` at `t = ‖E‖` gives the bound, since `(‖E‖ : ℂ) • u = E`. -/
/-- The rectified field vanishes linearly in the fast variables. -/
theorem rectField_norm_le {S : LayerSpec} (R : LayerRectification S)
    {x : OneRatePoint S.ordinaryDimension} (hx : x ∈ rectBox R)
    {E : ComplexSpace (layerFastDimension S)} (hE : ‖E‖ < R.fastRadius) :
    ‖R.field (x, E)‖ ≤ 2 * R.bound / R.fastRadius * ‖E‖ := by
  by_cases hEz : E = 0
  · subst E
    simp [R.zero_fast x hx]
  · have hEnorm : 0 < ‖E‖ := norm_pos_iff.mpr hEz
    let u : ComplexSpace (layerFastDimension S) := (‖E‖ : ℂ)⁻¹ • E
    let g : ℂ → ℂ := fun t => R.field (x, t • u)
    have hnormu : ‖u‖ = 1 := by
      simp [u, norm_smul, norm_inv, Complex.norm_real]
      exact inv_mul_cancel₀ hEnorm.ne'
    have hdiff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) R.fastRadius) := by
      intro t ht
      have ht' : ‖t‖ < R.fastRadius := by
        simpa [Metric.mem_ball, dist_zero_right] using ht
      have hdomain : (x, t • u) ∈ {y | y.1 ∈ rectBox R ∧ ‖y.2‖ < R.fastRadius} := by
        refine ⟨hx, ?_⟩
        rw [norm_smul, hnormu, mul_one]
        exact ht'
      have hfield : AnalyticAt ℂ R.field (x, t • u) :=
        R.field_analytic (x, t • u) hdomain
      have hsection : AnalyticAt ℂ
          (fun v : ComplexSpace (layerFastDimension S) => (x, v)) (t • u) := by
        fun_prop
      have hfieldSection : AnalyticAt ℂ
          (R.field ∘ fun v : ComplexSpace (layerFastDimension S) => (x, v)) (t • u) :=
        AnalyticAt.comp (𝕜 := ℂ) (g := R.field)
          (f := fun v : ComplexSpace (layerFastDimension S) => (x, v))
          (x := t • u) hfield hsection
      have hscale : AnalyticAt ℂ (fun z : ℂ => z • u) t := by
        fun_prop
      have hcomp : AnalyticAt ℂ
          ((R.field ∘ fun v : ComplexSpace (layerFastDimension S) => (x, v)) ∘
            fun z : ℂ => z • u) t :=
        AnalyticAt.comp (𝕜 := ℂ)
          (g := R.field ∘ fun v : ComplexSpace (layerFastDimension S) => (x, v))
          (f := fun z : ℂ => z • u) (x := t) hfieldSection hscale
      simpa [Function.comp_def, g] using hcomp.differentiableAt.differentiableWithinAt
    have hg0 : g 0 = 0 := by
      simp [g, R.zero_fast x hx]
    have hmaps : MapsTo g (Metric.ball (0 : ℂ) R.fastRadius)
        (Metric.closedBall (g 0) R.bound) := by
      intro t ht
      rw [Metric.mem_closedBall, hg0, dist_zero_right]
      have ht' : ‖t‖ < R.fastRadius := by
        simpa [Metric.mem_ball, dist_zero_right] using ht
      have hbound := R.bounded x (t • u) hx (by
        rw [norm_smul, hnormu, mul_one]
        exact ht')
      simpa [g] using hbound
    have hzt : (‖E‖ : ℂ) ∈ Metric.ball (0 : ℂ) R.fastRadius := by
      simpa [Metric.mem_ball, dist_zero_right] using hE
    have hschwarz := Complex.dist_le_div_mul_dist_of_mapsTo_ball
      hdiff hmaps hzt
    have hpoint : (‖E‖ : ℂ) • u = E := by
      simp [u, smul_smul, hEnorm.ne']
    have hnorm : ‖R.field (x, E)‖ ≤ R.bound / R.fastRadius * ‖E‖ := by
      simpa [g, hg0, hpoint, dist_zero_right] using hschwarz
    calc
      ‖R.field (x, E)‖ ≤ R.bound / R.fastRadius * ‖E‖ := hnorm
      _ ≤ 2 * R.bound / R.fastRadius * ‖E‖ := by
        have hcoeff : R.bound / R.fastRadius ≤ 2 * R.bound / R.fastRadius := by
          have h0 : 0 ≤ R.bound / R.fastRadius :=
            div_nonneg R.bound_positive.le R.fast_positive.le
          rw [show 2 * R.bound / R.fastRadius = 2 * (R.bound / R.fastRadius) by ring]
          linarith
        exact mul_le_mul_of_nonneg_right hcoeff (norm_nonneg E)

end Hilbert16.OneRateLayers
