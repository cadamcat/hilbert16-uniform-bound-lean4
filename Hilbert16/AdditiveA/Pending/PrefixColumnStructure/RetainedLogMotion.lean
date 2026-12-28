import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
/-! # Motion of retained scale logarithms -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Bound the ordinary background by
`exists_lipschitz_on_double_ball_local`, using the analytic extension on
`ball (complexify b) (4 * additiveOrdRadius X G)`. Expand `nodeScaleLog`.
Every coefficient before `j` is zero by `flagFirstIndex_zero_of_lt_local`.
Bound the remaining sum by the sum of norms and then by
`S * sum retained motion`, where `S := sum l, |F.coefficient u l|`.
Take `L := Lbackground + S`; nonnegativity and distributivity finish.
Source: `06-additive.tex:1209–1230,1436–1450`;
`07-regular.tex:528–557`. -/
theorem nodeScaleLog_lipschitz_retained (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (j : ℕ) (u : Fin m)
    (hu : j ≤ flagFirstIndex (F.coefficient u)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x₀ x : ComplexSpace (n + k),
      complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) →
      complexOrdinaryPart x ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) →
      ‖nodeScaleLog (additiveChartExtension G) u x -
          nodeScaleLog (additiveChartExtension G) u x₀‖ ≤
        L * (‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ +
          ∑ l : Fin m, if j ≤ l.val then
            ‖flagScales (additiveChartExtension G) x l -
              flagScales (additiveChartExtension G) x₀ l‖ else 0) := by
  have hρ : 0 < additiveOrdRadius X G := additiveOrdRadius_pos X G
  -- the ordinary background is analytic on the quadrupled ball, inside the chart domain
  have hdom : Metric.ball (complexify b) (4 * additiveOrdRadius X G) ⊆
      (additiveChartExtension G).domain := fun w hw =>
    (ball_four_additiveOrdRadius_subset X G hw).1.1.1.1.1
  have hbg_an : AnalyticOnNhd ℂ (fun w => (additiveChartExtension G).background w u)
      (Metric.ball (complexify b) (4 * additiveOrdRadius X G)) :=
    ((additiveChartExtension G).background_analytic u).mono hdom
  obtain ⟨Lb, hLb_nn, hLb⟩ := exists_lipschitz_on_double_ball_local hρ hbg_an
  have hS_nn : 0 ≤ ∑ l : Fin m, |F.coefficient u l| :=
    Finset.sum_nonneg fun l _ => abs_nonneg _
  refine ⟨Lb + ∑ l : Fin m, |F.coefficient u l|, add_nonneg hLb_nn hS_nn,
    fun x₀ x hx₀ hx => ?_⟩
  have hx₀' : complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (2 * additiveOrdRadius X G) :=
    Metric.ball_subset_ball (by linarith) hx₀
  have hx' : complexOrdinaryPart x ∈ Metric.ball (complexify b) (2 * additiveOrdRadius X G) :=
    Metric.ball_subset_ball (by linarith) hx
  -- Lipschitz bound for the ordinary background
  have hbg : ‖(additiveChartExtension G).background (complexOrdinaryPart x) u -
      (additiveChartExtension G).background (complexOrdinaryPart x₀) u‖ ≤
      Lb * ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ :=
    hLb _ _ hx₀' hx'
  -- coefficients below j vanish; every coefficient is at most the coefficient mass
  have hterm : ∀ v : Fin m,
      ‖((F.coefficient u v : ℝ) : ℂ) * (flagScales (additiveChartExtension G) x v -
          flagScales (additiveChartExtension G) x₀ v)‖ ≤
        (∑ l : Fin m, |F.coefficient u l|) *
          (if j ≤ v.val then ‖flagScales (additiveChartExtension G) x v -
            flagScales (additiveChartExtension G) x₀ v‖ else 0) := by
    intro v
    by_cases hjv : j ≤ v.val
    · rw [if_pos hjv, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun l _ => abs_nonneg (F.coefficient u l)) (Finset.mem_univ v))
        (norm_nonneg _)
    · have hv0 : F.coefficient u v = 0 :=
        flagFirstIndex_zero_of_lt_local (ν := F.coefficient u) v.isLt
          (lt_of_lt_of_le (not_le.mp hjv) hu)
      rw [if_neg hjv, hv0]
      simp
  have hsum : ‖∑ v : Fin m, ((F.coefficient u v : ℝ) : ℂ) * (flagScales (additiveChartExtension G) x v -
          flagScales (additiveChartExtension G) x₀ v)‖ ≤
      (∑ l : Fin m, |F.coefficient u l|) *
        ∑ l : Fin m, (if j ≤ l.val then ‖flagScales (additiveChartExtension G) x l -
          flagScales (additiveChartExtension G) x₀ l‖ else 0) := by
    rw [Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => hterm v)
  have hsplit : nodeScaleLog (additiveChartExtension G) u x -
      nodeScaleLog (additiveChartExtension G) u x₀ =
      ∑ v : Fin m, ((F.coefficient u v : ℝ) : ℂ) * (flagScales (additiveChartExtension G) x v -
          flagScales (additiveChartExtension G) x₀ v) +
      ((additiveChartExtension G).background (complexOrdinaryPart x) u -
        (additiveChartExtension G).background (complexOrdinaryPart x₀) u) := by
    unfold nodeScaleLog
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have hT : 0 ≤ ∑ l : Fin m, (if j ≤ l.val then ‖flagScales (additiveChartExtension G) x l -
          flagScales (additiveChartExtension G) x₀ l‖ else 0) :=
    Finset.sum_nonneg fun l _ => by split_ifs <;> positivity
  have hΔ : 0 ≤ ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ := norm_nonneg _
  rw [hsplit]
  refine (norm_add_le _ _).trans ((add_le_add hsum hbg).trans ?_)
  nlinarith [mul_nonneg hLb_nn hT, mul_nonneg hS_nn hΔ]

end Hilbert16.AdditiveA
