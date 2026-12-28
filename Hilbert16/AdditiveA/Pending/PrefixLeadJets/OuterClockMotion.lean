import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.OuterBins
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-! # Motion of the outer clock -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The coefficients of the outer clock vanish strictly below its leading node. -/
private theorem outerClock_coefficient_eq_zero_of_lt (hmodel : IsAdditiveModel model)
    (G : PrimitiveFlagMap model D) (l : Fin m)
    (hl : l.val < (additiveOuterLeadNode hmodel G).val) :
    clockCoefficients_local (G.clockExpression 1) l = 0 := by
  rw [additiveMap_clockExpression_one hmodel G]
  show (G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient l = 0
  exact (Classical.choose_spec (G.primary (additiveOuterPrimaryIndex hmodel G)).positive_leading).2
    l hl

/-- Lipschitz bound for the outer clock when its clock coefficients below `j` vanish. -/
private theorem chartClock1Val_lipschitz_of_lower (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (j : ℕ)
    (hlower : ∀ l : Fin m, l.val < j → clockCoefficients_local (G.clockExpression 1) l = 0) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x₀ x : ComplexSpace (n + k),
      complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) →
      complexOrdinaryPart x ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) →
      ‖chartClock1Val G x - chartClock1Val G x₀‖ ≤
        L * (‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ +
          ∑ l : Fin m, if j ≤ l.val then
            ‖flagScales (additiveChartExtension G) x l -
              flagScales (additiveChartExtension G) x₀ l‖ else 0) := by
  have hρ : 0 < additiveOrdRadius X G := additiveOrdRadius_pos X G
  -- the outer ordinary clock is analytic on the quadrupled ball, inside the clock1 domain
  have hdom : Metric.ball (complexify b) (4 * additiveOrdRadius X G) ⊆
      (additiveChartData G).clock1.domain := fun w hw =>
    (ball_four_additiveOrdRadius_subset X G hw).1.1.1.2
  have hclock_an : AnalyticOnNhd ℂ (chartClock1Ord G)
      (Metric.ball (complexify b) (4 * additiveOrdRadius X G)) :=
    fun w hw => analyticAt_chartClock1Ord G (hdom hw)
  obtain ⟨Lo, hLo_nn, hLo⟩ := exists_lipschitz_on_double_ball_local hρ hclock_an
  have hS_nn : 0 ≤ ∑ l : Fin m, |clockCoefficients_local (G.clockExpression 1) l| :=
    Finset.sum_nonneg fun l _ => abs_nonneg _
  refine ⟨Lo + ∑ l : Fin m, |clockCoefficients_local (G.clockExpression 1) l|,
    add_nonneg hLo_nn hS_nn, fun x₀ x hx₀ hx => ?_⟩
  have hx₀' : complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (2 * additiveOrdRadius X G) :=
    Metric.ball_subset_ball (by linarith) hx₀
  have hx' : complexOrdinaryPart x ∈ Metric.ball (complexify b) (2 * additiveOrdRadius X G) :=
    Metric.ball_subset_ball (by linarith) hx
  -- Lipschitz bound for the ordinary part of the outer clock
  have hord : ‖chartClock1Ord G (complexOrdinaryPart x) -
      chartClock1Ord G (complexOrdinaryPart x₀)‖ ≤
      Lo * ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ :=
    hLo _ _ hx₀' hx'
  -- coefficients below `j` vanish, so each term is bounded by the coefficient mass
  have hterm : ∀ v : Fin m,
      ‖((clockCoefficients_local (G.clockExpression 1) v : ℝ) : ℂ) *
          (flagScales (additiveChartExtension G) x v -
            flagScales (additiveChartExtension G) x₀ v)‖ ≤
        (∑ l : Fin m, |clockCoefficients_local (G.clockExpression 1) l|) *
          (if j ≤ v.val then ‖flagScales (additiveChartExtension G) x v -
            flagScales (additiveChartExtension G) x₀ v‖ else 0) := by
    intro v
    by_cases hjv : j ≤ v.val
    · rw [if_pos hjv, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        (Finset.single_le_sum
          (fun l _ => abs_nonneg (clockCoefficients_local (G.clockExpression 1) l))
          (Finset.mem_univ v))
        (norm_nonneg _)
    · have hv0 : clockCoefficients_local (G.clockExpression 1) v = 0 :=
        hlower v (not_le.mp hjv)
      rw [if_neg hjv, hv0]
      simp
  have hsum : ‖∑ v : Fin m, ((clockCoefficients_local (G.clockExpression 1) v : ℝ) : ℂ) *
          (flagScales (additiveChartExtension G) x v -
            flagScales (additiveChartExtension G) x₀ v)‖ ≤
      (∑ l : Fin m, |clockCoefficients_local (G.clockExpression 1) l|) *
        ∑ l : Fin m, (if j ≤ l.val then ‖flagScales (additiveChartExtension G) x l -
          flagScales (additiveChartExtension G) x₀ l‖ else 0) := by
    rw [Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => hterm v)
  -- split the difference of the two clock values
  have hsplit : chartClock1Val G x - chartClock1Val G x₀ =
      ∑ v : Fin m, ((clockCoefficients_local (G.clockExpression 1) v : ℝ) : ℂ) *
          (flagScales (additiveChartExtension G) x v -
            flagScales (additiveChartExtension G) x₀ v) +
        (chartClock1Ord G (complexOrdinaryPart x) -
          chartClock1Ord G (complexOrdinaryPart x₀)) := by
    rw [chartClock1Val_eq_sum G x, chartClock1Val_eq_sum G x₀]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have hT : 0 ≤ ∑ l : Fin m, (if j ≤ l.val then ‖flagScales (additiveChartExtension G) x l -
      flagScales (additiveChartExtension G) x₀ l‖ else 0) :=
    Finset.sum_nonneg fun l _ => by split_ifs <;> positivity
  have hΔ : 0 ≤ ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ := norm_nonneg _
  rw [hsplit]
  refine (norm_add_le _ _).trans ((add_le_add hsum hord).trans ?_)
  nlinarith [mul_nonneg hLo_nn hT, mul_nonneg hS_nn hΔ]

/-- The outer clock moves at most linearly with the ordinary part and the scales from the outer
leading node on.

Proof sketch: as `chartClock0Val_lipschitz_retained` (`PrefixColumnStructure/InnerClockMotion.lean`)
for the outer clock: `exists_lipschitz_on_double_ball_local` (`PrefixValues.lean:2281`) for
`chartClock1Ord G` on `ball (complexify b) (2 ρ)` (analytic there: `ball_four_additiveOrdRadius_subset`,
`additiveOrdTarget` ⊆ box room ⊆ `clock1.domain`); expand `chartClock1Val_eq_sum`
(`PrefixShifts.lean:820`); the coefficients `clockCoefficients_local (G.clockExpression 1)` vanish before
`i` (`additiveMap_clockExpression_one`, `positive_leading`); take `L := L_ord + Σ_l |c_l|`.
Source: `06-additive.tex:1209–1230`; `07-regular.tex:528–557`. -/
theorem chartClock1Val_lipschitz_retained (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x₀ x : ComplexSpace (n + k),
      complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) →
      complexOrdinaryPart x ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) →
      ‖chartClock1Val G x - chartClock1Val G x₀‖ ≤
        L * (‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ +
          ∑ l : Fin m, if (additiveOuterLeadNode hmodel G).val ≤ l.val then
            ‖flagScales (additiveChartExtension G) x l -
              flagScales (additiveChartExtension G) x₀ l‖ else 0) := by
  exact chartClock1Val_lipschitz_of_lower X G (additiveOuterLeadNode hmodel G).val
    (fun l hl => outerClock_coefficient_eq_zero_of_lt hmodel G l hl)

end Hilbert16.AdditiveA
