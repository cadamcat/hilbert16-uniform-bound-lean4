import Hilbert16.MixedLayers.GeometricGevreyDefs
import Hilbert16.MixedLayers.Pending.GeometricRealTail
import Hilbert16.MixedLayers.Pending.GevreyCauchyCoefficient
import Hilbert16.MixedLayers.Pending.GevreyCoefficientSummable
import Hilbert16.MixedLayers.Pending.GevreyGrowthAbsorption
import Hilbert16.MixedLayers.Pending.GevreyHighMass
import Hilbert16.MixedLayers.Pending.GevreyLowMass
import Hilbert16.MixedLayers.Pending.GevreyParameters
import Hilbert16.MixedLayers.Pending.GevreyPolynomialBound
import Hilbert16.MixedLayers.Pending.GevreySumSplit
import Hilbert16.MixedLayers.Pending.GevreyTaylorHasSum
import Hilbert16.MixedLayers.Pending.GevreyTaylorRemainder
import Hilbert16.MixedLayers.Pending.MassFiberWeighted
import Hilbert16.MixedLayers.SmallActualDefs
/-! # Uniform optimal truncation from geometric mass decay -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Explicit Taylor estimates, with bounds uniform in the analytic function.
Source: `08-mixed.tex:737–768`. -/
theorem normalizedTaylorCalculus : NormalizedTaylorCalculus where
  coefficient := gevrey_cauchy_coefficient
  hasSum := gevrey_taylor_hasSum
  remainder := gevrey_taylor_remainder gevrey_cauchy_coefficient gevrey_taylor_hasSum
  polynomial := gevrey_polynomial_bound

/-- Nonnegative fiber comparison and real-threshold geometric tails.
Source: `08-mixed.tex:742–768`. -/
theorem geometricMassCalculus {I : Type*} : GeometricMassCalculus I where
  weighted_sum := fun mass v eta C hv hs he he1 hC hg g hg0 hgs =>
    mass_fiber_weighted_sum_le mass v eta C hv hs he he1 hC hg g hg0 hgs
  tail := geometric_real_tail_bound

/-- Constants are fixed by the geometric data before any coefficient function is selected.
Source: `08-mixed.tex:755–768`. -/
theorem geometricGevreyControl {I : Type*} (D : GeometricGevreyData I) : GeometricGevreyControl D := by
  have P := geometricGevrey_parameter_facts D
  have hc := gevrey_family_coefficient_summable D normalizedTaylorCalculus
  have hcomp : ∀ eps : ℝ, 0 < eps → ∀ f : I → ℂ → ℂ, GeometricGevreyFamily D f →
      ∀ h ∈ mixedSmallTransverse, ‖h‖ < geometricGevreySmallRadius D.radius → ∀ J : ℕ,
      eps / ‖h‖ ≤ ((J + 1 : ℕ) : ℝ) → (J : ℝ) * ‖h‖ ≤ geometricGevreyCutoff D.radius D.ratio →
      ‖(∑' i : I, f i h) - gevreySumPolynomial f J h‖ ≤ geometricGevreyBound D *
        Real.exp (-geometricGevreyBudgetRate D.radius D.ratio eps / ‖h‖) := by
    intro eps heps f hf h hh hsmall J hJlow hJhigh
    let t : ℝ := D.radius / (4 * ‖h‖)
    have hlo := gevrey_low_mass_bound D normalizedTaylorCalculus P eps heps f hf h hh hsmall J hJlow
    have hhi := gevrey_high_mass_bound D normalizedTaylorCalculus geometricMassCalculus P
      gevrey_high_mass_growth f hf h hh hsmall J hJhigh
    have hsplit := gevrey_error_sum_split D f hf (hc f hf) h hh J t
    have hn := norm_add_le
      (∑' i : I, if (D.mass i : ℝ) ≤ t then f i h - gevreyTaylorPolynomial (f i) J h else 0)
      (∑' i : I, if t < (D.mass i : ℝ) then f i h - gevreyTaylorPolynomial (f i) J h else 0)
    rw [← hsplit] at hn
    have hlowExp : Real.exp (-(eps * Real.log 2) / ‖h‖) ≤
        Real.exp (-geometricGevreyBudgetRate D.radius D.ratio eps / ‖h‖) := by
      apply Real.exp_le_exp.mpr
      simpa only [neg_div] using neg_le_neg (div_le_div_of_nonneg_right (show geometricGevreyBudgetRate D.radius D.ratio eps ≤ eps * Real.log 2 from min_le_left _ _) (norm_nonneg h))
    have hhighExp : Real.exp (-((-Real.log D.ratio) * D.radius / 8) / ‖h‖) ≤
        Real.exp (-geometricGevreyBudgetRate D.radius D.ratio eps / ‖h‖) := by
      apply Real.exp_le_exp.mpr
      simpa only [neg_div] using neg_le_neg (div_le_div_of_nonneg_right (P.budget_rate_high eps) (norm_nonneg h))
    have hlow0 : 0 ≤ 2 * (∑' i : I, D.majorant i) := mul_nonneg (by norm_num) (tsum_nonneg D.nonnegative)
    calc
      ‖(∑' i : I, f i h) - gevreySumPolynomial f J h‖ ≤
          2 * (∑' i : I, D.majorant i) *
            Real.exp (-(eps * Real.log 2) / ‖h‖) +
          (2 * D.fiberConstant * Real.exp ((-Real.log D.ratio) / 8) / (1 - Real.sqrt D.ratio)) *
            Real.exp (-((-Real.log D.ratio) * D.radius / 8) / ‖h‖) :=
        hn.trans (add_le_add hlo hhi)
      _ ≤ 2 * (∑' i : I, D.majorant i) * Real.exp (-geometricGevreyBudgetRate D.radius D.ratio eps / ‖h‖) +
          (2 * D.fiberConstant * Real.exp ((-Real.log D.ratio) / 8) / (1 - Real.sqrt D.ratio)) *
            Real.exp (-geometricGevreyBudgetRate D.radius D.ratio eps / ‖h‖) :=
        add_le_add (mul_le_mul_of_nonneg_left hlowExp hlow0)
          (mul_le_mul_of_nonneg_left hhighExp P.high_nonnegative)
      _ = (2 * (∑' i : I, D.majorant i) +
          2 * D.fiberConstant * Real.exp ((-Real.log D.ratio) / 8) / (1 - Real.sqrt D.ratio)) *
            Real.exp (-geometricGevreyBudgetRate D.radius D.ratio eps / ‖h‖) := by ring
      _ ≤ geometricGevreyBound D * Real.exp (-geometricGevreyBudgetRate D.radius D.ratio eps / ‖h‖) :=
        mul_le_mul_of_nonneg_right P.bound_covers (Real.exp_nonneg _)
  refine { coefficient_summable := hc, comparison := hcomp, optimal := ?_ }
  intro f hf h hh hsmall
  have ht : 0 < ‖h‖ := by
    by_contra hn
    have hz : h = 0 := norm_eq_zero.mp (le_antisymm (le_of_not_gt hn) (norm_nonneg h))
    subst h
    simpa [mixedSmallTransverse] using hh
  exact hcomp (geometricGevreyCutoff D.radius D.ratio) P.cut_positive f hf h hh hsmall
    _ (P.floor_lower ‖h‖ ht) (P.floor_upper ‖h‖ ht)

end Hilbert16.MixedLayers
