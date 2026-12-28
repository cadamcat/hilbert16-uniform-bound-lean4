import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.FastHomologicalDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- Source: `08-mixed.tex:836–850,1084–1092`.

The omission condition is identical in both steps. At state degree0 both non-omitted denominators are the imbalance. For m>0 use a*h-m=(a-m*h_inverse)*h and h nonzero to show h/(a*h-m)=(a-m*h_inverse)^(-1), even at a zero remaining divisor since division is total. Split on that divisor if field_simp needs its nonzero hypothesis. Reassociate the scalar product with the RHS.
Constants: ONLY h!=0; no pole-margin premise, analytic continuation or changed recursion. -/
theorem inverseSlopeInputStep_eq (S : MixedSpec)
    (h : ℂ) (hh : h ≠ 0) (eta : ComplexSpace S.ordinaryDimension)
    (u : MixedFastIndex S × ℕ → ℂ) (p : MixedFastIndex S × ℕ) :
    inverseSlopeInputStep S h eta u p = fastInputStep S h⁻¹ eta u p := by
  classical
  by_cases hzero : p.1 = 0 ∨ (p.2 = 0 ∧ mixedChartImbalance S p.1 = 0)
  · simp [inverseSlopeInputStep, fastInputStep, hzero]
  · have hμ : p.1 ≠ 0 := fun hμ => hzero (Or.inl hμ)
    by_cases hm : p.2 = 0
    · have himb : mixedChartImbalance S p.1 ≠ 0 := by
        intro himb
        exact hzero (Or.inr ⟨hm, himb⟩)
      simp [inverseSlopeInputStep, fastInputStep, hμ, hm, himb]
    · have hfactor : (mixedChartImbalance S p.1 : ℂ) * h - (p.2 : ℂ) =
          ((mixedChartImbalance S p.1 : ℂ) - (p.2 : ℂ) * h⁻¹) * h := by
        field_simp [hh]
      have hquot (z : ℂ) : h / (z * h) = z⁻¹ := by
        by_cases hz : z = 0
        · simp [hz]
        · field_simp [hh, hz]
      have hscale : h / ((mixedChartImbalance S p.1 : ℂ) * h - (p.2 : ℂ)) =
          ((mixedChartImbalance S p.1 : ℂ) - (p.2 : ℂ) * h⁻¹)⁻¹ := by
        rw [hfactor]
        exact hquot _
      simp only [inverseSlopeInputStep, fastInputStep]
      simp only [hμ, hm, stateHomologicalMultiplier]
      calc
        (h / ((mixedChartImbalance S p.1 : ℂ) * h - (p.2 : ℂ))) *
            fastInputRhs S eta (fun μ m => u (μ, m)) p.1 p.2 =
            ((mixedChartImbalance S p.1 : ℂ) - (p.2 : ℂ) * h⁻¹)⁻¹ *
              fastInputRhs S eta (fun μ m => u (μ, m)) p.1 p.2 := by
          rw [hscale]
        _ = fastInputRhs S eta (fun μ m => u (μ, m)) p.1 p.2 /
              ((mixedChartImbalance S p.1 : ℂ) - (p.2 : ℂ) * h⁻¹) := by
          rw [div_eq_mul_inv]
          exact mul_comm _ _

end Hilbert16.MixedLayers
