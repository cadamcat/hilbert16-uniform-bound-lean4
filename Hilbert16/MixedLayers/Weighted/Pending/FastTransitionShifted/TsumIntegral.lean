import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-!
# Exchanging a dominated series with an integral over the unit interval
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set MeasureTheory intervalIntegral
open scoped Topology

/- Proof sketch. Each `a i` is continuous on `[0, 1]`, hence interval integrable, and `‖∫₀¹ a i‖ ≤ B i`
(`intervalIntegral.norm_integral_le_of_norm_le_const`), so the integrals are summable. The partial sums of `∑ a i s` are dominated by
the constant `∑' i, B i` and converge pointwise on `[0, 1]` (Weierstrass test, `Summable.of_norm_bounded`); dominated convergence
for interval integrals (`intervalIntegral.hasSum_integral_of_dominated_convergence` with bound `fun i _ => B i`, or
`MeasureTheory.integral_tsum` / `intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm` after restricting to
`ContinuousMap`s on `[0, 1]`) gives the `HasSum`. -/
/-- A series of continuous functions on `[0, 1]` dominated by a summable sequence of constants may be integrated termwise. -/
theorem hasSum_intervalIntegral_of_dominated {ι : Type*} [Countable ι] {a : ι → ℝ → ℂ} {B : ι → ℝ}
    (ha : ∀ i, ContinuousOn (a i) (Icc 0 1)) (hB : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ‖a i s‖ ≤ B i)
    (hBs : Summable B) :
    HasSum (fun i => ∫ s in (0 : ℝ)..1, a i s) (∫ s in (0 : ℝ)..1, ∑' i, a i s) := by
  have hIoc : uIoc (0 : ℝ) 1 ⊆ Icc 0 1 := by
    rw [uIoc_of_le zero_le_one]
    exact Ioc_subset_Icc_self
  refine intervalIntegral.hasSum_integral_of_dominated_convergence (F := a)
    (f := fun s => ∑' i, a i s) (fun i _ => B i) ?_ ?_ ?_ ?_ ?_
  · intro i
    exact ((ha i).aestronglyMeasurable measurableSet_Icc).mono_set hIoc
  · intro i
    exact ae_of_all _ fun t ht => hB i t (hIoc ht)
  · exact ae_of_all _ fun t _ => hBs
  · exact intervalIntegrable_const
  · refine ae_of_all _ fun t ht => ?_
    have hs : Summable (fun n => a n t) := Summable.of_norm_bounded hBs fun n => hB n t (hIoc ht)
    exact hs.hasSum

end Hilbert16.MixedLayers
