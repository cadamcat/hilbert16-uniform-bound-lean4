import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartArray
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartField
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleFree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientAnalytic
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartDomain
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFiberComposition
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.Pending.AnalyticCongr
import Hilbert16.MixedLayers.Pending.ChargeMonotone
import Hilbert16.MixedLayers.Pending.FastFiberStage
import Hilbert16.MixedLayers.Pending.FiberCompositionCongr
import Hilbert16.MixedLayers.Pending.ProductCongr
/-!
# The restricted reduced fibers solve their equations
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. The divisor `imb - (m - 1)(c - β)` is nonzero: it is the pole-free
condition `hx.2.2.2.2.1` at `l = -(m - 1)` (`l ≠ 0` as `m ≥ 2`, `l.natAbs = m - 1 ≤ M`; push
casts: `((-(m - 1 : ℕ) : ℤ) : ℂ) = -((m : ℂ) - 1)`). With `hA`, `leftTrunc` is the
identity at `μ`; unfold `fastReducedFiber`, `fastReducedStep` and cancel the divisor
(`mul_div_cancel₀`). The remaining products agree by `mixedCoefficientProduct_congr`:
first factors by `mixedCoefficientAnalytic_congr` (`fastFiber S 1 = fastFiberOne S`, `leftTrunc`
is the identity at `κ ≤ ν ≤ μ` by `mixedChartCharge_mono`), second factors by
`mixedFiberComposition_congr`: graph coefficients as before, and for `1 ≤ k ≤ m`,
`if k < m then fastFiberStage S (m - 1) k κ x else 0` equals
`if k < m then leftTrunc S N (fastFiber S k) κ x else 0` by `fastFiberStage_eq`
(`k ≤ m - 1`) and the charge bound. -/
/-- Below the output cutoff the restricted reduced fibers solve
`[Δ - (m - 1)(c - β_s)] s_m = t₁⁻¹ [g(X, Y, T)]_{u^m}` for `2 ≤ m ≤ M`. -/
theorem fastFiber_equation (S : MixedSpec) (h : S.damped = true) {N M m : ℕ} {ρ : ℝ}
    (hm : 2 ≤ m) (hmM : m ≤ M) (μ : MixedFastIndex S) (x : MixedChartParameter S)
    (hx : x ∈ mixedFastChartDomain S N M ρ) (hA : mixedChartLeftCharge S μ < N) :
    ((mixedChartImbalance S μ : ℂ) - ((m : ℂ) - 1) * (x.1 - x.2.1)) *
        leftTrunc S N (fastReducedFiber S m) μ x =
      mixedCoefficientProduct (fun ν => mixedCoefficientAnalytic (fun z => z⁻¹)
        (fun κ => leftTrunc S N (fastFiber S 1) κ x) ν)
        (fun ν => mixedFiberComposition S (mixedChartField S x.2.2)
          (fun κ => leftTrunc S N (fastGraph S) κ x)
          (fun k κ => if k < m then leftTrunc S N (fastFiber S k) κ x else 0) m ν) μ := by
  let d : ℂ := (mixedChartImbalance S μ : ℂ) - ((m : ℂ) - 1) * (x.1 - x.2.1)
  have hd : d ≠ 0 := by
    let l : ℤ := -(m - 1 : ℕ)
    have hl : l ≠ 0 := by
      dsimp [l]
      omega
    have hlbound : l.natAbs ≤ M := by
      dsimp [l]
      simpa using (le_trans (Nat.sub_le m 1) hmM)
    have hpole := hx.2.2.2.2.1 μ l hl hlbound
    have hcast : (l : ℂ) = -((m : ℂ) - 1) := by
      dsimp [l]
      push_cast
      rw [Nat.cast_sub (by omega : 1 ≤ m)]
      norm_num
    intro hz
    apply hpole
    calc
      (mixedChartImbalance S μ : ℂ) + (l : ℂ) * (x.1 - x.2.1) = d := by
        rw [hcast]
        dsimp [d]
        ring
      _ = 0 := hz
  have hfirst : ∀ ν, ν ≤ μ →
      mixedCoefficientAnalytic (fun z => z⁻¹) (fun κ => fastFiberOne S κ x) ν =
        mixedCoefficientAnalytic (fun z => z⁻¹)
          (fun κ => leftTrunc S N (fastFiber S 1) κ x) ν := by
    intro ν hνμ
    apply mixedCoefficientAnalytic_congr
    intro κ hκν
    have hκμ : κ ≤ μ := le_trans hκν hνμ
    have hcharge : mixedChartLeftCharge S κ < N :=
      lt_of_le_of_lt (mixedChartCharge_mono S h hκμ).1 hA
    simp [leftTrunc, hcharge, fastFiber, fastFiberStage]
  have hproducts :
      mixedCoefficientProduct
        (fun ν => mixedCoefficientAnalytic (fun z => z⁻¹)
          (fun κ => fastFiberOne S κ x) ν)
        (fun ν => mixedFiberComposition S (mixedChartField S x.2.2)
          (fun κ => fastGraph S κ x)
          (fun k κ => if k < m then fastFiberStage S (m - 1) k κ x else 0) m ν) μ =
      mixedCoefficientProduct (fun ν => mixedCoefficientAnalytic (fun z => z⁻¹)
        (fun κ => leftTrunc S N (fastFiber S 1) κ x) ν)
        (fun ν => mixedFiberComposition S (mixedChartField S x.2.2)
          (fun κ => leftTrunc S N (fastGraph S) κ x)
          (fun k κ => if k < m then leftTrunc S N (fastFiber S k) κ x else 0) m ν) μ := by
    apply mixedCoefficientProduct_congr
    · exact hfirst
    · intro ν hνμ
      apply mixedFiberComposition_congr S
      · intro κ hκν j
        rfl
      · intro κ hκν
        have hκμ : κ ≤ μ := le_trans hκν hνμ
        have hcharge : mixedChartLeftCharge S κ < N :=
          lt_of_le_of_lt (mixedChartCharge_mono S h hκμ).1 hA
        simp [leftTrunc, hcharge]
      · intro k hk1 hkm κ hκν
        by_cases hkm' : k < m
        · have hstage : fastFiberStage S (m - 1) k = fastFiber S k :=
            fastFiberStage_eq S (by omega)
          have hκμ : κ ≤ μ := le_trans hκν hνμ
          have hcharge : mixedChartLeftCharge S κ < N :=
            lt_of_le_of_lt (mixedChartCharge_mono S h hκμ).1 hA
          simp [hkm', hstage, leftTrunc, hcharge]
        · simp [hkm']
  calc
    d * leftTrunc S N (fastReducedFiber S m) μ x =
        d * fastReducedFiber S m μ x := by
      congr 1
      simp [leftTrunc, hA]
    _ = mixedCoefficientProduct
        (fun ν => mixedCoefficientAnalytic (fun z => z⁻¹) (fun κ => fastFiberOne S κ x) ν)
        (fun ν => mixedFiberComposition S (mixedChartField S x.2.2)
          (fun κ => fastGraph S κ x)
          (fun k κ => if k < m then fastFiberStage S (m - 1) k κ x else 0) m ν) μ := by
      simp only [fastReducedFiber, fastReducedStep]
      rw [mul_div_cancel₀ _ hd]
    _ = _ := hproducts

end Hilbert16.MixedLayers
