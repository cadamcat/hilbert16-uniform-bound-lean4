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
import Hilbert16.MixedLayers.Pending.ChargeMonotone
import Hilbert16.MixedLayers.Pending.FastBaseOpen
import Hilbert16.MixedLayers.Pending.FastFiberOneAnalytic
import Hilbert16.MixedLayers.Pending.FastFiberOneZero
import Hilbert16.MixedLayers.Pending.FastFiberStage
import Hilbert16.MixedLayers.Pending.FastGraphAnalytic
import Hilbert16.MixedLayers.Pending.FiberCompositionAnalytic
import Hilbert16.MixedLayers.Pending.FiberCompositionCongr
import Hilbert16.MixedLayers.Pending.FieldTaylorAnalytic
import Hilbert16.MixedLayers.Pending.InverseDerivAnalytic
import Hilbert16.MixedLayers.Pending.OperationAnalytic
import Hilbert16.MixedLayers.Pending.ProductAnalytic
/-!
# Analytic dependence of the output fibers
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Strong induction on `m`, for all `μ` with `A μ < N`. `m = 1`: `fastFiber S 1 =
fastFiberOne S`, analytic on the room (`fastFiberOne_analytic`), which contains the domain.
For `2 ≤ m ≤ M` and `x₀` in the domain, work on the open set
`V = fastBaseDomain S N (4 ϱ) ∩ {x | ∀ ν ≤ μ, imb ν - (m - 1)(x.1 - x.2.1) ≠ 0}` (a finite
intersection: `{ν | ν ≤ μ}` is finite, `Set.Finite.isOpen_biInter`), which contains `x₀` by
the pole-free condition at `l = -(m - 1)`. On `V`, `fastFiber S m μ` is the product of
`fastFiberOne` and `fastReducedFiber S m` (definition; `fastFiberStage_eq`); the reduced
fiber at `ν ≤ μ` is a quotient by a nonvanishing analytic divisor of a product of
`mixedCoefficientAnalytic (·⁻¹) fastFiberOne` (analytic, `fastFiberOne_zero`,
`analyticOnNhd_iteratedDeriv_inv`) and a fiber composition, whose coefficient is analytic in
`x` (unfold `mixedFiberComposition`: coefficients of `eval₂Hom` of finite polynomials with
analytic coefficients — Taylor rows `mixedChartField_taylor_analytic`, graph
`fastGraph_analytic`, lower fibers by the induction hypothesis on `V`; compare
`analyticOnNhd_mixedStateComposition`). The lower fibers `k < m` need the induction
hypothesis only on `V` (their divisors are among the pole-free ones at `x₀`; shrink `V` to all
`2 ≤ k ≤ m`). -/
/-- Below the output cutoff the fibers of orders `1 ≤ m ≤ M` are analytic on the
pole-free domain. -/
theorem fastFiber_analytic (S : MixedSpec) (h : S.damped = true) (R : FastChartRoom S)
    {N M m : ℕ} (hm : 1 ≤ m) (hmM : m ≤ M) (μ : MixedFastIndex S)
    (hA : mixedChartLeftCharge S μ < N) :
    AnalyticOnNhd ℂ (fastFiber S m μ) (mixedFastChartDomain S N M (4 * R.parameterRadius)) := by
  classical
  revert hm hmM μ hA
  induction m using Nat.strong_induction_on with
  | h m ih =>
      intro hm hmM μ hA
      by_cases hm1 : m = 1
      · subst m
        simpa [fastFiber, fastFiberStage] using
          (fastFiberOne_analytic S h R μ hA).mono
            (mixedFastChartDomain_subset_base S N M (4 * R.parameterRadius))
      · have hm2 : 2 ≤ m := by omega
        have hparamRadius : 4 * R.parameterRadius ≤ S.parameterRadius := by
          nlinarith [R.parameter_positive, R.parameter_inside]
        let U : Set (MixedChartParameter S) :=
          mixedFastChartDomain S N M (4 * R.parameterRadius)
        have hUbase : U ⊆ fastBaseDomain S N (4 * R.parameterRadius) := by
          intro x hx
          exact mixedFastChartDomain_subset_base S N M (4 * R.parameterRadius) hx
        have hcharge : ∀ ν : MixedFastIndex S, ν ≤ μ →
            mixedChartLeftCharge S ν < N := by
          intro ν hν
          exact lt_of_le_of_lt (mixedChartCharge_mono S h hν).1 hA
        have hcoord : AnalyticOnNhd ℂ
            (fun x : MixedChartParameter S => x.2.2) U := by
          intro x hx
          exact (analyticAt_snd.comp analyticAt_snd)
        have hfield : ∀ κ, κ ≤ μ → ∀ j,
            AnalyticOnNhd ℂ
              (fun x => iteratedDeriv j (mixedChartField S x.2.2 κ) 0) U := by
          intro κ hκ j
          exact (mixedChartField_taylor_analytic S h κ j).comp hcoord
            (by
              intro x hx
              have hx' : x ∈ mixedFastChartDomain S N M (4 * R.parameterRadius) := hx
              exact lt_of_lt_of_le hx'.2.2.2.1 hparamRadius)
        have hgraph : ∀ ν, ν ≤ μ →
            AnalyticOnNhd ℂ (fun x => fastGraph S ν x) U := by
          intro ν hν
          exact (fastGraph_analytic S h hparamRadius ν (hcharge ν hν)).mono hUbase
        have hstage : ∀ k, 1 ≤ k → k ≤ m → ∀ ν, ν ≤ μ →
            AnalyticOnNhd ℂ
              (fun x => if k < m then fastFiberStage S (m - 1) k ν x else 0) U := by
          intro k hk1 hkm ν hν
          by_cases hkm' : k < m
          · have hstageEq : fastFiberStage S (m - 1) k = fastFiber S k :=
              fastFiberStage_eq S (by omega)
            have hνA := hcharge ν hν
            have hkM : k ≤ M := le_trans (Nat.le_of_lt hkm') hmM
            rw [hstageEq]
            simpa [hkm'] using ih k hkm' hk1 hkM ν hνA
          · have : k = m := by omega
            simpa [hkm'] using
              (analyticOnNhd_const : AnalyticOnNhd ℂ
                (fun _ : MixedChartParameter S => (0 : ℂ)) U)
        have hcomposition : ∀ ν, ν ≤ μ →
            AnalyticOnNhd ℂ
              (fun x => mixedFiberComposition S (mixedChartField S x.2.2)
                (fun κ => fastGraph S κ x)
                (fun k κ => if k < m then fastFiberStage S (m - 1) k κ x else 0)
                m ν) U := by
          intro ν hν
          apply analyticOnNhd_mixedFiberComposition
          · intro κ hκ j
            exact hfield κ (le_trans hκ hν) j
          · intro κ hκ
            exact hgraph κ (le_trans hκ hν)
          · intro k hk1 hkm κ hκ
            exact hstage k hk1 hkm κ (le_trans hκ hν)
        have hreciprocal : ∀ ν, ν ≤ μ →
            AnalyticOnNhd ℂ
              (fun x => mixedCoefficientAnalytic (fun z : ℂ => z⁻¹)
                (fun κ => fastFiberOne S κ x) ν) U := by
          intro ν hν
          apply analyticOnNhd_mixedCoefficientAnalytic
          · intro κ hκ
            exact (fastFiberOne_analytic S h R κ (hcharge κ (le_trans hκ hν))).mono hUbase
          · intro j
            exact analyticOnNhd_iteratedDeriv_inv
              ((fastFiberOne_analytic S h R 0 (hcharge 0 (by
                intro i
                exact Nat.zero_le _))).mono hUbase)
              (by
                intro x hx
                rw [fastFiberOne_zero]
                exact one_ne_zero)
              j
        have hnum : ∀ ν, ν ≤ μ →
            AnalyticOnNhd ℂ
              (fun x => mixedCoefficientProduct
                (fun κ => mixedCoefficientAnalytic (fun z : ℂ => z⁻¹)
                  (fun ξ => fastFiberOne S ξ x) κ)
                (fun κ => mixedFiberComposition S (mixedChartField S x.2.2)
                  (fun ξ => fastGraph S ξ x)
                  (fun k ξ => if k < m then fastFiberStage S (m - 1) k ξ x else 0)
                  m κ) ν) U := by
          intro ν hν
          apply analyticOnNhd_mixedCoefficientProduct
          · intro κ hκ
            exact hreciprocal κ (le_trans hκ hν)
          · intro κ hκ
            exact hcomposition κ (le_trans hκ hν)
        have hden : ∀ ν, AnalyticOnNhd ℂ
            (fun x : MixedChartParameter S =>
              (mixedChartImbalance S ν : ℂ) - ((m : ℂ) - 1) * (x.1 - x.2.1)) U := by
          intro ν
          intro x hx
          exact analyticAt_const.sub
            (analyticAt_const.mul
              (analyticAt_fst.sub (analyticAt_fst.comp analyticAt_snd)))
        have hden_ne : ∀ ν, ∀ x ∈ U,
            (mixedChartImbalance S ν : ℂ) - ((m : ℂ) - 1) * (x.1 - x.2.1) ≠ 0 := by
          intro ν x hx
          have hx' : x ∈ mixedFastChartDomain S N M (4 * R.parameterRadius) := hx
          let l : ℤ := -((m - 1 : ℕ) : ℤ)
          have hl0 : l ≠ 0 := by
            dsimp [l]
            omega
          have hlM : l.natAbs ≤ M := by
            dsimp [l]
            simp only [Int.natAbs_neg, Int.natAbs_natCast]
            omega
          have hpole := hx'.2.2.2.2.1 ν l hl0 hlM
          have hlcast : (l : ℂ) = -((m : ℂ) - 1) := by
            have hlInt : l = -(m : ℤ) + 1 := by
              dsimp [l]
              omega
            rw [hlInt]
            push_cast
            ring
          have hEq : (mixedChartImbalance S ν : ℂ) +
              (l : ℂ) * (x.1 - x.2.1) =
                (mixedChartImbalance S ν : ℂ) - ((m : ℂ) - 1) * (x.1 - x.2.1) := by
            rw [hlcast]
            ring
          rw [hEq] at hpole
          exact hpole
        have hred : ∀ ν, ν ≤ μ →
            AnalyticOnNhd ℂ (fastReducedFiber S m ν) U := by
          intro ν hν
          change AnalyticOnNhd ℂ
            (fun x => (mixedCoefficientProduct
              (fun κ => mixedCoefficientAnalytic (fun z : ℂ => z⁻¹)
                (fun ξ => fastFiberOne S ξ x) κ)
              (fun κ => mixedFiberComposition S (mixedChartField S x.2.2)
                (fun ξ => fastGraph S ξ x)
                (fun k ξ => if k < m then fastFiberStage S (m - 1) k ξ x else 0)
                m κ) ν) /
              ((mixedChartImbalance S ν : ℂ) - ((m : ℂ) - 1) * (x.1 - x.2.1))) U
          exact (hnum ν hν).div (hden ν) (hden_ne ν)
        have hproduct : AnalyticOnNhd ℂ
            (fun x => mixedCoefficientProduct (fun ν => fastFiber S 1 ν x)
              (fun ν => fastReducedFiber S m ν x) μ) U := by
          apply analyticOnNhd_mixedCoefficientProduct
          · intro ν hν
            simpa [fastFiber, fastFiberStage] using
              (fastFiberOne_analytic S h R ν (hcharge ν hν)).mono hUbase
          · intro ν hν
            exact hred ν hν
        have hfactor : fastFiber S m μ =
            (fun x => mixedCoefficientProduct (fun ν => fastFiber S 1 ν x)
              (fun ν => fastReducedFiber S m ν x) μ) := by
          funext x
          obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
          have hn : n ≠ 0 := by omega
          simp [fastFiber, fastFiberStage, fastReducedFiber, hn]
        rw [hfactor]
        exact hproduct

end Hilbert16.MixedLayers
