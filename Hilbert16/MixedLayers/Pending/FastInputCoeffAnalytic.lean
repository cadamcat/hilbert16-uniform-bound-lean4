import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartField
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.Pending.ChargeMonotone
import Hilbert16.MixedLayers.Pending.FastInputDivisor
import Hilbert16.MixedLayers.Pending.FastInputFix
import Hilbert16.MixedLayers.Pending.FieldTaylorAnalytic
import Hilbert16.MixedLayers.Pending.ProductAnalytic
import Hilbert16.MixedLayers.Pending.ProductCongrStrict
/-!
# Analytic dependence of the input coefficients
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Strong induction on `additiveFastDegree μ`, for all `m` at once and all `μ`
with `B μ < N`. By `fastInputCoeff_fix` the coefficient is a guarded quotient
`fastInputRhs … μ m / (imb - m x.1)` (or `0`). By `mixedCoefficientProduct_congr_right`
(as in the proof of `fastInputCoeff_fix`) the product in `fastInputRhs` only reads the input
coefficients at fronts `ν ≤ μ`, `ν ≠ μ`, which have `B ν ≤ B μ < N` (`mixedChartCharge_mono`)
and smaller degree: replace the others by `0` and apply the induction hypothesis with
`analyticOnNhd_mixedCoefficientProduct`. The Taylor factors `fastTaylor S x.2.2 κ j` are
analytic in `x` (`mixedChartField_taylor_analytic` for `κ ≠ 0`, zero for `κ = 0`, divided by
`j!`). The divisor is nonzero for `m ≥ 1` (`fastInput_divisor`) and is `imb ≠ 0` in the
remaining unguarded case `m = 0`. -/
/-- Below the input cutoff every input coefficient is analytic on the room. -/
theorem fastInputCoeff_analytic (S : MixedSpec) (h : S.damped = true) {N : ℕ} {ρ : ℝ}
    (hρ : ρ ≤ S.parameterRadius) (μ : MixedFastIndex S) (m : ℕ)
    (hB : mixedChartRightCharge S μ < N) :
    AnalyticOnNhd ℂ (fun x => fastInputCoeff S x.1 x.2.2 μ m) (fastBaseDomain S N ρ) := by
  classical
  let U := fastBaseDomain S N ρ
  have hTaylor (κ : MixedFastIndex S) (j : ℕ) :
      AnalyticOnNhd ℂ (fun x : MixedChartParameter S => fastTaylor S x.2.2 κ j) U := by
    by_cases hκ : κ = 0
    · simp [fastTaylor, fastField, hκ]
      exact analyticOnNhd_const
    · have hη : AnalyticOnNhd ℂ (fun x : MixedChartParameter S => x.2.2) U := by
        let π₁ : MixedChartParameter S →L[ℂ]
            ℂ × ComplexSpace S.ordinaryDimension :=
          ContinuousLinearMap.snd ℂ ℂ (ℂ × ComplexSpace S.ordinaryDimension)
        let π₂ : (ℂ × ComplexSpace S.ordinaryDimension) →L[ℂ]
            ComplexSpace S.ordinaryDimension :=
          ContinuousLinearMap.snd ℂ ℂ (ComplexSpace S.ordinaryDimension)
        change AnalyticOnNhd ℂ (fun x => (π₂.comp π₁) x) U
        exact (π₂.comp π₁).analyticOnNhd U
      have hτ := mixedChartField_taylor_analytic S h κ j
      have hτ' : AnalyticOnNhd ℂ (fun x : MixedChartParameter S =>
          iteratedDeriv j (mixedChartField S x.2.2 κ) 0) U := by
        apply hτ.comp hη
        intro x hx
        exact lt_of_lt_of_le hx.2.2.2 hρ
      simpa [fastTaylor, fastField, hκ] using hτ'.div_const (c := (j.factorial : ℂ))
  suffices hAll : ∀ d : ℕ, ∀ μ : MixedFastIndex S, ∀ m : ℕ,
      additiveFastDegree μ = d → mixedChartRightCharge S μ < N →
        AnalyticOnNhd ℂ (fun x => fastInputCoeff S x.1 x.2.2 μ m) U by
    exact hAll (additiveFastDegree μ) μ m rfl hB
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
      intro μ m hdeg hBμ
      let p : (Fin (S.left.count + S.right.count + 1) → ℕ) := jointIndex S μ m
      let a : (Fin (S.left.count + S.right.count + 1) → ℕ) → MixedChartParameter S → ℂ := fun ν x =>
        fastTaylor S x.2.2 (jointFront S ν) (jointLast S ν)
      let b : (Fin (S.left.count + S.right.count + 1) → ℕ) → MixedChartParameter S → ℂ := fun ν x =>
        ((jointLast S ν : ℂ) + 1) *
          fastInputCoeff S x.1 x.2.2 (jointFront S ν) (jointLast S ν + 1)
      let b' : (Fin (S.left.count + S.right.count + 1) → ℕ) → MixedChartParameter S → ℂ := fun ν x =>
        if jointFront S ν = μ then 0 else b ν x
      have hfront_le (ν : Fin (S.left.count + S.right.count + 1) → ℕ) (hν : ν ≤ p) :
          jointFront S ν ≤ μ := by
        intro i
        have hi := hν (Fin.castAdd 1 i)
        simpa [p, jointIndex, jointFront] using hi
      have hfront_lt (ν : Fin (S.left.count + S.right.count + 1) → ℕ) (hν : ν ≤ p)
          (hne : jointFront S ν ≠ μ) :
          additiveFastDegree (jointFront S ν) < additiveFastDegree μ := by
        have hle := hfront_le ν hν
        have hex : ∃ i, jointFront S ν i < μ i := by
          by_contra hn
          apply hne
          funext i
          apply le_antisymm (hle i)
          by_contra hnot
          exact hn ⟨i, lt_of_not_ge hnot⟩
        unfold additiveFastDegree
        obtain ⟨i, hi⟩ := hex
        exact Finset.sum_lt_sum (fun j hj => hle j) ⟨i, Finset.mem_univ i, hi⟩
      have hfront_charge (ν : Fin (S.left.count + S.right.count + 1) → ℕ) (hν : ν ≤ p) :
          mixedChartRightCharge S (jointFront S ν) < N := by
        exact lt_of_le_of_lt (mixedChartCharge_mono S h (hfront_le ν hν)).2 hBμ
      have hprodTrunc : AnalyticOnNhd ℂ
          (fun x => mixedCoefficientProduct (fun ν => a ν x) (fun ν => b' ν x) p) U := by
        apply analyticOnNhd_mixedCoefficientProduct
        · intro ν hν
          exact hTaylor (jointFront S ν) (jointLast S ν)
        · intro ν hν
          by_cases hνμ : jointFront S ν = μ
          · simpa [b', hνμ] using
              (analyticOnNhd_const : AnalyticOnNhd ℂ
                (fun _ : MixedChartParameter S => (0 : ℂ)) U)
          · have hlt := hfront_lt ν hν hνμ
            have hlt' : additiveFastDegree (jointFront S ν) < d := by
              rw [← hdeg]
              exact hlt
            have hcharge := hfront_charge ν hν
            have hind := ih (additiveFastDegree (jointFront S ν)) hlt'
              (jointFront S ν) (jointLast S ν + 1) rfl hcharge
            have hscale : AnalyticOnNhd ℂ
                (fun _ : MixedChartParameter S => ((jointLast S ν : ℂ) + 1)) U :=
              analyticOnNhd_const
            simpa [b', b, hνμ] using hscale.mul hind
      have hprodEq :
          (fun x : MixedChartParameter S =>
            mixedCoefficientProduct (fun ν => a ν x) (fun ν => b ν x) p) =
          (fun x => mixedCoefficientProduct (fun ν => a ν x) (fun ν => b' ν x) p) := by
        funext x
        apply mixedCoefficientProduct_congr_right
        intro ν hν ha
        have hνle := hfront_le ν hν
        have hνne : jointFront S ν ≠ μ := by
          intro hνμ
          have hc : jointFront S (p - ν) = 0 := by
            ext i
            have hcoord : ν (Fin.castAdd 1 i) = μ i := by
              have hi := congrFun hνμ i
              simpa [jointFront] using hi
            simp [p, jointIndex, jointFront, hcoord]
          have hzero : fastTaylor S x.2.2 (jointFront S (p - ν))
              (jointLast S (p - ν)) = 0 := by
            simp [fastTaylor, fastField, hc]
          have : a (p - ν) x = 0 := by simpa [a] using hzero
          exact ha this
        simp [b', hνne]
      have hprod : AnalyticOnNhd ℂ
          (fun x => mixedCoefficientProduct (fun ν => a ν x) (fun ν => b ν x) p) U := by
        rw [hprodEq]
        exact hprodTrunc
      have hfirst : AnalyticOnNhd ℂ
          (fun x : MixedChartParameter S => -(((m : ℂ) + 1) * fastTaylor S x.2.2 μ (m + 1))) U := by
        have hc : AnalyticOnNhd ℂ
            (fun _ : MixedChartParameter S => ((m : ℂ) + 1)) U := analyticOnNhd_const
        convert (hc.mul (hTaylor μ (m + 1))).neg using 1
      have hnum : AnalyticOnNhd ℂ
          (fun x : MixedChartParameter S =>
            fastInputRhs S x.2.2 (fun κ j => fastInputCoeff S x.1 x.2.2 κ j) μ m) U := by
        have hsum := hfirst.sub hprod
        convert hsum using 1
        funext x
        simp [fastInputRhs, a, b, p]
      have hden : AnalyticOnNhd ℂ
          (fun x : MixedChartParameter S =>
            (mixedChartImbalance S μ : ℂ) - (m : ℂ) * x.1) U := by
        have hfst : AnalyticOnNhd ℂ (fun x : MixedChartParameter S => x.1) U := by
          simpa only [ContinuousLinearMap.coe_fst'] using
            (ContinuousLinearMap.fst ℂ ℂ (ℂ × ComplexSpace S.ordinaryDimension)).analyticOnNhd U
        have hconst : AnalyticOnNhd ℂ
            (fun _ : MixedChartParameter S => (mixedChartImbalance S μ : ℂ)) U :=
          analyticOnNhd_const
        have hmul : AnalyticOnNhd ℂ
            (fun x : MixedChartParameter S => (m : ℂ) * x.1) U := by
          have hmconst : AnalyticOnNhd ℂ
              (fun _ : MixedChartParameter S => (m : ℂ)) U := analyticOnNhd_const
          exact hmconst.mul hfst
        exact hconst.sub hmul
      have hstep : AnalyticOnNhd ℂ
          (fun x : MixedChartParameter S =>
            fastInputStep S x.1 x.2.2
              (fun q => fastInputCoeff S x.1 x.2.2 q.1 q.2) (μ, m)) U := by
        by_cases hg : μ = 0 ∨ (m = 0 ∧ mixedChartImbalance S μ = 0)
        · simpa [fastInputStep, hg] using
            (analyticOnNhd_const : AnalyticOnNhd ℂ
              (fun _ : MixedChartParameter S => (0 : ℂ)) U)
        · have hden_ne (x : MixedChartParameter S) (hx : x ∈ U) :
              (mixedChartImbalance S μ : ℂ) - (m : ℂ) * x.1 ≠ 0 := by
            by_cases hm : m = 0
            · have himb : mixedChartImbalance S μ ≠ 0 := by
                intro he
                exact hg (Or.inr ⟨hm, he⟩)
              simpa [hm] using
                (show (mixedChartImbalance S μ : ℂ) ≠ 0 by exact_mod_cast himb)
            · have hm' : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
              have hxnorm : 0 < ‖x.1‖ := by
                have hpos : 0 < 64 * ((N : ℝ) + 1) := by positivity
                exact lt_trans hpos hx.1
              have hpos : 0 < (m : ℝ) * ‖x.1‖ / 2 := by
                have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm'
                positivity
              have hdiv := fastInput_divisor S h hx hBμ hm'
              have hnorm : 0 < ‖(mixedChartImbalance S μ : ℂ) - (m : ℂ) * x.1‖ :=
                lt_of_lt_of_le hpos hdiv
              exact (norm_pos_iff.mp hnorm)
          have hq := hnum.div hden hden_ne
          simpa [fastInputStep, hg] using hq
      have hfix :
          (fun x : MixedChartParameter S => fastInputCoeff S x.1 x.2.2 μ m) =
          (fun x => fastInputStep S x.1 x.2.2
            (fun q => fastInputCoeff S x.1 x.2.2 q.1 q.2) (μ, m)) := by
        funext x
        exact fastInputCoeff_fix S x.1 x.2.2 μ m
      rw [hfix]
      exact hstep

end Hilbert16.MixedLayers
