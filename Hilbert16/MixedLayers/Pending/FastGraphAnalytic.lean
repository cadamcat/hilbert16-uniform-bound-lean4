import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartField
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateComposition
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.Pending.ChargeMonotone
import Hilbert16.MixedLayers.Pending.CompositionAnalytic
import Hilbert16.MixedLayers.Pending.CompositionCongrStrict
import Hilbert16.MixedLayers.Pending.FastGraphDivisor
import Hilbert16.MixedLayers.Pending.FastGraphFix
import Hilbert16.MixedLayers.Pending.FieldTaylorAnalytic
/-!
# Analytic dependence of the output graph
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Strong induction on `additiveFastDegree μ` (for all `μ` with `A μ < N`).
`μ = 0`: `fastGraph S 0 = 0` (`fastGraphCoeff_fix`). Otherwise by `fastGraphCoeff_fix` and
`mixedStateComposition_congr_strict`, `fastGraph S μ x = comp(fastField S x.2.2, φ̃ x) μ /
(imb + x.1)` with `φ̃ x ν = if ν ≤ μ ∧ ν ≠ μ then fastGraph S ν x else 0`. Each such `ν` has
`A ν ≤ A μ < N` (`mixedChartCharge_mono`) and smaller degree, so `φ̃` is analytic (induction
hypothesis). The Taylor rows of `fastField S x.2.2` are analytic in `x` on the room:
`mixedChartField_taylor_analytic` composed with `x ↦ x.2.2` (`‖x.2.2 - center‖ < ρ ≤
S.parameterRadius`), and row `0` is the zero function. So the numerator is analytic by
`analyticOnNhd_mixedStateComposition`; the divisor `x ↦ imb + x.1` is analytic and nonzero
(`fastGraph_divisor`, `‖x.1‖ > 0`); `AnalyticOnNhd.div`. -/
/-- Below the output cutoff the graph coefficients are analytic on the room. -/
theorem fastGraph_analytic (S : MixedSpec) (h : S.damped = true) {N : ℕ} {ρ : ℝ}
    (hρ : ρ ≤ S.parameterRadius) (μ : MixedFastIndex S) (hA : mixedChartLeftCharge S μ < N) :
    AnalyticOnNhd ℂ (fastGraph S μ) (fastBaseDomain S N ρ) := by
  classical
  let U := fastBaseDomain S N ρ
  have hzeroAnalytic : AnalyticOnNhd ℂ (fun _ : MixedChartParameter S => (0 : ℂ)) U := by
    intro x hx
    exact analyticAt_const
  have hdegree_lt {ν μ : MixedFastIndex S} (hνμ : ν ≤ μ) (hne : ν ≠ μ) :
      additiveFastDegree ν < additiveFastDegree μ := by
    have hex : ∃ i, ν i < μ i := by
      by_contra hnot
      push_neg at hnot
      apply hne
      funext i
      exact Nat.le_antisymm (hνμ i) (hnot i)
    unfold additiveFastDegree
    apply Finset.sum_lt_sum
    · intro i hi
      exact hνμ i
    · rcases hex with ⟨i, hi⟩
      exact ⟨i, Finset.mem_univ _, hi⟩
  have aux : ∀ n, ∀ ν : MixedFastIndex S, additiveFastDegree ν = n →
      mixedChartLeftCharge S ν < N →
      AnalyticOnNhd ℂ (fastGraph S ν) U := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro ν hdeg hAν
      by_cases hνzero : ν = 0
      · subst ν
        have hgraphZero : fastGraph S 0 = fun _ : MixedChartParameter S => (0 : ℂ) := by
          funext x
          change fastGraphCoeff S x.1 x.2.2 0 = 0
          rw [fastGraphCoeff_fix]
          simp [fastGraphStep]
        rw [hgraphZero]
        exact hzeroAnalytic
      · let φ : MixedChartParameter S → MixedFastIndex S → ℂ := fun x κ =>
          if κ ≤ ν ∧ κ ≠ ν then fastGraph S κ x else 0
        have hF : ∀ κ, κ ≤ ν → ∀ j,
            AnalyticOnNhd ℂ
              (fun x => iteratedDeriv j (fastField S x.2.2 κ) 0) U := by
          intro κ hκ j
          by_cases hκzero : κ = 0
          · simpa [fastField, hκzero] using hzeroAnalytic
          · have hmap : Set.MapsTo (fun x : MixedChartParameter S => x.2.2) U
                {η | ‖η - complexify S.parameterCenter‖ < S.parameterRadius} := by
              intro x hx
              exact lt_of_lt_of_le hx.2.2.2 hρ
            intro x hx
            have hη : AnalyticAt ℂ
                (fun η : ComplexSpace S.ordinaryDimension =>
                  iteratedDeriv j (mixedChartField S η κ) 0) x.2.2 :=
              mixedChartField_taylor_analytic S h κ j x.2.2 (hmap hx)
            have hproj₁ : AnalyticAt ℂ (fun y : MixedChartParameter S => y.2) x :=
              analyticAt_snd
            have hproj₂ : AnalyticAt ℂ
                (fun y : ℂ × ComplexSpace S.ordinaryDimension => y.2) x.2 :=
              analyticAt_snd
            have hη' : AnalyticAt ℂ
                (fun z : ℂ × ComplexSpace S.ordinaryDimension =>
                  iteratedDeriv j (mixedChartField S z.2 κ) 0) x.2 := by
              have heq : (fun z : ℂ × ComplexSpace S.ordinaryDimension =>
                  iteratedDeriv j (mixedChartField S z.2 κ) 0) =
                  (fun η : ComplexSpace S.ordinaryDimension =>
                    iteratedDeriv j (mixedChartField S η κ) 0) ∘
                      (fun z : ℂ × ComplexSpace S.ordinaryDimension => z.2) := by
                funext z
                rfl
              rw [heq]
              exact hη.comp hproj₂
            have hη'' : AnalyticAt ℂ
                (fun y : MixedChartParameter S =>
                  iteratedDeriv j (mixedChartField S y.2.2 κ) 0) x := by
              have heq : (fun y : MixedChartParameter S =>
                  iteratedDeriv j (mixedChartField S y.2.2 κ) 0) =
                  (fun z : ℂ × ComplexSpace S.ordinaryDimension =>
                    iteratedDeriv j (mixedChartField S z.2 κ) 0) ∘
                      (fun y : MixedChartParameter S => y.2) := by
                funext y
                rfl
              rw [heq]
              exact hη'.comp hproj₁
            simpa [Function.comp_apply, fastField, hκzero] using
              hη''
        have hφ : ∀ κ, κ ≤ ν → AnalyticOnNhd ℂ (fun x => φ x κ) U := by
          intro κ hκν
          by_cases hκνeq : κ = ν
          · simpa [φ, hκνeq] using hzeroAnalytic
          · have hκdegree : additiveFastDegree κ < n := by
              exact (hdegree_lt hκν hκνeq).trans_eq hdeg
            have hκcharge : mixedChartLeftCharge S κ < N := by
              exact lt_of_le_of_lt (mixedChartCharge_mono S h hκν).1 hAν
            have hκanalytic := ih (additiveFastDegree κ) hκdegree κ rfl hκcharge
            simpa [φ, hκν, hκνeq] using hκanalytic
        have hnum : AnalyticOnNhd ℂ
            (fun x => mixedStateComposition S (fun κ => fastField S x.2.2 κ) (φ x) ν) U :=
          analyticOnNhd_mixedStateComposition S hF hφ
        have hcongr (x : MixedChartParameter S) :
            mixedStateComposition S (fastField S x.2.2) (φ x) ν =
              mixedStateComposition S (fastField S x.2.2) (fun κ => fastGraph S κ x) ν := by
          apply mixedStateComposition_congr_strict S
          · intro j
            simp [fastField]
          · intro κ hκν hκνeq
            simp [φ, hκν, hκνeq]
        have hden : AnalyticOnNhd ℂ
            (fun x : MixedChartParameter S => (mixedChartImbalance S ν : ℂ) + x.1) U := by
          intro x hx
          exact analyticAt_const.add analyticAt_fst
        have hden_ne : ∀ x ∈ U, (mixedChartImbalance S ν : ℂ) + x.1 ≠ 0 := by
          intro x hx hz
          have hbound := fastGraph_divisor S h hx hAν
          have hxnorm : 0 < ‖x.1‖ := lt_trans (by positivity) hx.1
          have hpos : 0 < ‖x.1‖ / 2 := by positivity
          have hz' : (mixedChartImbalance S ν : ℂ) + x.1 = 0 := hz
          have hle : ‖x.1‖ / 2 ≤ 0 := by simpa [hz'] using hbound
          linarith
        have hformula : fastGraph S ν = fun x =>
            mixedStateComposition S (fun κ => fastField S x.2.2 κ) (φ x) ν /
              ((mixedChartImbalance S ν : ℂ) + x.1) := by
          funext x
          change fastGraphCoeff S x.1 x.2.2 ν = _
          rw [fastGraphCoeff_fix]
          simp only [fastGraphStep, if_neg hνzero]
          have hcomp : mixedStateComposition S (fastField S x.2.2)
              (fastGraphCoeff S x.1 x.2.2) ν =
              mixedStateComposition S (fastField S x.2.2) (φ x) ν := by
            simpa only [fastGraph] using (hcongr x).symm
          rw [hcomp]
        rw [hformula]
        exact AnalyticOnNhd.div hnum hden hden_ne
  exact aux (additiveFastDegree μ) μ rfl hA

end Hilbert16.MixedLayers
