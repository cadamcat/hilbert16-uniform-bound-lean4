import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.ChartDomain
noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}

/- Proof sketch. `flagLogVector F B lam = (flagLogStep F B lam)^[m] 0`. Prove by induction on
`d` that every entry of `(flagLogStep F (E.background (f z)) (P.freeLog z))^[d] 0` is complex
analytic at every `z ∈ chartDomain E P f U`: the base is constant; a step is either a free
entry `P.freeLog z l` (analytic by `P.freeLog_analytic` at `z ∈ P.domain`, apply the coordinate
projection) or `∑ j, c * exp (prev j) + E.background (f z) i` (sums, products, `Complex.exp`
and `E.background_analytic` composed with `hf`). Analytic on an open set gives `ContDiffOn ℂ ⊤`,
then restrict scalars to `ℝ`; the domain is open by `P.domain_open`, `hU`, continuity of `f`. -/
/-- The chart logarithms along a path are smooth on the domain of the chart
determination. -/
private theorem chartLogIterate_analyticAt (E : FlagChartExtension C) (P : FreePath F)
    {f : ℂ → ComplexSpace n} {U : Set ℂ} (hf : AnalyticOnNhd ℂ f U)
    (d : ℕ) (i : Fin m) {z : ℂ} (hz : z ∈ chartDomain E P f U) :
    AnalyticAt ℂ
      (fun w => (flagLogStep F (E.background (f w)) (P.freeLog w))^[d] 0 i) z := by
  induction d generalizing i z with
  | zero =>
      simpa using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) z)
  | succ d ih =>
      have hiterate :
          (fun w => (flagLogStep F (E.background (f w)) (P.freeLog w))^[d + 1] 0 i) =
            fun w => flagLogStep F (E.background (f w)) (P.freeLog w)
              ((flagLogStep F (E.background (f w)) (P.freeLog w))^[d] 0) i := by
        funext w
        simp only [Function.iterate_succ_apply']
      rw [hiterate]
      by_cases hfree : i ∈ Set.range F.freeNode
      · have hlam :
            AnalyticAt ℂ (fun w => P.freeLog w (Classical.choose hfree)) z :=
          (analyticAt_pi_iff.mp (P.freeLog_analytic z hz.1)) (Classical.choose hfree)
        simpa [flagLogStep, hfree] using hlam
      · have hprev (j : Fin m) :
            AnalyticAt ℂ
              (fun w => (flagLogStep F (E.background (f w)) (P.freeLog w))^[d] 0 j) z :=
          ih j hz
        have hsum : AnalyticAt ℂ
            (∑ j : Fin m, fun w => (F.coefficient i j : ℂ) *
              Complex.exp (((flagLogStep F (E.background (f w)) (P.freeLog w))^[d] 0) j)) z := by
          apply Finset.univ.analyticAt_sum
          intro j hj
          exact analyticAt_const.mul (analyticAt_cexp.comp (hprev j))
        have hsum' : AnalyticAt ℂ
            (fun w => ∑ j, (F.coefficient i j : ℂ) *
              Complex.exp (((flagLogStep F (E.background (f w)) (P.freeLog w))^[d] 0) j)) z := by
          have hsum_eq :
              (∑ j : Fin m, fun w => (F.coefficient i j : ℂ) *
                Complex.exp (((flagLogStep F (E.background (f w)) (P.freeLog w))^[d] 0) j)) =
                (fun w => ∑ j, (F.coefficient i j : ℂ) *
                  Complex.exp (((flagLogStep F (E.background (f w)) (P.freeLog w))^[d] 0) j)) := by
            funext w
            exact Fintype.sum_apply w _
          rw [← hsum_eq]
          exact hsum
        have hbackground : AnalyticAt ℂ (fun w => E.background (f w) i) z :=
          (E.background_analytic i (f z) hz.2.2).comp (hf z hz.2.1)
        have hdependent : AnalyticAt ℂ
            (fun w => ∑ j, (F.coefficient i j : ℂ) *
              Complex.exp (((flagLogStep F (E.background (f w)) (P.freeLog w))^[d] 0) j) +
                E.background (f w) i) z :=
          hsum'.add hbackground
        simpa [flagLogStep, hfree] using hdependent

theorem chartLogarithm_contDiffOn (E : FlagChartExtension C) (P : FreePath F)
    {f : ℂ → ComplexSpace n} {U : Set ℂ} (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U) (i : Fin m) :
    ContDiffOn ℝ ⊤ (fun z => flagLogVector F (E.background (f z)) (P.freeLog z) i)
      (chartDomain E P f U) := by
  have han : AnalyticOnNhd ℂ
      (fun z => flagLogVector F (E.background (f z)) (P.freeLog z) i)
      (chartDomain E P f U) := by
    intro z hz
    exact chartLogIterate_analyticAt E P hf m i hz
  exact han.contDiffOn_of_completeSpace.restrict_scalars ℝ

end Hilbert16.OneRateLayers.PathSupply
