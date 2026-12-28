import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartField
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleFree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChart
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartDomain
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateComposition
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartBuild
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.Pending.CompositionCongrStrict
import Hilbert16.MixedLayers.Pending.FastGraphDivisor
import Hilbert16.MixedLayers.Pending.FastGraphEquation
import Hilbert16.MixedLayers.Pending.FieldRowVanish
/-!
# The output graph of a fast chart library is the universal graph

On the chart domain of a cutoff pair, the graph coefficients of any compatible fast chart library are the
truncations of the universal output graph: the graph equation is triangular in the total degree, its divisor
`Δ + c` does not vanish there, and both arrays vanish above the output cutoff.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : MixedSpec}

/-- A fast index strictly below another one has strictly smaller total degree. -/
private theorem universalGraph_degree_lt_of_le_ne {ν μ : MixedFastIndex S}
    (hνμ : ν ≤ μ) (hne : ν ≠ μ) : additiveFastDegree ν < additiveFastDegree μ := by
  unfold additiveFastDegree
  apply Finset.sum_lt_sum
  · intro i _
    exact hνμ i
  · have hcoord : ∃ i, ν i < μ i := by
      by_contra hn
      apply hne
      funext i
      exact le_antisymm (hνμ i) (le_of_not_gt (fun hlt => hn ⟨i, hlt⟩))
    obtain ⟨i, hi⟩ := hcoord
    exact ⟨i, Finset.mem_univ i, hi⟩

/- Proof outline. Induct on the total fast degree of the index. Above the output cutoff both graphs vanish.
Below it, the chart's graph equation and the universal graph equation (`fastGraph_equation`) have the same
right-hand side once the lower coefficients agree by the induction hypothesis. The fast-constant row of the
field vanishes on the room (`mixedChartField_zero_row`). The divisor `Δ μ + x.1` is nonzero because
`fastGraph_divisor` bounds its norm below by `‖x.1‖ / 2 > 0`, so the equal products cancel. -/
/-- On the chart domain of a cutoff pair, the output graph of a fast chart library is the output-truncated
universal graph. Source: `08-mixed.tex:770–815,1391–1400`. -/
theorem mixedFastChart_graph_eq_leftTrunc (h : S.damped = true) (Φ : MixedFastChartLibrary S)
    {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (x : MixedChartParameter S)
    (hx : x ∈ mixedFastChartDomain S N M (4 * Φ.parameterRadius)) (μ : MixedFastIndex S) :
    (Φ.chart N M hN hM).graph μ x = leftTrunc S N (fastGraph S) μ x := by
  have hρ : 4 * Φ.parameterRadius ≤ S.parameterRadius := by
    have h16 := Φ.parameter_inside
    have hp := Φ.parameter_positive
    linarith
  have hxbase : x ∈ fastBaseDomain S N (4 * Φ.parameterRadius) :=
    mixedFastChartDomain_subset_base S N M _ hx
  have hclaim : ∀ r (μ : MixedFastIndex S), additiveFastDegree μ = r →
      (Φ.chart N M hN hM).graph μ x = leftTrunc S N (fastGraph S) μ x := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro μ hr
      by_cases hA : mixedChartLeftCharge S μ < N
      · have heqU := fastGraph_equation S h hρ μ x hxbase hA
        have heqC := (Φ.chart N M hN hM).graph_equation μ x hx hA
        have hη : ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius :=
          lt_of_lt_of_le hxbase.2.2.2 hρ
        have hcomp : mixedStateComposition S (mixedChartField S x.2.2)
            (fun ν => (Φ.chart N M hN hM).graph ν x) μ =
            mixedStateComposition S (mixedChartField S x.2.2)
              (fun ν => leftTrunc S N (fastGraph S) ν x) μ := by
          apply mixedStateComposition_congr_strict
          · intro j
            exact mixedChartField_zero_row S h hη j
          · intro ν hνμ hne
            have hlt : additiveFastDegree ν < r := by
              simpa [hr] using universalGraph_degree_lt_of_le_ne hνμ hne
            exact ih (additiveFastDegree ν) hlt ν rfl
        have hdiv : (mixedChartImbalance S μ : ℂ) + x.1 ≠ 0 := by
          have hxnorm : 0 < ‖x.1‖ := lt_trans (by positivity) hx.1
          have hhalf : 0 < ‖x.1‖ / 2 := div_pos hxnorm (by norm_num)
          have hnorm : 0 < ‖(mixedChartImbalance S μ : ℂ) + x.1‖ :=
            lt_of_lt_of_le hhalf (fastGraph_divisor S h hxbase hA)
          exact norm_pos_iff.mp hnorm
        have hmul : ((mixedChartImbalance S μ : ℂ) + x.1) * (Φ.chart N M hN hM).graph μ x =
            ((mixedChartImbalance S μ : ℂ) + x.1) * leftTrunc S N (fastGraph S) μ x := by
          rw [heqC, heqU, hcomp]
        exact mul_left_cancel₀ hdiv hmul
      · have h0c : (Φ.chart N M hN hM).graph μ x = 0 :=
          (Φ.chart N M hN hM).graph_support μ x hA
        have h0u : leftTrunc S N (fastGraph S) μ x = 0 := by
          simp [leftTrunc, hA]
        rw [h0c, h0u]
  exact hclaim _ μ rfl

end Hilbert16.MixedLayers
