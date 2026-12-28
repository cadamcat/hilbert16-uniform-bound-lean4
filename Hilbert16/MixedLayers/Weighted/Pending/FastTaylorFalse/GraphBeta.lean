import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChart
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartDomain
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastValueAnalytic
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.Pending.FastTsumAnalytic
noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- A monomial in a complex vector is bounded by the power of a common bound on its coordinates. -/
private theorem graphBeta_norm_fastMonomial_le {d : ℕ} (μ : Fin d → ℕ) {R : ℝ} (z : ComplexSpace d)
    (hR : 0 ≤ R) (hz : ‖z‖ ≤ R) :
    ‖fastMonomial z μ‖ ≤ R ^ additiveFastDegree μ := by
  unfold fastMonomial additiveFastDegree
  have hcoord : ∀ i : Fin d, ‖z i‖ ≤ R := (pi_norm_le_iff_of_nonneg hR).mp hz
  calc
    ‖∏ i, z i ^ μ i‖ ≤ ∏ i, ‖z i ^ μ i‖ := Finset.norm_prod_le _ _
    _ = ∏ i, ‖z i‖ ^ μ i := by simp
    _ ≤ ∏ i, R ^ μ i := by
      refine Finset.prod_le_prod₀ (fun i _ => pow_nonneg (norm_nonneg _) _) ?_
      intro i _
      exact pow_le_pow_left₀ (norm_nonneg _) (hcoord i) _
    _ = R ^ ∑ i, μ i := by rw [Finset.prod_pow_eq_pow_sum]

/-- A monomial in a holomorphic family of complex vectors is holomorphic in the parameter. -/
private theorem graphBeta_fastMonomial_analytic {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {V : Set E} {amp : E → ComplexSpace d}
    (hamp : ∀ i, AnalyticOnNhd ℂ (fun q => amp q i) V) (μ : Fin d → ℕ) :
    AnalyticOnNhd ℂ (fun q => fastMonomial (amp q) μ) V := by
  unfold fastMonomial
  exact Finset.analyticOnNhd_fun_prod Finset.univ (fun i _ => (hamp i).pow (μ i))

/-- A term `a · monomial · D^k` with `‖a‖ ≤ M`, coordinates of norm at most `R`, and `‖D‖ ≤ 1` is
bounded by `M · R^degree`. -/
private theorem graphBeta_term_norm_le {d : ℕ} (μ : Fin d → ℕ) (a : ℂ) (z : ComplexSpace d)
    (D : ℂ) (k : ℕ) {M R : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R) (ha : ‖a‖ ≤ M) (hz : ‖z‖ ≤ R)
    (hD : ‖D‖ ≤ 1) :
    ‖a * fastMonomial z μ * D ^ k‖ ≤ M * R ^ additiveFastDegree μ := by
  have hmon := graphBeta_norm_fastMonomial_le μ z hR hz
  have hpow : ‖D ^ k‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hD
  rw [norm_mul, norm_mul]
  calc
    ‖a‖ * ‖fastMonomial z μ‖ * ‖D ^ k‖ ≤ M * R ^ additiveFastDegree μ * 1 :=
      mul_le_mul (mul_le_mul ha hmon (norm_nonneg _) hM) hpow (norm_nonneg _)
        (mul_nonneg hM (pow_nonneg hR _))
    _ = M * R ^ additiveFastDegree μ := mul_one _

/-- Graph and balanced-quotient series have bin-independent bounds. Each monomial has norm at most
`(Φ.amplitude/2)^degree`, and every nonnegative damping power has norm at most one. Dominate graph
terms by `χ.graphMajorant μ * (4*Φ.amplitude)^degree` and quotient terms by the analogous beta
majorant. These are summable, and `graph_small` and `beta_small` give the two bounds. Terms are
analytic by composition, multiplication and natural powers; the normal convergence theorem
`analyticOnNhd_tsum_of_summable_bound` gives analyticity. Infer nonnegativity of beta majorants
from `beta_bound` at any point of the nonempty domain.
Source: `08-mixed.tex:791–815,1007–1017`. -/
theorem fastTaylorFalse_graph_beta {S : MixedSpec} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
    (Φ : MixedFastChartLibrary S) (N M : ℕ) (hN : 1 ≤ N) (hM : 1 ≤ M)
    {U : Set E} (hU : IsOpen U) (hne : U.Nonempty)
    (c : E → ℂ) (η : E → ComplexSpace S.ordinaryDimension)
    (amp : E → ComplexSpace (S.left.count + S.right.count)) (Dv : E → ℂ)
    (hc : AnalyticOnNhd ℂ c U) (hη : AnalyticOnNhd ℂ η U)
    (ha : ∀ i, AnalyticOnNhd ℂ (fun q => amp q i) U)
    (hD : AnalyticOnNhd ℂ Dv U)
    (hamp : ∀ q ∈ U, ‖amp q‖ ≤ Φ.amplitude / 2)
    (hDv : ∀ q ∈ U, ‖Dv q‖ ≤ 1)
    (hdom : ∀ q ∈ U, (c q, (0 : ℂ), η q) ∈
      mixedFastChartDomain S N M (4 * Φ.parameterRadius)) :
    let χ := Φ.chart N M hN hM
    (AnalyticOnNhd ℂ (fun q => fastLayerEval S false
      (fun μ => χ.graph μ (c q, 0, η q)) (amp q) (Dv q)) U ∧
      ∀ q ∈ U, ‖fastLayerEval S false
        (fun μ => χ.graph μ (c q, 0, η q)) (amp q) (Dv q)‖ ≤ Φ.stateRadius / 16) ∧
    (AnalyticOnNhd ℂ (fun q => fastBetaQuotient S
      (fun μ => χ.beta μ (c q, 0, η q)) (amp q) (Dv q)) U ∧
      ∀ q ∈ U, ‖fastBetaQuotient S
        (fun μ => χ.beta μ (c q, 0, η q)) (amp q) (Dv q)‖ ≤ 1 / 4) := by
  intro χ
  obtain ⟨q₀, hq₀⟩ := hne
  have hx_ana : AnalyticOnNhd ℂ (fun q => (c q, (0 : ℂ), η q)) U :=
    hc.prod (analyticOnNhd_const.prod hη)
  have hx_maps : Set.MapsTo (fun q => (c q, (0 : ℂ), η q)) U
      (mixedFastChartDomain S N M (4 * Φ.parameterRadius)) := by
    intro q hq
    exact hdom q hq
  have hβ_nonneg : ∀ μ, 0 ≤ χ.betaMajorant μ := fun μ =>
    (norm_nonneg _).trans (χ.beta_bound μ _ (hx_maps hq₀))
  have hamp_le : ∀ q ∈ U, ‖amp q‖ ≤ 4 * Φ.amplitude := fun q hq =>
    (hamp q hq).trans (by linarith [Φ.amplitude_positive])
  have hR : (0 : ℝ) ≤ 4 * Φ.amplitude := by linarith [Φ.amplitude_positive]
  have hgraph_term : ∀ μ : MixedFastIndex S, AnalyticOnNhd ℂ (fun q =>
      χ.graph μ (c q, 0, η q) * fastMonomial (amp q) μ * Dv q ^ fastDampingSteps S false μ) U :=
    fun μ => ((((χ.graph_analytic μ).comp hx_ana hx_maps).mul
      (graphBeta_fastMonomial_analytic ha μ)).mul (hD.pow _))
  have hbeta_term : ∀ μ : MixedFastIndex S, AnalyticOnNhd ℂ (fun q =>
      χ.beta μ (c q, 0, η q) * fastMonomial (amp q) μ * Dv q ^ (fastDampingSteps S false μ - 1)) U :=
    fun μ => ((((χ.beta_analytic μ).comp hx_ana hx_maps).mul
      (graphBeta_fastMonomial_analytic ha μ)).mul (hD.pow _))
  have hgraph_bound : ∀ μ : MixedFastIndex S, ∀ q ∈ U,
      ‖χ.graph μ (c q, 0, η q) * fastMonomial (amp q) μ * Dv q ^ fastDampingSteps S false μ‖ ≤
        χ.graphMajorant μ * (4 * Φ.amplitude) ^ additiveFastDegree μ := fun μ q hq =>
    graphBeta_term_norm_le μ _ (amp q) (Dv q) _ (χ.majorants_nonnegative μ).1 hR
      (χ.graph_bound μ _ (hx_maps hq)) (hamp_le q hq) (hDv q hq)
  have hbeta_bound : ∀ μ : MixedFastIndex S, ∀ q ∈ U,
      ‖χ.beta μ (c q, 0, η q) * fastMonomial (amp q) μ *
          Dv q ^ (fastDampingSteps S false μ - 1)‖ ≤
        χ.betaMajorant μ * (4 * Φ.amplitude) ^ additiveFastDegree μ := fun μ q hq =>
    graphBeta_term_norm_le μ _ (amp q) (Dv q) _ (hβ_nonneg μ) hR
      (χ.beta_bound μ _ (hx_maps hq)) (hamp_le q hq) (hDv q hq)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · unfold fastLayerEval
    exact analyticOnNhd_tsum_of_summable_bound hU hgraph_term χ.graph_summable hgraph_bound
  · intro q hq
    unfold fastLayerEval
    exact le_of_lt ((tsum_of_norm_bounded χ.graph_summable.hasSum
      (fun μ => hgraph_bound μ q hq)).trans_lt χ.graph_small)
  · unfold fastBetaQuotient
    exact analyticOnNhd_tsum_of_summable_bound hU hbeta_term χ.beta_summable hbeta_bound
  · intro q hq
    unfold fastBetaQuotient
    exact le_of_lt ((tsum_of_norm_bounded χ.beta_summable.hasSum
      (fun μ => hbeta_bound μ q hq)).trans_lt χ.beta_small)

end Hilbert16.MixedLayers
