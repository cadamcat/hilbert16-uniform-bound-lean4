import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastCoefficientData
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.OneRateLayers.EndpointTransformBasics
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:1009–1022,1094–1118,1130–1135,1377–1400`.

If the charge test is active, bound every fast coordinate of Fin.append(x.1,x.2.1) by rE from the two sup-norm bounds. The public norm_fastMonomial_le_radius gives rE^(degree(mu_out)+degree(mu_in)); Finset.sum_add_distrib identifies the degree. Multiply by D.bounded and normalize mul/div association. In the inactive branch use D.nonnegative.
Constants: weighted majorant independent of tau; radii are the displayed fixed coefficient radii. -/
theorem fastEndpoint_weightedTerm_bound {S : MixedSpec} {degree ell q : ℕ} {rE rv reta : ℝ}
    (D : FastEndpointCoefficientData S degree ell q rE rv reta) : ∀ tau μ x,
    x ∈ mixedCoefficientBox S rE rv reta →
    ‖fastEndpointWeightedTerm S degree tau ell q μ x‖ ≤
      D.majorant μ * rE ^ (additiveFastDegree μ.1 + additiveFastDegree μ.2) := by
  intro tau μ x hx
  by_cases hcharge : mixedChartLeftCharge S μ.1 + mixedChartRightCharge S μ.2 = tau
  · have hy : (x.2.2.1, x.2.2.2) ∈ fastEndpointOrdinaryRoom S rv reta :=
      ⟨hx.2.2.1, hx.2.2.2⟩
    have hcoord : ∀ i, ‖Fin.append x.1 x.2.1 i‖ ≤ rE := by
      intro i
      refine Fin.addCases ?_ ?_ i
      · intro i
        simpa only [Fin.append_left] using (norm_le_pi_norm x.1 i).trans hx.1.le
      · intro i
        simpa only [Fin.append_right] using (norm_le_pi_norm x.2.1 i).trans hx.2.1.le
    have hdegree :
        additiveFastDegree (fun i => μ.1 i + μ.2 i) =
          additiveFastDegree μ.1 + additiveFastDegree μ.2 := by
      simp [additiveFastDegree, Finset.sum_add_distrib]
    have hmonomial :
        ‖fastMonomial (Fin.append x.1 x.2.1) (fun i => μ.1 i + μ.2 i)‖ ≤
          rE ^ (additiveFastDegree μ.1 + additiveFastDegree μ.2) := by
      calc
        _ ≤ rE ^ additiveFastDegree (fun i => μ.1 i + μ.2 i) :=
          Hilbert16.OneRateLayers.EndpointBasics.norm_fastMonomial_le_radius
            (Fin.append x.1 x.2.1) (fun i => μ.1 i + μ.2 i) (A := rE) hcoord
        _ = _ := by rw [hdegree]
    have hcoefficient :
        ‖fastEndpointInfinityCoefficient S degree ell q μ
          (x.2.2.1, x.2.2.2)‖ ≤ D.majorant μ := D.bounded μ _ hy
    have hrewrite : fastEndpointWeightedTerm S degree tau ell q μ x =
        fastMonomial (Fin.append x.1 x.2.1) (fun i => μ.1 i + μ.2 i) *
          fastEndpointInfinityCoefficient S degree ell q μ (x.2.2.1, x.2.2.2) := by
      simp [fastEndpointWeightedTerm, hcharge, fastEndpointInfinityCoefficient,
        div_eq_mul_inv, mul_assoc]
    rw [hrewrite, norm_mul]
    calc
      ‖fastMonomial (Fin.append x.1 x.2.1) (fun i => μ.1 i + μ.2 i)‖ *
          ‖fastEndpointInfinityCoefficient S degree ell q μ (x.2.2.1, x.2.2.2)‖ ≤
        rE ^ (additiveFastDegree μ.1 + additiveFastDegree μ.2) * D.majorant μ :=
          mul_le_mul hmonomial hcoefficient
            (norm_nonneg _)
            (pow_nonneg D.amplitude_positive.le _)
      _ = D.majorant μ * rE ^ (additiveFastDegree μ.1 + additiveFastDegree μ.2) :=
        mul_comm _ _
  · have hnonneg :
        0 ≤ D.majorant μ * rE ^ (additiveFastDegree μ.1 + additiveFastDegree μ.2) :=
      mul_nonneg (D.nonnegative μ) (pow_nonneg D.amplitude_positive.le _)
    simpa [fastEndpointWeightedTerm, hcharge] using hnonneg

end Hilbert16.MixedLayers
