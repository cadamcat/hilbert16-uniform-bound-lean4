import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastCoefficientData
import Hilbert16.MixedLayers.FastRecipe
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

private theorem fastEndpointOrdinaryProjection_analyticAt (S : MixedSpec)
    (x : MixedCoefficientPoint S) :
    AnalyticAt ℂ (fun y : MixedCoefficientPoint S => (y.2.2.1, y.2.2.2)) x := by
  let L₁ : MixedCoefficientPoint S →L[ℂ]
      (ComplexSpace S.right.count × (ℂ × ComplexSpace S.ordinaryDimension)) :=
    ContinuousLinearMap.snd ℂ _ _
  let L₂ : (ComplexSpace S.right.count × (ℂ × ComplexSpace S.ordinaryDimension)) →L[ℂ]
      (ℂ × ComplexSpace S.ordinaryDimension) :=
    ContinuousLinearMap.snd ℂ _ _
  have h := (L₂.comp L₁).analyticAt x
  convert h using 1 <;> rfl

private theorem fastEndpointFastCoordinate_analyticAt (S : MixedSpec)
    (i : Fin (S.left.count + S.right.count)) (x : MixedCoefficientPoint S) :
    AnalyticAt ℂ (fun y : MixedCoefficientPoint S => Fin.append y.1 y.2.1 i) x := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have h : AnalyticAt ℂ (fun y : MixedCoefficientPoint S => y.1 j) x :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin S.left.count => ℂ) j).comp
        (ContinuousLinearMap.fst ℂ _ _)).analyticAt x
    simpa [Fin.append_left] using h
  · have h : AnalyticAt ℂ (fun y : MixedCoefficientPoint S => y.2.1 j) x :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin S.right.count => ℂ) j).comp
        ((ContinuousLinearMap.fst ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _))).analyticAt x
    simpa [Fin.append_right] using h

/-- Source: `08-mixed.tex:1009–1022,1094–1118,1130–1135,1377–1400`.

The charge test is constant in x. In its active branch rewrite the term as fastMonomial times fastEndpointInfinityCoefficient composed with the continuous linear state/parameter projection. D.analytic composes because box membership gives the ordinary room. Each finite monomial coordinate power is entire. The inactive branch is0.
Constants: exact original terminal summand; no analytic extension of the full h-series is asserted. -/
theorem fastEndpoint_weightedTerm_analytic {S : MixedSpec} {degree ell q : ℕ} {rE rv reta : ℝ}
    (D : FastEndpointCoefficientData S degree ell q rE rv reta) : ∀ tau μ,
    AnalyticOnNhd ℂ (fastEndpointWeightedTerm S degree tau ell q μ)
      (mixedCoefficientBox S rE rv reta) := by
  intro tau μ
  by_cases hcharge : mixedChartLeftCharge S μ.1 + mixedChartRightCharge S μ.2 = tau
  · have hmon : AnalyticOnNhd ℂ
        (fun x : MixedCoefficientPoint S =>
          fastMonomial (Fin.append x.1 x.2.1) (fun i => μ.1 i + μ.2 i))
        (mixedCoefficientBox S rE rv reta) := by
      unfold fastMonomial
      apply Finset.analyticOnNhd_fun_prod Finset.univ
      intro i hi
      have hcoordinate : AnalyticOnNhd ℂ
          (fun x : MixedCoefficientPoint S => Fin.append x.1 x.2.1 i)
          (mixedCoefficientBox S rE rv reta) := by
        intro x hx
        exact fastEndpointFastCoordinate_analyticAt S i x
      exact hcoordinate.pow (μ.1 i + μ.2 i)
    intro x hx
    have hy : (x.2.2.1, x.2.2.2) ∈ fastEndpointOrdinaryRoom S rv reta :=
      ⟨hx.2.2.1, hx.2.2.2⟩
    have hcoeff : AnalyticAt ℂ
        (fun z : MixedCoefficientPoint S =>
          fastEndpointInfinityCoefficient S degree ell q μ (z.2.2.1, z.2.2.2)) x := by
      exact AnalyticAt.comp (g := fastEndpointInfinityCoefficient S degree ell q μ)
        (f := fun z : MixedCoefficientPoint S => (z.2.2.1, z.2.2.2))
        (D.analytic μ (x.2.2.1, x.2.2.2) hy)
        (fastEndpointOrdinaryProjection_analyticAt S x)
    have hterm : AnalyticAt ℂ
        (fun z : MixedCoefficientPoint S =>
          fastMonomial (Fin.append z.1 z.2.1) (fun i => μ.1 i + μ.2 i) *
            fastEndpointInfinityCoefficient S degree ell q μ (z.2.2.1, z.2.2.2)) x :=
      (hmon x hx).mul hcoeff
    have hrewrite : fastEndpointWeightedTerm S degree tau ell q μ =
        (fun z : MixedCoefficientPoint S =>
          fastMonomial (Fin.append z.1 z.2.1) (fun i => μ.1 i + μ.2 i) *
            fastEndpointInfinityCoefficient S degree ell q μ (z.2.2.1, z.2.2.2)) := by
      funext z
      simp [fastEndpointWeightedTerm, hcharge, fastEndpointInfinityCoefficient,
        div_eq_mul_inv, mul_assoc]
    rw [hrewrite]
    exact hterm
  · intro x hx
    have hzero : fastEndpointWeightedTerm S degree tau ell q μ =
        (fun _ : MixedCoefficientPoint S => (0 : ℂ)) := by
      funext z
      simp [fastEndpointWeightedTerm, hcharge]
    rw [hzero]
    exact analyticAt_const

end Hilbert16.MixedLayers
