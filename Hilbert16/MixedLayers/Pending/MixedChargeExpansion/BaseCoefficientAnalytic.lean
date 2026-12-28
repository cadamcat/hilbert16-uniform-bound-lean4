import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.ContourPieces
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.ClusterAnalytic
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.JetCoefficientAnalytic
import Hilbert16.MixedLayers.Pending.MixedCoefficientBoxOpen
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.TerminalRecipe
/-! # Joint analyticity of comparable recipe coefficients -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedChargeExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private def cmpStateProj (S : MixedSpec) : MixedCoefficientPoint S →L[ℂ] ℂ :=
  (ContinuousLinearMap.fst ℂ ℂ (ComplexSpace S.ordinaryDimension)).comp
    ((ContinuousLinearMap.snd ℂ (ComplexSpace S.right.count)
        (ℂ × ComplexSpace S.ordinaryDimension)).comp
      (ContinuousLinearMap.snd ℂ (ComplexSpace S.left.count)
        (ComplexSpace S.right.count × (ℂ × ComplexSpace S.ordinaryDimension))))

private lemma cmpStateProj_apply (S : MixedSpec) (x : MixedCoefficientPoint S) :
    cmpStateProj S x = x.2.2.1 := by
  rcases x with ⟨_e, _d, _z, _η⟩
  simp [cmpStateProj, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd']

/-- The state coordinate of a coefficient point and the two clock remainders. -/
private def cmpStateCLM (S : MixedSpec) : MixedCoefficientPoint S × ℂ × ℂ →L[ℂ] ℂ :=
  (cmpStateProj S).comp (ContinuousLinearMap.fst ℂ (MixedCoefficientPoint S) (ℂ × ℂ))

private lemma cmpStateCLM_apply (S : MixedSpec) (z : MixedCoefficientPoint S × ℂ × ℂ) :
    cmpStateCLM S z = z.1.2.2.1 := by
  rcases z with ⟨x, _oL, _oW⟩
  simp [cmpStateCLM, cmpStateProj_apply, ContinuousLinearMap.comp_apply]

private def cmpDetuneCLM (S : MixedSpec) (c₀ : ℝ) :
    MixedCoefficientPoint S × ℂ × ℂ →L[ℂ] MixedCoefficientPoint S × ℂ :=
  (ContinuousLinearMap.fst ℂ (MixedCoefficientPoint S) (ℂ × ℂ)).prod
    (((ContinuousLinearMap.snd ℂ ℂ ℂ).comp
        (ContinuousLinearMap.snd ℂ (MixedCoefficientPoint S) (ℂ × ℂ))) -
      (c₀ : ℂ) • ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp
        (ContinuousLinearMap.snd ℂ (MixedCoefficientPoint S) (ℂ × ℂ))))

private lemma cmpDetuneCLM_apply (S : MixedSpec) (c₀ : ℝ)
    (z : MixedCoefficientPoint S × ℂ × ℂ) :
    cmpDetuneCLM S c₀ z = (z.1, z.2.2 - (c₀ : ℂ) * z.2.1) := by
  rcases z with ⟨_x, _oL, _oW⟩
  simp [cmpDetuneCLM, ContinuousLinearMap.prod_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]

theorem base_coefficient_analytic {S : MixedSpec} [Countable (OrderedMixedTree S)]
    (G : MixedTreeCoefficients S) (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j) :
    ∀ p, AnalyticOnNhd ℂ
      (fun z : MixedCoefficientPoint S × ℂ × ℂ =>
        (mixedComparableComplexRecipe S c₀).coefficient p z.1 z.2.1 z.2.2)
      (coefficientBox4 G ×ˢ univ) := by
  classical
  intro p
  by_cases h : ∃ i, mixedComparableNumbering S c₀ i = p
  · match hidx : h.choose with
    | none =>
      have hfun : (fun z : MixedCoefficientPoint S × ℂ × ℂ =>
          (mixedComparableComplexRecipe S c₀).coefficient p z.1 z.2.1 z.2.2) =
          fun z => z.1.2.2.1 := by
        funext z
        simp [mixedComparableComplexRecipe, dif_pos h, hidx]
      rw [hfun]
      refine (cmpStateCLM S).analyticOnNhd _ |>.congr
        ((isOpen_mixedCoefficientBox S _ _ _).prod isOpen_univ) ?_
      intro z _
      rw [cmpStateCLM_apply]
    | some ⟨ν, a, q⟩ =>
      have hfun : (fun z : MixedCoefficientPoint S × ℂ × ℂ =>
          (mixedComparableComplexRecipe S c₀).coefficient p z.1 z.2.1 z.2.2) =
          fun z => mixedTreeClusterSum c₀ (ν : ℝ) a q z.1 (z.2.2 - (c₀ : ℂ) * z.2.1) := by
        funext z
        simp [mixedComparableComplexRecipe, dif_pos h, hidx]
      rw [hfun]
      have hν0 : 0 ≤ (ν : ℝ) := by
        obtain ⟨T, hT⟩ := ν.property
        exact mixedMainCharge_nonneg hrates hc₀.le T hT
      have hcl := cluster_sum_analytic G c₀ hc₀ hrates hfast (ν : ℝ) hν0 a q
      have hdet : AnalyticOnNhd ℂ
          (fun z : MixedCoefficientPoint S × ℂ × ℂ => (z.1, z.2.2 - (c₀ : ℂ) * z.2.1))
          (coefficientBox4 G ×ˢ univ) := by
        refine (cmpDetuneCLM S c₀).analyticOnNhd _ |>.congr
          ((isOpen_mixedCoefficientBox S _ _ _).prod isOpen_univ) ?_
        intro z _
        rw [cmpDetuneCLM_apply]
      have hcomp := hcl.comp hdet (fun z hz => ⟨hz.1, Set.mem_univ _⟩)
      simpa only [Function.comp_def] using hcomp
  · have hfun : (fun z : MixedCoefficientPoint S × ℂ × ℂ =>
        (mixedComparableComplexRecipe S c₀).coefficient p z.1 z.2.1 z.2.2) = fun _ => 0 := by
      funext z
      simp [mixedComparableComplexRecipe, h]
    rw [hfun]
    exact analyticOnNhd_const

theorem comparable_jet_coefficient_analytic {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (G : MixedTreeCoefficients S) (C : MixedCertificate K S) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j) (word : List (Fin a)) :
    ∀ p, AnalyticOnNhd ℂ
      (fun z : MixedCoefficientPoint S × ℂ × ℂ =>
        (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).coefficient p
          z.1 z.2.1 z.2.2) (coefficientBox4 G ×ˢ univ) :=
  jet_coefficient_analytic C _ _ ((isOpen_mixedCoefficientBox S _ _ _).prod isOpen_univ)
    (base_coefficient_analytic G c₀ hc₀ hrates hfast) word

end Hilbert16.MixedLayers.MixedChargeExpansion
