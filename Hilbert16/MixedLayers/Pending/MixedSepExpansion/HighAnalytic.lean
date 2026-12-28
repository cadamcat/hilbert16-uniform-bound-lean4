import Mathlib.Analysis.Analytic.Constructions
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterCalculus
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterContribution
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterDomain
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedExactCosts
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.ExponentialConvolution
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Weight
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.ContourRadius
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.HighRemainder
/-! # Analyticity of grouped high-contour tree terms through collisions -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem lowTreeContour_analytic {S : MixedSpec} (Q : MixedClusterCalculus)
    (T : OrderedMixedTree S) (c₀ N : ℝ) (U : Set (ℂ × ℂ)) (hU : IsOpen U)
    (hdom : ∀ ν ∈ (mixedMainCharges T.cost c₀).filter (· < N), ∀ p ∈ U,
      (p.1, p.2 - (c₀ : ℂ) * p.1) ∈ mixedClusterDomain T.cost c₀ ν
        (1 + ∑ j ∈ mixedCollisionCluster T.cost c₀ ν,
          ‖((T.cost j).2 : ℂ)‖ * ‖p.2 - (c₀ : ℂ) * p.1‖)) :
    AnalyticOnNhd ℂ (lowTreeContour T c₀ N) U := by
  classical
  unfold lowTreeContour
  apply Finset.analyticOnNhd_fun_sum
  intro ν hν
  apply variable_radius_analytic_comp Q T.cost c₀ ν (Finset.mem_filter.mp hν).1
    (fun p : ℂ × ℂ => (p.1, p.2 - (c₀ : ℂ) * p.1))
    (fun p => 1 + ∑ j ∈ mixedCollisionCluster T.cost c₀ ν,
      ‖((T.cost j).2 : ℂ)‖ * ‖p.2 - (c₀ : ℂ) * p.1‖) U hU
  · intro p hp
    have hf : AnalyticAt ℂ (fun p : ℂ × ℂ => p.1) p := analyticAt_fst
    have hs : AnalyticAt ℂ (fun p : ℂ × ℂ => p.2) p := analyticAt_snd
    have hk : AnalyticAt ℂ (fun _ : ℂ × ℂ => (c₀ : ℂ)) p := analyticAt_const
    simpa only [Pi.mul_apply, Pi.sub_apply] using! hf.prod (hs.sub (hk.mul hf))
  · exact hdom ν hν

theorem treeConvolution_analytic {S : MixedSpec} (Q : MixedClusterCalculus)
    (T : OrderedMixedTree S) (U : Set (ℂ × ℂ)) (hL : ∀ p ∈ U, p.1 ≠ 0) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ =>
      exponentialConvolution (List.ofFn (mixedExactCosts T.cost p.1 p.2)) p.1) U := by
  intro p hp
  have hc : AnalyticAt ℂ (fun p : ℂ × ℂ => (mixedExactCosts T.cost p.1 p.2, p.1)) p := by
    have hf : AnalyticAt ℂ (fun p : ℂ × ℂ => p.1) p := analyticAt_fst
    have hs : AnalyticAt ℂ (fun p : ℂ × ℂ => p.2) p := analyticAt_snd
    have hr : AnalyticAt ℂ (fun p : ℂ × ℂ => p.2 / p.1) p := by
      simpa only [Pi.div_apply] using! hs.div hf (hL p hp)
    have hv : AnalyticAt ℂ (fun p : ℂ × ℂ => mixedExactCosts T.cost p.1 p.2) p := by
      unfold mixedExactCosts
      apply AnalyticAt.pi
      intro j
      have ha : AnalyticAt ℂ (fun _ : ℂ × ℂ => ((T.cost j).1 : ℂ)) p := analyticAt_const
      have hb : AnalyticAt ℂ (fun _ : ℂ × ℂ => ((T.cost j).2 : ℂ)) p := analyticAt_const
      simpa only [Pi.mul_apply] using! ha.add (hr.mul hb)
    exact hv.prod hf
  exact (Q.entire T.eventCount _ (Set.mem_univ _)).comp hc

theorem highTreeTerm_analytic {S : MixedSpec} (G : MixedTreeCoefficients S)
    (Q : MixedClusterCalculus) (T : OrderedMixedTree S) (c₀ N : ℝ)
    (U : Set (ℂ × ℂ)) (hU : IsOpen U) (hL : ∀ p ∈ U, p.1 ≠ 0)
    (hdom : ∀ ν ∈ (mixedMainCharges T.cost c₀).filter (· < N), ∀ p ∈ U,
      (p.1, p.2 - (c₀ : ℂ) * p.1) ∈ mixedClusterDomain T.cost c₀ ν
        (1 + ∑ j ∈ mixedCollisionCluster T.cost c₀ ν,
          ‖((T.cost j).2 : ℂ)‖ * ‖p.2 - (c₀ : ℂ) * p.1‖)) :
    AnalyticOnNhd ℂ (fun q : (ℂ × ℂ) × MixedCoefficientPoint S => highTreeTerm T c₀ N q.1 q.2)
      (U ×ˢ mixedCoefficientBox S (4 * G.amplitude) (4 * G.inputRadius) (4 * G.parameterRadius)) := by
  have hc := (treeConvolution_analytic Q T U hL).sub (lowTreeContour_analytic Q T c₀ N U hU hdom)
  intro q hq
  have hw := (G.analytic T q.2 hq.2).comp (analyticAt_snd (𝕜 := ℂ))
  have hr := (hc q.1 hq.1).comp (analyticAt_fst (𝕜 := ℂ))
  simpa only [highTreeTerm, Function.comp_def, Pi.sub_apply, Pi.mul_apply] using! hw.mul hr

end Hilbert16.MixedLayers.MixedSepExpansion
