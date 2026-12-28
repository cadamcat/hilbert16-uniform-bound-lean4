import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableDomain
import Hilbert16.MixedLayers.ComparablePassage
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.FunctionJetBound
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.FunctionJetLinear
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.FunctionJets
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.LowChargeJets
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.Rooms
/-! # Word jets and exponential bounds of the passage tail -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedChargeExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

def passageTail {S : MixedSpec} {G : MixedTreeCoefficients S} {c₀ : ℝ}
    (P : MixedComparablePassage G c₀) (N : ℝ) (z : (ℂ × ℂ) × MixedCoefficientPoint S) : ℂ :=
  P.output z.1 z.2 - lowChargeSum (mixedComparableComplexRecipe S c₀) c₀ N z

theorem passageTail_analytic_jet {S : MixedSpec} {d : ℕ} {K : ScalarKernel d}
    (C : MixedCertificate K S) (word : List (Fin d)) {G : MixedTreeCoefficients S} {c₀ : ℝ}
    (P : MixedComparablePassage G c₀) (N : ℝ)
    (U : Set ((ℂ × ℂ) × MixedCoefficientPoint S)) (hU : IsOpen U)
    (hP : U ⊆ mixedComparableDomain c₀ P.threshold P.slope P.ratioRadius ×ˢ
      mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude) (2 * (mixedTreeSize G).inputRadius)
        (2 * (mixedTreeSize G).parameterRadius))
    (hlo : AnalyticOnNhd ℂ (lowChargeSum (mixedComparableComplexRecipe S c₀) c₀ N) U)
    (hjet : EqOn (functionJet C word (lowChargeSum (mixedComparableComplexRecipe S c₀) c₀ N))
      (lowChargeSum (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) c₀ N) U) :
    AnalyticOnNhd ℂ (passageTail P N) U ∧
      EqOn (functionJet C word (passageTail P N))
        (fun z => mixedComplexJet P C word z -
          lowChargeSum (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) c₀ N z) U := by
  have hPa := P.analytic.mono hP
  refine ⟨hPa.sub hlo,fun z hz => ?_⟩
  calc functionJet C word (passageTail P N) z =
      functionJet C word (Function.uncurry P.output) z -
        functionJet C word (lowChargeSum (mixedComparableComplexRecipe S c₀) c₀ N) z :=
          functionJet_sub C word hU hPa hlo hz
    _ = _ := by rw [functionJet_eq_mixedComplexJet,hjet hz]

theorem exp_shift_bound (a t t' : ℝ) (hd : |t' - t| ≤ 1) :
    Real.exp (-(a * t')) ≤ Real.exp |a| * Real.exp (-(a * t)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have habs : |a * (t' - t)| ≤ |a| := by
    rw [abs_mul]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hd (abs_nonneg a)
  have h := (abs_le.mp habs).1
  nlinarith

end Hilbert16.MixedLayers.MixedChargeExpansion
