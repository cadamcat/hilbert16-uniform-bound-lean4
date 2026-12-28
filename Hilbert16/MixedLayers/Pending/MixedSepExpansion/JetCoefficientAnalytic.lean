import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.Pending.SeparatedRecipeAnalytic
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SeparatedComplexRecipe
/-! # Word coefficient analyticity on the doubled passage box -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem doubled_box_subset_coefficient_box {S : MixedSpec} (G : MixedTreeCoefficients S) :
    mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude)
      (2 * (mixedTreeSize G).inputRadius) (2 * (mixedTreeSize G).parameterRadius) ⊆
      mixedCoefficientBox S (G.amplitude / 32) (G.inputRadius / 32) (G.parameterRadius / 32) := by
  have hK := one_le_mixedContourBase (mixedRoomData S)
  have hKpos : 0 < mixedContourBase (mixedRoomData S) := lt_of_lt_of_le zero_lt_one hK
  have hf : mixedRoomFraction (mixedRoomData S) ≤ 1 / 64 := by
    unfold mixedRoomFraction
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hscale (r : ℝ) (hr : 0 ≤ r) : 2 * (mixedRoomFraction (mixedRoomData S) * r) ≤ r / 32 := by
    nlinarith [mul_le_mul_of_nonneg_right hf hr]
  intro x hx
  exact ⟨hx.1.trans_le (hscale _ G.amplitude_positive.le),
    hx.2.1.trans_le (hscale _ G.amplitude_positive.le),
    hx.2.2.1.trans_le (hscale _ G.input_positive.le),
    hx.2.2.2.trans_le (hscale _ G.parameter_positive.le)⟩

theorem jet_coefficient_analytic {S : MixedSpec} {a : ℕ} {K : ScalarKernel a}
    (G : MixedTreeCoefficients S) (C : MixedCertificate K S) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (word : List (Fin a)) (p : ℕ) :
    AnalyticOnNhd ℂ (fun x =>
      (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).coefficient p x 0 0)
      (mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude)
        (2 * (mixedTreeSize G).inputRadius) (2 * (mixedTreeSize G).parameterRadius)) :=
  (sep_jet_analytic G C c₀ hc₀ hrates hfast word p).2.mono
    (doubled_box_subset_coefficient_box G)

end Hilbert16.MixedLayers.MixedSepExpansion
