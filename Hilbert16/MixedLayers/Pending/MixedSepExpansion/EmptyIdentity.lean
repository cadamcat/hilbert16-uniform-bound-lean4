import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFreeOutput
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Term
import Hilbert16.Blueprint.Elimination.MixedTrees.Weight
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComparableDomain
import Hilbert16.MixedLayers.ComparablePassage
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.HighRemainder
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SeparatedComplexRecipe
/-! # The empty-word remainder is the grouped high-contour sum -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem output_sub_low_eq_high {S : MixedSpec} (G : MixedTreeCoefficients S)
    {c₀ : ℝ} (P : MixedComparablePassage G c₀) (N : ℝ)
    (q : (ℂ × ℂ) × MixedCoefficientPoint S)
    (hq : q.1 ∈ mixedComparableDomain c₀ P.threshold P.slope P.ratioRadius)
    (hx : q.2 ∈ mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude)
      (2 * (mixedTreeSize G).inputRadius) (2 * (mixedTreeSize G).parameterRadius))
    (hhigh : Summable (fun T : OrderedMixedTree S => highTreeTerm T c₀ N q.1 q.2))
    (hid : (∑ᶠ ν ∈ {ν | ν ∈ mixedMainChargeSet S c₀ ∧ ν < N},
        mixedSepChargeFunction (mixedSeparatedComplexRecipe S c₀) c₀ ν q) =
      (if (if S.damped then c₀ else 0) < N then mixedFreeOutput S q.1.2 q.2 else 0) +
        ∑' T : OrderedMixedTree S, T.weight q.2 * lowTreeContour T c₀ N q.1) :
    P.output q.1 q.2 -
      (∑ᶠ ν ∈ {ν | ν ∈ mixedMainChargeSet S c₀ ∧ ν < N},
        mixedSepChargeFunction (mixedSeparatedComplexRecipe S c₀) c₀ ν q) =
      (mixedFreeOutput S q.1.2 q.2 -
        if (if S.damped then c₀ else 0) < N then mixedFreeOutput S q.1.2 q.2 else 0) +
      ∑' T : OrderedMixedTree S, highTreeTerm T c₀ N q.1 q.2 := by
  have hfull := P.tree_expansion q.1 hq q.2 hx
  have hlow : Summable (fun T : OrderedMixedTree S => T.weight q.2 * lowTreeContour T c₀ N q.1) := by
    apply (hfull.summable.sub hhigh).congr
    intro T
    rw [highTreeTerm_eq_sub]
    ring
  have hsum : (∑' T : OrderedMixedTree S, highTreeTerm T c₀ N q.1 q.2) =
      (P.output q.1 q.2 - mixedFreeOutput S q.1.2 q.2) -
        ∑' T : OrderedMixedTree S, T.weight q.2 * lowTreeContour T c₀ N q.1 := by
    simp_rw [highTreeTerm_eq_sub]
    rw [hfull.summable.tsum_sub hlow, hfull.tsum_eq]
  rw [hid, hsum]
  ring

end Hilbert16.MixedLayers.MixedSepExpansion
