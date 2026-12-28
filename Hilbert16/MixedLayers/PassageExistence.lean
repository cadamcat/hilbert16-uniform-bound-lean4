import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterCalculus
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFreeOutput
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Term
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComparableDomain
import Hilbert16.MixedLayers.ComparablePassage
import Hilbert16.MixedLayers.Pending.MixedPassagePieces
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.TreeTermBound
/-!
# Existence of the continued comparable passage

The passage is the free output plus the tree sum, on comparable complex clocks: the tree
terms have a summable bound (the sorted-cost contour estimate),
so the sum converges uniformly, is holomorphic and bounded, and equals the actual transfer
at real admitted arguments by the real tree expansion.

Source: `08-mixed.tex:209–343,345–437`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

/-- The continued passage exists at every positive limiting slope at which all
rates are positive and the fast rates at least the fast lower rate. Source: `08-mixed.tex:209–343,345–437`. -/
theorem exists_mixedComparablePassage {S : MixedSpec} (G : MixedTreeCoefficients S)
    (Q : MixedClusterCalculus) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j) 
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j):
    Nonempty (MixedComparablePassage G c₀) := by
  classical
  obtain ⟨T₀, κ₀, δ₀, u, hT₀, hκ₀, hδ₀, hδc, hu, hbound⟩ := exists_mixedTreeTerm_bound G Q hc₀ hrates hfast
  obtain ⟨T₁, hT₁, hmargin⟩ := mixedComparableDomain_margin c₀ hc₀ hT₀ hκ₀ hδ₀
  obtain ⟨M, hM⟩ := mixedPassageOutput_bounded hT₀ hδc hu hbound
  have hana := analyticOnNhd_mixedPassageOutput Q hT₀ hu hbound
  have hinner : mixedComparableDomain c₀ T₁ (2 * κ₀) (δ₀ / 2) ⊆ mixedComparableDomain c₀ T₀ κ₀ δ₀ :=
    fun p hp => hmargin p hp (Metric.mem_ball_self one_pos)
  have h2 : 2 * (δ₀ / 2) = δ₀ := by ring
  have hsum : ∀ p ∈ mixedComparableDomain c₀ T₀ κ₀ δ₀,
      ∀ x ∈ mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude) (2 * (mixedTreeSize G).inputRadius)
        (2 * (mixedTreeSize G).parameterRadius),
        Summable (fun T : OrderedMixedTree S => T.term p.1 p.2 x) :=
    fun p hp x hx => Summable.of_norm_bounded hu (fun T => hbound T p hp x hx)
  exact ⟨{
    output := fun p x => mixedFreeOutput S p.2 x + ∑' T : OrderedMixedTree S, T.term p.1 p.2 x
    threshold := T₁
    slope := 2 * κ₀
    slope_positive := by positivity
    ratioRadius := δ₀ / 2
    ratioRadius_positive := by positivity
    analytic := hana.mono (Set.prod_mono hinner subset_rfl)
    tree_expansion := fun p hp x hx => by
      simpa using (hsum p (hinner hp) x hx).hasSum
    real_identity := mixedPassageOutput_real (G := G) _
    outerThreshold := T₀
    outerSlope := κ₀
    outer_analytic := by rw [h2]; exact hana
    margin := fun p hp => by rw [h2]; exact hmargin p hp
    outputBound := M
    output_bounded := fun p hp x hx => by rw [h2] at hp; exact hM p hp x hx }⟩

end Hilbert16.MixedLayers
