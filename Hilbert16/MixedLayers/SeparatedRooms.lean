import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterCalculus
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableDomain
import Hilbert16.MixedLayers.ComparablePassage
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.Pending.ContourPieces
import Hilbert16.MixedLayers.Pending.MixedSepChargePart
import Hilbert16.MixedLayers.Pending.MixedSepExpansion
import Hilbert16.MixedLayers.Pending.MixedSepRooms
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SeparatedChart
import Hilbert16.MixedLayers.SeparatedComplexRecipe
import Hilbert16.MixedLayers.SeparatedFlag
import Hilbert16.OneRateLayers.FlagPresentation
/-!
# Separated charge rooms and the charge expansion

Room data come from a pending assembly over the separated sorted-cost estimate; the charge expansion is
assembled here from the identity of charge parts and charge functions and the expansion of the passage. The
residue coefficients of a cluster value `(ν, B)` are products of the inner pole-group coefficients and the
Taylor coefficients of the outside product, bounded by `K^{(ν)} K^{r+1}/r!` times powers of an inverse radius
(the sorted-cost estimate, as for the reduced cluster functions); the charge values of the jet of the separated
recipe are tree sums of such terms, normally convergent on the rooms; the passage regroups by charge with the
high-residue tail.

Source: `08-mixed.tex:345–517`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers


/-- The charge expansion of the passage jet with the separated presentations: below any charge `N` the jet is the sum of
the charge parts up to `e^{-(N - ε) Re L}` (tree expansion, residue differentiation per cluster value, Taylor expansion in `δ`
and `1/L`, high-residue tail, word jets). Source: `08-mixed.tex:345–517`. -/
theorem mixed_sep_charge_expansion {S : MixedSpec} (G : MixedTreeCoefficients S)
    (Q : MixedClusterCalculus) {a : ℕ} {K : ScalarKernel a} (C : MixedCertificate K S)
    (hC : (mixedTreeSize G).Compatible C) (word : List (Fin a)) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧ ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    (A : PrimitiveFlagMap (.mixed S C) D) {E : FlagChartExtension D} (Y : MixedChartData A E)
    (P : MixedComparablePassage G c₀)
    (M : MixedSepChargeRooms G Y (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)) c₀) :
    ∀ (N ε : ℝ) (σ : ℕ), 0 < ε → ∃ K₁ L₀ δ₁ : ℝ, 0 < δ₁ ∧ ∀ x ∈ mixedCentralDomain P Y,
      (∀ ν (hν : 0 ≤ ν), ν ∈ mixedMainChargeSet S c₀ → ν < N → x ∈ (M.presentation ν hν).extractDomain 0) →
      L₀ ≤ ((Y.point x).1.1).re → ‖(Y.point x).1.1‖ ≤ ((Y.point x).1.1).re ^ σ →
      ‖(Y.point x).1.2 - (c₀ : ℂ) * (Y.point x).1.1‖ ≤ δ₁ * ‖(Y.point x).1.1‖ →
      |((Y.point x).1.2 - (c₀ : ℂ) * (Y.point x).1.1).re| ≤ δ₁ * ((Y.point x).1.1).re →
      ‖mixedComplexJet P C word (Y.point x) -
          ∑ᶠ ν ∈ {ν | ν ∈ mixedMainChargeSet S c₀ ∧ ν < N},
            (if hν : 0 ≤ ν then (M.presentation ν hν).chargePart x else 0)‖ ≤
        K₁ * Real.exp (-((N - ε) * ((Y.point x).1.1).re)) := by
  intro N ε σ hε
  obtain ⟨K₁, L₀, δ₁, hδ₁, h⟩ := mixed_sep_passage_charge_expansion G Q C word hc₀ hrates hfast P N ε σ hε
  refine ⟨K₁, L₀, δ₁, hδ₁, fun x hx hdom hL hσ hH hHre => ?_⟩
  have hq : Y.point x ∈ mixedComparableDomain c₀ P.threshold P.slope P.ratioRadius ×ˢ
      mixedCoefficientBox S (5 / 4 * (mixedTreeSize G).amplitude) (5 / 4 * (mixedTreeSize G).inputRadius)
        (5 / 4 * (mixedTreeSize G).parameterRadius) := ⟨hx.2.1, hx.2.2⟩
  have hsum : ∑ᶠ ν ∈ {ν | ν ∈ mixedMainChargeSet S c₀ ∧ ν < N},
      (if hν : 0 ≤ ν then (M.presentation ν hν).chargePart x else 0) =
      ∑ᶠ ν ∈ {ν | ν ∈ mixedMainChargeSet S c₀ ∧ ν < N},
        mixedSepChargeFunction (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)) c₀ ν (Y.point x) := by
    refine finsum_mem_congr rfl fun ν hν => ?_
    by_cases h0 : 0 ≤ ν
    · rw [dif_pos h0]
      exact mixed_sep_chargePart_eq_function Y M hc₀ hrates ν h0 (hdom ν h0 hν.1 hν.2)
    · exfalso
      rcases hν.1 with ⟨T, hT⟩ | h | h
      · exact h0 (mixedMainCharge_nonneg hrates hc₀.le T hT)
      · exact h0 h.ge
      · exact h0 (h ▸ hc₀.le)
  rw [hsum]
  exact h _ hq hL hσ hH hHre (fun hN =>
    mixed_sep_detuning_ne_zero_of_extractDomain Y M 0 (le_refl 0)
      (hdom 0 (le_refl 0) (Or.inr (Or.inl rfl)) hN))

end Hilbert16.MixedLayers
