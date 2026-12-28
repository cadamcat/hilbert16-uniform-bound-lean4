import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterCalculus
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
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.EmptyEstimate
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.LowChargeCalculus
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.Nonpositive
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.PositiveEstimate
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SeparatedChart
import Hilbert16.MixedLayers.SeparatedComplexRecipe
/-!
# Charge expansion of separated comparable passages
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S} {E : FlagChartExtension D}

/- Proof sketch (larger, assembly; as `mixed_passage_charge_expansion`, Pending/MixedChargeExpansion.lean): tree expansion; per
tree, conv minus the cluster contributions below `N` is the high-residue part (`mixedContourBase_spec`, with the power premise
`‖L‖ ≤ (Re L)^{σ + 1}` on the Cauchy polydiscs about a point with `‖L‖ ≤ (Re L)^σ`); each low cluster is the sum
of its residues per slope value `B` (`MixedClusterCalculus.separated`, `convolutionResiduePolynomial`), whose Taylor expansion in
`δ = H/L` and `w` gives the separated coefficients (`mixedSeparatedCoefficient`); regroup by `(ν, B, l, e)` (absolutely convergent,
separated estimate); word jets via the derivative rule of `MixedComplexRecipe.derivative`; Cauchy for the tail jets. The detuning
bounds are `‖H‖ ≤ δ₁ ‖L‖` (so `|δ| ≤ δ₁` for the Taylor expansion in `δ = H/L` and the high-residue estimate, whose
premise has the same form) and `|Re H| ≤ δ₁ Re L` (`δ₁` small for `N, ε`: `K₀ δ₁ (N + 1) ≤ ε/8`); only the real part of `H`
enters the shifts: `|e^{-ν L - B H}| = e^{-ν Re L - B Re H} ≤ e^{-(ν - ε/8) Re L}` for every slope `B` of charge `ν`
(`|B| ≤ K₀ ν`). The imaginary part of `H` is not bounded by `Re L` for separated clocks (`08-mixed.tex:217–246,464–467`).
For positive cutoffs the split Laurent evaluation requires `H ≠ 0`. On this punctured set, identify the SUM over the distinct
slopes of each low cluster with its analytic contour value before estimating. The common tail estimate uses that grouped
identity and must remain uniform as nonzero `H` approaches zero; an individual inverse-power estimate cannot provide it.
At `N ≤ 0` the low-charge set is empty and no noncollision condition is required. -/
/-- At nonzero detuning when `N > 0`, below any charge `N` the passage jet is the sum of the separated charge functions up to `e^{-(N - ε) Re L}`, where `‖L‖` is
at most a power of `Re L`. -/
theorem mixed_sep_passage_charge_expansion {S : MixedSpec} (G : MixedTreeCoefficients S)
    (Q : MixedClusterCalculus) (C : MixedCertificate K S) (word : List (Fin a)) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧ ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (P : MixedComparablePassage G c₀) :
    ∀ (N ε : ℝ) (σ : ℕ), 0 < ε → ∃ K₁ L₀ δ₁ : ℝ, 0 < δ₁ ∧ ∀ q ∈ mixedComparableDomain c₀ P.threshold P.slope P.ratioRadius ×ˢ
      mixedCoefficientBox S (5 / 4 * (mixedTreeSize G).amplitude) (5 / 4 * (mixedTreeSize G).inputRadius)
        (5 / 4 * (mixedTreeSize G).parameterRadius),
      L₀ ≤ q.1.1.re → ‖q.1.1‖ ≤ q.1.1.re ^ σ → ‖q.1.2 - (c₀ : ℂ) * q.1.1‖ ≤ δ₁ * ‖q.1.1‖ →
      |(q.1.2 - (c₀ : ℂ) * q.1.1).re| ≤ δ₁ * q.1.1.re →
      (0 < N → q.1.2 - (c₀ : ℂ) * q.1.1 ≠ 0) →
      ‖mixedComplexJet P C word q -
          ∑ᶠ ν ∈ {ν | ν ∈ mixedMainChargeSet S c₀ ∧ ν < N},
            mixedSepChargeFunction (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)) c₀ ν q‖ ≤
        K₁ * Real.exp (-((N - ε) * q.1.1.re)) := by
  intro N ε σ hε
  by_cases hN : 0 < N
  · cases word with
    | nil =>
      obtain ⟨M, L₀, δ, _, hδ, hbound⟩ :=
        MixedSepExpansion.empty_expansion G hc₀ hrates hfast P N ε σ hN hε
      refine ⟨M, L₀, δ, hδ, ?_⟩
      intro q hq hL hσ hH hHre hne
      have hbox : q.2 ∈ mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude)
          (2 * (mixedTreeSize G).inputRadius) (2 * (mixedTreeSize G).parameterRadius) := by
        rcases hq.2 with ⟨h1, h2, h3, h4⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · linarith [(mixedTreeSize G).amplitude_positive]
        · linarith [(mixedTreeSize G).amplitude_positive]
        · linarith [(mixedTreeSize G).input_positive]
        · linarith [(mixedTreeSize G).parameter_positive]
      exact hbound q ⟨hq.1, hbox⟩ hL hσ hH hHre (hne hN)
    | cons j rest =>
      obtain ⟨M, L₀, δ, hδ, hbound⟩ :=
        MixedSepExpansion.positive_expansion G Q C (j :: rest) hc₀ hrates hfast P N ε σ hN hε
      refine ⟨M, L₀, δ, hδ, ?_⟩
      intro q hq hL hσ hH hHre hne
      exact hbound q hq.2 hL hσ hH hHre (hne hN)
  · obtain ⟨K₁, L₀, δ₁, hδ₁, hbound⟩ :=
      MixedSepExpansion.nonpositive_expansion G C word hc₀ hrates P N ε (le_of_not_gt hN) hε
    exact ⟨K₁, L₀, δ₁, hδ₁, fun q hq hL _ _ _ _ => hbound q hq hL⟩

end Hilbert16.MixedLayers
