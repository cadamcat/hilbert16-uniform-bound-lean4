import Hilbert16.Blueprint.Elimination.MixedConvolution.ConvolutionCostValues
import Hilbert16.Blueprint.Elimination.MixedConvolution.ConvolutionResiduePolynomial
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterContribution
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterDomain
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCostList
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedExactCosts
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedTrees.ExponentialConvolution
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `MixedClusterCalculus`

One declaration of `Hilbert16.Blueprint.Elimination.MixedConvolution`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

/-- Exact analytic identities used before any flag-dependent extraction.
The collision and separated formulas concern the SAME convolution.
Source: `08-mixed.tex:326–356,453–492,529–569`. -/
structure MixedClusterCalculus where
  entire : ∀ r : ℕ, AnalyticOnNhd ℂ
    (fun x : (Fin (r + 1) → ℂ) × ℂ => exponentialConvolution (List.ofFn x.1) x.2) univ
  cluster_analytic : ∀ (r : ℕ) (cost : MixedCostList r) (c₀ ν radius : ℝ),
    AnalyticOnNhd ℂ (mixedClusterContribution cost c₀ ν radius)
      (mixedClusterDomain cost c₀ ν radius)
  clustered : ∀ (r : ℕ) (cost : MixedCostList r) (c₀ : ℝ) (radius : ℝ → ℝ) (L H : ℂ),
    (∀ ν ∈ mixedMainCharges cost c₀, (L, H) ∈ mixedClusterDomain cost c₀ ν (radius ν)) →
    exponentialConvolution (List.ofFn (mixedExactCosts cost L ((c₀ : ℂ) * L + H))) L =
      ∑ ν ∈ mixedMainCharges cost c₀, mixedClusterContribution cost c₀ ν (radius ν) (L, H)
  separated : ∀ (r : ℕ) (a : Fin (r + 1) → ℂ) (L : ℂ),
    exponentialConvolution (List.ofFn a) L =
      ∑ v ∈ convolutionCostValues a, Complex.exp (-v * L) * convolutionResiduePolynomial a v L
