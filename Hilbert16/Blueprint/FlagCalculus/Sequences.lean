import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketTests
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.MetricSpace.Sequences
import Hilbert16.PackageProofs.InsertLogarithm.ConvertedSignature
import Hilbert16.PackageProofs.InsertLogarithm.InsertedSignature
import Hilbert16.PackageProofs.FiniteSaturation.ProcessedBlocks
import Hilbert16.PackageProofs.InsertLogarithm.CoordinatePullback
import Hilbert16.PackageProofs.LinearReduction.Coordinates
import Hilbert16.PackageProofs.OrdinaryPromotion.CoordinateRemoval
import Hilbert16.PackageProofs.OrdinaryPromotion.ExponentTransport
import Hilbert16.PackageProofs.OrdinaryPromotion.OrdinaryProjection
import Hilbert16.PackageProofs.OrdinaryPromotion.RetainedCoordinates
import Hilbert16.PackageProofs.OrdinaryPromotion.Scalars
/-!
# Finite saturation and ordinary-coordinate promotion

The selected sequences retain their actual scale values. Refinements name
an order embedding of all old nodes and an exact subsequence map; promotion
also retains every old free coordinate as a free coordinate.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

/-- Independent ordinary coordinates and the actual analytic expressions for
current backgrounds on an open chart retaining all scale variables. Keeping
scale variables in the chart allows an ordinary coordinate to be replaced
by its exponential recovery formula without adding an ordinary coordinate.
Source: 02-flags.tex:25–49,94–105,159–188. -/
structure OrdinaryFlag {m k : ℕ} (F : FlagSignature m k) (n : ℕ) where
  sequence : FlagSequence F
  ordinary : ℕ → Space n
  ordinaryLimit : Space n
  ordinary_converges : Tendsto ordinary atTop (𝓝 ordinaryLimit)
  chart : Set (Space (n + m))
  chart_open : IsOpen chart
  selected_inside : ∀ q, Fin.append (ordinary q) (sequence.scale q) ∈ chart
  backgroundValue : Fin m → Space (n + m) → ℝ
  background_analytic : ∀ i, AnalyticOnNhd ℝ (backgroundValue i) chart
  background_identity : ∀ q i, i ∉ Set.range F.freeNode →
    sequence.background q i = backgroundValue i (Fin.append (ordinary q) (sequence.scale q))

/-- A fixed invertible real linear reduction of the original inputs into
large scales and bounded ordinary residuals, on a selected subsequence.
Source: 02-flags.tex:109–118. -/
structure LinearFlagReduction {r : ℕ} (input : ℕ → Space r) where
  scaleCount : ℕ
  ordinaryCount : ℕ
  coordinateChange : Space r ≃L[ℝ] Space (scaleCount + ordinaryCount)
  signature : FlagSignature scaleCount scaleCount
  all_free : ∀ i, i ∈ Set.range signature.freeNode
  flag : OrdinaryFlag signature ordinaryCount
  subsequence : ℕ → ℕ
  strictMono : StrictMono subsequence
  exact_coordinates : ∀ q,
    coordinateChange (input (subsequence q)) =
      Fin.append (flag.sequence.scale q) (flag.ordinary q)

/-- A finite flag extension retains every old scale and every old dependent
relation. New scales may be inserted between old nodes.
Source: 02-flags.tex:120–158. -/
structure FlagExtension {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F n) where
  scaleCount : ℕ
  freeCount : ℕ
  ordinaryCount : ℕ
  signature : FlagSignature scaleCount freeCount
  flag : OrdinaryFlag signature ordinaryCount
  subsequence : ℕ → ℕ
  strictMono : StrictMono subsequence
  oldNode : Fin m ↪o Fin scaleCount
  old_scale : ∀ q i, flag.sequence.scale q (oldNode i) =
    A.sequence.scale (subsequence q) i
  old_dependent : ∀ i, i ∉ Set.range F.freeNode →
    oldNode i ∉ Set.range signature.freeNode
  old_background : ∀ q i, i ∉ Set.range F.freeNode →
    flag.sequence.background q (oldNode i) = A.sequence.background (subsequence q) i
  old_coefficient : ∀ i, i ∉ Set.range F.freeNode → ∀ j,
    signature.coefficient (oldNode i) (oldNode j) = F.coefficient i j
  no_new_old_terms : ∀ i, i ∉ Set.range F.freeNode → ∀ j,
    j ∉ Set.range oldNode → signature.coefficient (oldNode i) j = 0

/-- A saturated finite extension whose height blocks remain separated under
every further increasing subsequence. Source: 02-flags.tex:17–23,51–71. -/
structure FlagRefinement {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F n) extends FlagExtension A where
  saturated : Saturated flag.sequence

/-- Saturation preserves the ordinary coordinates as well as the old scale
values; any new bounded residuals are additional coordinates. -/
structure FlagSaturation {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F n) extends FlagRefinement A where
  retainedOrdinary : Fin n ↪ Fin ordinaryCount
  retained_values : ∀ q i,
    flag.ordinary q (retainedOrdinary i) = A.ordinary (subsequence q) i

/-- One logarithm insertion creates at most one additional large residual
or one additional bounded ordinary residual, with all old scales fixed.
Source: 02-flags.tex:94–99,120–130. -/
structure LogarithmInsertion {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F n) (selected : Fin k) extends FlagExtension A where
  scale_count : scaleCount ≤ m + 1
  ordinary_count : ordinaryCount ≤ n + 1
  free_preservation : ∀ i, i ∈ Set.range F.freeNode →
    (oldNode i ∈ Set.range signature.freeNode ↔ i ≠ F.freeNode selected)
  retainedOrdinary : Fin n ↪ Fin ordinaryCount
  retained_values : ∀ q i,
    flag.ordinary q (retainedOrdinary i) = A.ordinary (subsequence q) i
  residual_bound : ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in atTop, ∀ j,
    j ∉ Set.range oldNode → flag.sequence.scale q j ≤
      C * Real.log (A.sequence.scale (subsequence q) (F.freeNode selected))

/-- The promoted ordinary coordinate is recovered exactly by its exponential
monomial and bounded affine residual. Every other old ordinary coordinate is
retained; the total number of ordinary coordinates does not increase.
Source: 02-flags.tex:159–188. -/
structure OrdinaryPromotion {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F n) (coordinate : Fin n) (sign : Bool)
    extends FlagRefinement A where
  old_free : ∀ i, i ∈ Set.range F.freeNode →
    oldNode i ∈ Set.range signature.freeNode
  ordinary_count : ordinaryCount ≤ n
  retainedOrdinary : {i : Fin n // i ≠ coordinate} ↪ Fin ordinaryCount
  retained_values : ∀ q i, flag.ordinary q (retainedOrdinary i) =
    A.ordinary (subsequence q) i.val
  exponent : Space scaleCount
  first : Fin scaleCount
  first_positive : 0 < exponent first
  before_first : ∀ i, i < first → exponent i = 0
  residualLinear : Space ordinaryCount →L[ℝ] ℝ
  residualConstant : ℝ
  recovery : ∀ q,
    A.ordinary (subsequence q) coordinate = lateralSign sign * Real.exp
      (-(∑ i, exponent i * flag.sequence.scale q i) -
        (residualLinear (flag.ordinary q) + residualConstant))

/-- Current dependent scales are reevaluated from the same triangular
relations after arbitrary bounded changes of backgrounds.
Source: 02-flags.tex:192–217. -/
structure RealBackgroundVariation {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) where
  scale : ℕ → Space m → Space m
  positive : ∀ q b i, 0 < scale q b i
  free_fixed : ∀ q b l, scale q b (F.freeNode l) = A.scale q (F.freeNode l)
  dependent : ∀ q b i, i ∉ Set.range F.freeNode →
    Real.log (scale q b i) = ∑ j, F.coefficient i j * scale q b j + b i

/-- Escape is uniform over the whole fixed closed background box. -/
def backgroundVariationFilter (m : ℕ) (M : ℝ) : Filter (ℕ × Space m) :=
  atTop ×ˢ Filter.principal {b | ∀ i, |b i| ≤ M}

/-- Uniform hierarchy and affine leading-term comparison for the actual
reevaluated values, including arbitrary uniformly bounded remainders.
Source: 02-flags.tex:197–259. -/
structure StableBackgroundScales {m k : ℕ} {F : FlagSignature m k}
    {A : FlagSequence F} (V : RealBackgroundVariation A) where
  divergent : ∀ M : ℝ, 0 ≤ M → ∀ i,
    Tendsto (fun t : ℕ × Space m => V.scale t.1 t.2 i)
      (backgroundVariationFilter m M) atTop
  separated : ∀ M : ℝ, 0 ≤ M → ∀ i j, i < j →
    Tendsto (fun t : ℕ × Space m => V.scale t.1 t.2 j / V.scale t.1 t.2 i)
      (backgroundVariationFilter m M) (𝓝 0)
  affine : ∀ M : ℝ, 0 ≤ M → ∀ (c : Fin m → ℝ) (j : Fin m)
    (remainder : ℕ × Space m → ℝ), c j ≠ 0 → (∀ i, i < j → c i = 0) →
    (∃ C : ℝ, ∀ᶠ t in backgroundVariationFilter m M, |remainder t| ≤ C) →
    Tendsto (fun t : ℕ × Space m =>
      ((∑ i, c i * V.scale t.1 t.2 i) + remainder t) / (c j * V.scale t.1 t.2 j))
      (backgroundVariationFilter m M) (𝓝 1)

namespace Packages

end Packages

end Hilbert16.Blueprint
