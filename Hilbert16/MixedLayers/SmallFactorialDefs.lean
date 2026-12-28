import Mathlib.Data.Fin.Tuple.Sort
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.Mass
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallResidueDefs
import Hilbert16.MixedLayers.Weighted.Pending.GeometricMoments
/-! # Explicit factorial and inverse-ratio coefficient bounds -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- The number of factors kept under the weak bound in a sorted product.
Source: `08-mixed.tex:345–358,546–565`. -/
def pairProductLowCount (lam N : ℝ) : ℕ := ⌊2 * N / lam⌋₊ + 1

/-- A fixed exponential base for high factors bounded by `decay/ν`.
Source: `08-mixed.tex:345–358,546–565`. -/
def pairProductBase (lam decay : ℝ) : ℝ := max 1 (2 * decay / lam)

/-- The finite weak-factor loss, independent of the event count.
Source: `08-mixed.tex:345–358,546–565`. -/
def pairProductPrefactor (lam decay N B : ℝ) : ℝ :=
  (max 1 (max B (decay / N))) ^ pairProductLowCount lam N *
    ((pairProductLowCount lam N).factorial : ℝ)

/-- The main-charge bound on the number of gaps in a collision cluster.
Source: `08-mixed.tex:349–358,529–531`. -/
def mixedSmallClusterBound (S : MixedSpec) (ν : ℝ) : ℕ := ⌊2 * ν / S.fastLower⌋₊ + 1

/-- The common sorted-product base for the unequal-main-charge factors.
Source: `08-mixed.tex:546–565,737–746`. -/
def mixedSmallProductBase (S : MixedSpec) : ℝ := pairProductBase S.fastLower 4

/-- The common event base after absorbing every fixed-degree jet loss.
Source: `08-mixed.tex:562–565,737–753`. -/
def mixedSmallResidueBase (S : MixedSpec) : ℝ := 2 * mixedSmallProductBase S

/-- The weak-factor loss for the unequal-main-charge product.
Source: `08-mixed.tex:546–565,737–746`. -/
def mixedSmallOuterPrefactor (S : MixedSpec) (ν : ℝ) : ℝ :=
  pairProductPrefactor S.fastLower 4 (2 * ν + 1) (max 1 (2 * (mixedRateDenominator S : ℝ)))

/-- The finite bound for the unit-ratio inner jets of one fixed main charge.
Source: `08-mixed.tex:529–538,546–565`. -/
def mixedSmallInnerPrefactor (S : MixedSpec) (ν : ℝ) : ℝ :=
  (max 1 (mixedRateDenominator S : ℝ)) ^ mixedSmallClusterBound S ν *
    (max 1 ((mixedSmallClusterBound S ν : ℝ) * (mixedRateDenominator S : ℝ))) ^ mixedSmallClusterBound S ν

/-- A fixed geometric-moment constant at ratio one half.
Source: `08-mixed.tex:742–753`. -/
def mixedPolynomialMomentScale : ℝ :=
  (geometric_moment_factorial_bound (1 / 2 : ℝ) (by norm_num) (by norm_num)).choose

/-- A finite constant absorbing a fixed polynomial into `2^r`.
Source: `08-mixed.tex:562–565,742–753`. -/
def mixedPolynomialLoss (q : ℕ) : ℝ :=
  mixedPolynomialMomentScale ^ (q + 1) * (q.factorial : ℝ)

/-- A fixed-main-charge prefactor for all regular residue components.
Source: `08-mixed.tex:529–565,737–753`. -/
def mixedSmallComponentPrefactor (S : MixedSpec) (ν : ℝ) : ℝ :=
  mixedSmallInnerPrefactor S ν * mixedSmallOuterPrefactor S ν *
    (max 1 (2 * (mixedRateDenominator S : ℝ))) ^ mixedSmallClusterBound S ν *
      mixedPolynomialLoss (mixedSmallClusterBound S ν)

/-- Sorted-product calculus with its exponential base fixed explicitly.
Source: `08-mixed.tex:345–358,546–565`. -/
structure ExplicitSortedProductCalculus : Prop where
  /-- Source: `08-mixed.tex:345–358,546–565`. -/
  bound : ∀ (lam decay N B : ℝ), 0 < lam → 0 ≤ decay → 0 < N →
    ∀ (r : ℕ) (ν f : Fin (r + 1) → ℝ),
    (∀ j, 0 ≤ ν j) → (∀ (j j' : Fin (r + 1)), lam * |(j : ℝ) - (j' : ℝ)| ≤ ν j + ν j') →
    (∀ j, 0 ≤ f j) → (∀ j, N < ν j → f j ≤ decay / ν j) →
    (∀ j, ν j ≤ N → f j ≤ B) →
    ∏ j, f j ≤ pairProductPrefactor lam decay N B *
      (pairProductBase lam decay ^ (r + 1) / (r.factorial : ℝ))

/-- Explicit fixed-main-charge bounds before summing the analytic tree weights.
The coefficient at inverse-ratio degree q loses only the q-th mass moment.
Source: `08-mixed.tex:529–565,737–753`. -/
structure MixedSmallCoefficientBounds (S : MixedSpec) : Prop where
  /-- Source: `08-mixed.tex:562–565,737–753`. -/
  base_one : 1 ≤ mixedSmallResidueBase S
  /-- The original fast-factor norm and one fixed amplitude shrink pay this base.
  Source: `08-mixed.tex:306–325,562–565,1426–1491`. -/
  base_paid : mixedSmallResidueBase S ≤ 4 * (1 + 4 / S.fastLower)
  /-- Source: `08-mixed.tex:529–565,737–753`. -/
  prefactor_positive : ∀ ν, 0 < mixedSmallComponentPrefactor S ν
  /-- Source: `08-mixed.tex:737–746`. -/
  component_bound : ∀ ν : ℝ, 0 ≤ ν → ∀ (T : OrderedMixedTree S) B l k,
    (mixedSlopeGroup T.cost 0 ν B).Nonempty → k < (mixedSlopeGroup T.cost 0 ν B).card - l →
    ∀ h : ℂ, ‖h‖ ≤ 2 * mixedSmallRatioRadius S / (1 + (T.mass : ℝ)) →
    ‖mixedSmallResidueComponent T.cost 0 ν B l k h‖ ≤ mixedSmallComponentPrefactor S ν *
      (mixedSmallResidueBase S ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ))
  /-- Source: `08-mixed.tex:742–753`. -/
  coefficient_bound : ∀ ν : ℝ, 0 ≤ ν → ∀ (T : OrderedMixedTree S) B l k,
    (mixedSlopeGroup T.cost 0 ν B).Nonempty → k < (mixedSlopeGroup T.cost 0 ν B).card - l →
    ∀ q : ℕ,
    ‖iteratedDeriv q (mixedSmallResidueComponent T.cost 0 ν B l k) 0 / (q.factorial : ℂ)‖ ≤
      mixedSmallComponentPrefactor S ν *
        (mixedSmallResidueBase S ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)) *
          ((1 + (T.mass : ℝ)) / mixedSmallRatioRadius S) ^ q

end Hilbert16.MixedLayers
