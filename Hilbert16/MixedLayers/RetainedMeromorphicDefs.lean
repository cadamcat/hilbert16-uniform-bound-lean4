import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
import Hilbert16.MixedLayers.SmallResidueDefs
/-! # Fixed pole losses of retained small-damping residues -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- An unequal-main-charge denominator. Source: `08-mixed.tex:536–553`. -/
def mixedRetainedDenominator {S : MixedSpec} (T : OrderedMixedTree S) (ν : ℝ) (B : ℚ)
    (h : ℂ) (j : Fin (T.eventCount + 1)) : ℂ :=
  ((mixedMainCost T.cost 0 j - ν : ℝ) : ℂ) + (((T.cost j).2 - B : ℚ) : ℂ) * h

/-- A fixed radius paying negative slopes of high main charges. Source: `08-mixed.tex:544–548`. -/
def mixedRetainedRadius (S : MixedSpec) : ℝ := 1 / (4 * (1 + mixedNegativeSlopeConstant S))

/-- Ratio sector and retained-slope budget. Source: `08-mixed.tex:529–553`. -/
def MixedRetainedSector (S : MixedSpec) (B : ℚ) (h : ℂ) : Prop :=
  h ≠ 0 ∧ ‖h‖ ≤ mixedRetainedRadius S ∧ -‖h‖ / 2 ≤ h.re ∧ ‖(B : ℂ) * h‖ ≤ 1 / 4

/-- Only weak main costs need an explicit pole margin. Source: `08-mixed.tex:546–565,579–675`. -/
def MixedRetainedLowMargin {S : MixedSpec} (T : OrderedMixedTree S) (ν : ℝ) (B : ℚ)
    (h : ℂ) (delta : ℝ) : Prop :=
  ∀ j ∉ mixedCollisionCluster T.cost 0 ν, mixedMainCost T.cost 0 j ≤ 2 * ν + 1 →
    delta ≤ ‖mixedRetainedDenominator T ν B h j‖

/-- Fixed weak-factor loss. Source: `08-mixed.tex:546–565,579–675`. -/
def mixedRetainedWeakPrefactor (S : MixedSpec) (ν delta : ℝ) : ℝ :=
  pairProductPrefactor S.fastLower 4 (2 * ν + 1) (max 1 delta⁻¹)

/-- Finite residue-jet loss. Source: `08-mixed.tex:546–565,664–675`. -/
def mixedRetainedJetPrefactor (S : MixedSpec) (ν delta : ℝ) (q : ℕ) : ℝ :=
  mixedRetainedWeakPrefactor S ν delta * (max 4 delta⁻¹) ^ q * mixedPolynomialLoss q

/-- A prefactor for every allowed residue component. Source: `08-mixed.tex:529–565,664–675`. -/
def mixedRetainedComponentPrefactor (S : MixedSpec) (ν delta : ℝ) : ℝ :=
  max 1 (mixedSmallInnerPrefactor S ν) * max 1 (mixedRetainedWeakPrefactor S ν delta) *
    (max 4 delta⁻¹) ^ mixedSmallClusterBound S ν *
      ∑ q ∈ Finset.range (mixedSmallClusterBound S ν + 1), (1 + |mixedPolynomialLoss q|)

/-- Real detuning from the weak poles in C=1/h. Source: `08-mixed.tex:579–675`. -/
def MixedRetainedRealGap {S : MixedSpec} (T : OrderedMixedTree S) (ν : ℝ) (B : ℚ)
    (C : ℂ) (sigma : ℝ) : Prop :=
  ∀ j ∉ mixedCollisionCluster T.cost 0 ν, mixedMainCost T.cost 0 j ≤ 2 * ν + 1 →
    sigma ≤ |C.re + (((T.cost j).2 : ℝ) - (B : ℝ)) / (mixedMainCost T.cost 0 j - ν)|

/-- Number of reciprocal lattice periods at fixed main charge. Source: `08-mixed.tex:546–553,611–631`. -/
def mixedRetainedLatticeBound (S : MixedSpec) (ν : ℝ) : ℕ :=
  ⌈(mixedRateDenominator S : ℝ) * (ν + 1)⌉₊ + 1

/-- Simultaneous real detuning from the finite pole-lattice family. Source: `08-mixed.tex:611–631`. -/
def MixedRetainedRealSafe (S : MixedSpec) (ν : ℝ) (C : ℂ) (sigma : ℝ) : Prop :=
  ∀ d : ℕ, 1 ≤ d → d ≤ mixedRetainedLatticeBound S ν → ∀ z : ℤ,
    sigma ≤ |C.re - (z : ℝ) / (d : ℝ)|

/-- Retained residue estimates with explicit pole separation. Source: `08-mixed.tex:529–675`. -/
structure MixedRetainedMeromorphicControl (S : MixedSpec) : Prop where
  /-- Source: `08-mixed.tex:544–548`. -/
  radius_positive : 0 < mixedRetainedRadius S
  /-- Source: `08-mixed.tex:544–548`. -/
  high_margin : ∀ ν : ℝ, 0 ≤ ν → ∀ (T : OrderedMixedTree S) B h,
    MixedRetainedSector S B h → ∀ j, 2 * ν + 1 < mixedMainCost T.cost 0 j →
      mixedMainCost T.cost 0 j / 4 ≤ ‖mixedRetainedDenominator T ν B h j‖
  /-- Source: `08-mixed.tex:546–565`. -/
  product : ∀ ν : ℝ, 0 ≤ ν → ∀ (T : OrderedMixedTree S) B h delta, 0 < delta →
    MixedRetainedSector S B h → MixedRetainedLowMargin T ν B h delta →
    ‖mixedOuterFactor T.cost 0 ν B (0, h)‖ ≤ mixedRetainedWeakPrefactor S ν delta *
      (mixedSmallProductBase S ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ))
  /-- Source: `08-mixed.tex:546–565,664–675`. -/
  jet : ∀ ν : ℝ, 0 ≤ ν → ∀ (T : OrderedMixedTree S) B h delta, 0 < delta →
    MixedRetainedSector S B h → MixedRetainedLowMargin T ν B h delta → ∀ q,
    ‖mixedSmallOuterJet T.cost 0 ν B q h‖ ≤ mixedRetainedJetPrefactor S ν delta q *
      (mixedSmallResidueBase S ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ))
  /-- Source: `08-mixed.tex:529–565,664–675`. -/
  component : ∀ ν : ℝ, 0 ≤ ν → ∀ (T : OrderedMixedTree S) B h delta, 0 < delta →
    MixedRetainedSector S B h → MixedRetainedLowMargin T ν B h delta →
    (mixedSlopeGroup T.cost 0 ν B).Nonempty → ∀ l k,
    k < (mixedSlopeGroup T.cost 0 ν B).card - l →
    ‖mixedSmallResidueComponent T.cost 0 ν B l k h‖ ≤ mixedRetainedComponentPrefactor S ν delta *
      (mixedSmallResidueBase S ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ))
  /-- Source: `08-mixed.tex:579–675`. -/
  pole_order : ∀ ν : ℝ, 0 ≤ ν → ∃ M : ℝ, 0 < M ∧ ∃ d : ℕ, ∀ delta : ℝ,
    0 < delta → delta ≤ 1 → mixedRetainedComponentPrefactor S ν delta ≤ M * delta⁻¹ ^ d
  /-- Source: `08-mixed.tex:596–609`. -/
  angular : ∀ ν : ℝ, 0 ≤ ν → ∀ (T : OrderedMixedTree S) B,
    (mixedSlopeGroup T.cost 0 ν B).Nonempty → ∀ h : ℂ, h ≠ 0 → h.im ≠ 0 →
    0 < |h.im| / ((mixedRateDenominator S : ℝ) * ‖h‖) ∧
      MixedRetainedLowMargin T ν B h (|h.im| / ((mixedRateDenominator S : ℝ) * ‖h‖))
  /-- Source: `08-mixed.tex:611–675`. -/
  real_margin : ∀ ν : ℝ, 0 ≤ ν → ∀ (T : OrderedMixedTree S) B,
    (mixedSlopeGroup T.cost 0 ν B).Nonempty → ∀ (h : ℂ) (sigma : ℝ), h ≠ 0 → 0 < sigma →
    MixedRetainedRealGap T ν B h⁻¹ sigma →
    0 < sigma / ((mixedRateDenominator S : ℝ) * ‖h⁻¹‖) ∧
      MixedRetainedLowMargin T ν B h (sigma / ((mixedRateDenominator S : ℝ) * ‖h⁻¹‖))
  /-- Source: `08-mixed.tex:546–553,611–631`. -/
  lattice_safe : ∀ ν : ℝ, 0 ≤ ν → ∀ (T : OrderedMixedTree S) B,
    (mixedSlopeGroup T.cost 0 ν B).Nonempty → ∀ (C : ℂ) (sigma : ℝ),
    MixedRetainedRealSafe S ν C sigma → MixedRetainedRealGap T ν B C sigma

end Hilbert16.MixedLayers
