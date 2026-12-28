import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCostList
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedOutsideCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.NormalizedCircleIntegral
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedKernelPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Weight
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.TerminalRecipe
/-!
# The terminal recipe of comparable proportional clocks

At comparable slopes with proportional clocks `W = c₀ L + H`, the detuning `H`
is ordinary along every flag substitution. Each tree term splits into whole
cluster contributions `e^{-νL} L^{|J|-1} K_ν(1/L, H)` of its main charges `ν`
(`MixedClusterCalculus.clustered`), where the reduced cluster function
`K_ν(s, H) = ∮ e^z Out(z s, H s) / ∏_{j ∈ J} (z + B_j H) dz` is analytic near
`s = 0` for bounded `H`. The recipe has one term per charge `ν`, clock power `a`
and inverse power `q`: the monomial `e^{-νL} L^a L^{-q}` with the coefficient
`∑_T w_T c^T_q(H)` over the trees of main charge `ν` whose cluster has `a + 1`
gaps (infinitely many trees share a charge, so the trees are summed inside the
coefficient; the cluster size is at most `1 + 2ν/δ` with `δ` the smallest rate, since
the events between two gaps of equal cost each carry a fast factor). The free term
is the input (times `e^{-W}` when damped).

Source: `08-mixed.tex:438–517`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The leading ratio `c₀ = W/L` of a comparable regime. -/
def MixedRegime.ratio (reg : MixedRegime) : ℝ := reg.leading 1 / reg.leading 0

/-- The reduced cluster function of a main charge: the cluster contribution with
the exponential shift and the clock power removed, as a function of `s = 1/L`
and of the detuning, on a circle enclosing the cluster's poles. -/
def mixedReducedCluster {r : ℕ} (cost : MixedCostList r) (c₀ ν : ℝ) (x : ℂ × ℂ) : ℂ :=
  normalizedCircleIntegral
    (1 + ∑ j ∈ mixedCollisionCluster cost c₀ ν, ‖((cost j).2 : ℂ)‖ * ‖x.2‖) (fun z =>
      Complex.exp z * mixedOutsideCluster cost c₀ ν (z * x.1) (x.2 * x.1) /
        (∏ j ∈ mixedCollisionCluster cost c₀ ν, (z + ((cost j).2 : ℂ) * x.2)))

/-- The `q`-th Taylor coefficient in `s = 1/L` of the reduced cluster function. -/
def mixedClusterCoefficient {r : ℕ} (cost : MixedCostList r) (c₀ ν : ℝ) (q : ℕ) (H : ℂ) : ℂ :=
  iteratedDeriv q (fun s => mixedReducedCluster cost c₀ ν (s, H)) 0 / (q.factorial : ℂ)

/-- The main charges of all ordered trees at the limiting ratio `c₀`. -/
def mixedTreeChargeSet (S : MixedSpec) (c₀ : ℝ) : Set ℝ :=
  {ν | ∃ T : OrderedMixedTree S, ν ∈ mixedMainCharges T.cost c₀}

/-- There are countably many tree charges. -/
theorem mixedTreeChargeSet_countable (S : MixedSpec) [Countable (OrderedMixedTree S)] (c₀ : ℝ) :
    (mixedTreeChargeSet S c₀).Countable := by
  have h : mixedTreeChargeSet S c₀ =
      ⋃ T : OrderedMixedTree S, ((mixedMainCharges T.cost c₀ : Finset ℝ) : Set ℝ) := by
    ext ν; simp [mixedTreeChargeSet]
  rw [h]
  exact Set.countable_iUnion fun T => (mixedMainCharges T.cost c₀).countable_toSet

/-- The terms of the comparable proportional recipe: the free term, and for every
tree charge, clock power and inverse-clock degree one cluster term. -/
abbrev MixedComparableIndex (S : MixedSpec) (c₀ : ℝ) :=
  Option (mixedTreeChargeSet S c₀ × ℕ × ℕ)

/-- The tree part of the coefficient of a cluster term: the trees of main charge `ν` whose
cluster has `a + 1` gaps, weighted by the `q`-th Taylor coefficient of their reduced
cluster function at the detuning. -/
def mixedTreeClusterSum {S : MixedSpec} (c₀ ν : ℝ) (a q : ℕ) (x : MixedCoefficientPoint S) (H : ℂ) : ℂ := by
  classical
  exact ∑' T : OrderedMixedTree S,
    if ν ∈ mixedMainCharges T.cost c₀ ∧ (mixedCollisionCluster T.cost c₀ ν).card = a + 1 then
      T.weight x * mixedClusterCoefficient T.cost c₀ ν q H
    else 0

/-- The coefficient of one term along the bounded arguments and the ordinary
parts of the two clocks. -/
def mixedComparableCoefficient {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (c₀ : ℝ) : MixedComparableIndex S c₀ → Space a → ℝ → ℝ → ℂ
  | none => fun xb _ _ => (mixedKernelPoint C xb).2.2.1
  | some ⟨ν, a, q⟩ => fun xb oL oW =>
      mixedTreeClusterSum c₀ (ν : ℝ) a q (mixedKernelPoint C xb) ((oW : ℂ) - (c₀ : ℂ) * oL)

/-- The monomial of one term. -/
def mixedComparableMonomial {S : MixedSpec} (c₀ : ℝ) : MixedComparableIndex S c₀ → MixedMonomial
  | none => ⟨![0, (if S.damped then 1 else 0)], 0, 0, 0, 0, 0⟩
  | some ⟨ν, a, q⟩ => ⟨![(ν : ℝ), 0], ![a, 0], ![q, 0], 0, 0, 0⟩

/-- A fixed injective numbering of the terms (the index type is countable). -/
def mixedComparableNumbering (S : MixedSpec) (c₀ : ℝ) [Countable (OrderedMixedTree S)] :
    MixedComparableIndex S c₀ → ℕ :=
  haveI := (mixedTreeChargeSet_countable S c₀).to_subtype
  (Countable.exists_injective_nat (MixedComparableIndex S c₀)).choose

/-- The comparable proportional recipe of the passage itself (the empty word),
numbered by `mixedComparableNumbering`; numbers of no term carry the zero term. -/
def mixedComparableRecipe {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    [Countable (OrderedMixedTree S)] (C : MixedCertificate K S) (c₀ : ℝ) : MixedTerminalRecipe a := by
  classical
  exact
  { coefficient := fun _ p =>
      if h : ∃ i, mixedComparableNumbering S c₀ i = p then mixedComparableCoefficient C c₀ h.choose
      else fun _ _ _ => 0
    monomial := fun _ p =>
      if h : ∃ i, mixedComparableNumbering S c₀ i = p then mixedComparableMonomial c₀ h.choose
      else mixedComparableMonomial (S := S) c₀ none }

end Hilbert16.MixedLayers
