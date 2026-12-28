import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.MixedTrees.ExponentialConvolution
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedEventCoefficient
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedLeftCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRightCost
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ForestOps
import Hilbert16.MixedLayers.Forests
/-!
# Weights, gap costs and values of ordered mixed forests

A forest at time `t` has `r + 1` gaps between `0`, its event times and `t`.
Each gap carries the exact rational pair `(A, B)` of its action `A L + B W`:
left factors act before their event, right factors after it, and in the
damped model every homogeneous propagator crossing the gap (from a child or
input leaf to its parent, or from a root slot to the time `t`) adds one to `B`.
Right factors also act on `[t, 1]`, which gives an explicit exponential
prefactor. The value is the weight times this prefactor times the exponential
convolution of the gap actions at clock `L t`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

variable {S : MixedSpec}

/-- Homogeneous input leaves among children and root slots. -/
def MixedForest.inputCount {r k : ℕ} (F : MixedForest S r k) : ℕ :=
  (∑ parent, (F.children parent).count none) + F.roots.count none

/-- Number of homogeneous propagators crossing a gap: from each root slot to the
final time, and from each child or input leaf to its parent. -/
def MixedForest.homogeneousCost {r k : ℕ} (F : MixedForest S r k) (gap : Fin (r + 1)) : ℚ :=
  (F.roots.map (fun root => match root with
      | none => (1 : ℚ)
      | some i => if i.val < gap.val then 1 else 0)).sum +
    ∑ parent, ((F.children parent).map (fun child => match child with
      | none => if gap.val ≤ parent.val then (1 : ℚ) else 0
      | some i => if i.val < gap.val ∧ gap.val ≤ parent.val then 1 else 0)).sum

/-- Exact rational pair `(A, B)` of the action `A L + B W` of a gap. -/
def MixedForest.cost {r k : ℕ} (F : MixedForest S r k) (gap : Fin (r + 1)) : ℚ × ℚ :=
  (∑ parent, if gap.val ≤ parent.val then mixedLeftCost S false (F.index parent)
      else mixedRightCost S false (F.index parent),
    (∑ parent, if gap.val ≤ parent.val then mixedLeftCost S true (F.index parent)
      else mixedRightCost S true (F.index parent)) +
        if S.damped then F.homogeneousCost gap else 0)

/-- Field Taylor coefficients, amplitude monomials and input leaves. -/
def MixedForest.weight {r k : ℕ} (F : MixedForest S r k) (x : MixedCoefficientPoint S) : ℂ :=
  x.2.2.1 ^ F.inputCount * ∏ parent,
    mixedEventCoefficient S (F.index parent) (F.children parent).length x *
      fastMonomial (Fin.append x.1 x.2.1) (F.index parent)

/-- The real action `A L + B W` of the left profiles of one field index. -/
def mixedLeftAction (S : MixedSpec) (L W : ℝ) (μ : MixedFastIndex S) : ℝ :=
  (mixedLeftCost S false μ : ℝ) * L + (mixedLeftCost S true μ : ℝ) * W

/-- The real action `A L + B W` of the right profiles of one field index. -/
def mixedRightAction (S : MixedSpec) (L W : ℝ) (μ : MixedFastIndex S) : ℝ :=
  (mixedRightCost S false μ : ℝ) * L + (mixedRightCost S true μ : ℝ) * W

/-- The gap actions `A + (W / L) B` of a forest, in chronological order. -/
def MixedForest.actions {r k : ℕ} (F : MixedForest S r k) (L W : ℝ) : List ℂ :=
  List.ofFn (fun j => ((F.cost j).1 : ℂ) + ((W : ℂ) / (L : ℂ)) * ((F.cost j).2 : ℂ))

/-- The value of a forest at time `t`. -/
def MixedForest.value {r k : ℕ} (F : MixedForest S r k) (L W : ℝ)
    (x : MixedCoefficientPoint S) (t : ℝ) : ℂ :=
  F.weight x * (Real.exp (-((∑ parent, mixedRightAction S L W (F.index parent)) * (1 - t))) : ℂ) *
    exponentialConvolution (F.actions L W) ((L * t : ℝ) : ℂ)

/-- The rate of one event label at time `s`: clock, field Taylor coefficient,
amplitude monomial, and the left and right profile exponentials. -/
def mixedEventRate (S : MixedSpec) (L W : ℝ) (x : MixedCoefficientPoint S)
    (e : MixedEventLabel S) (s : ℝ) : ℂ :=
  (L : ℂ) * mixedEventCoefficient S e.1.1 e.2 x * fastMonomial (Fin.append x.1 x.2.1) e.1.1 *
    (Real.exp (-(mixedLeftAction S L W e.1.1 * s + mixedRightAction S L W e.1.1 * (1 - s))) : ℂ)

end Hilbert16.MixedLayers
