import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.Mass
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFreeOutput
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedKernelPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Term
import Hilbert16.Blueprint.Elimination.MixedTrees.Weight
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `MixedTreeCoefficients`

One declaration of `Hilbert16.Blueprint.Elimination.MixedTrees`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

/-- Canonical ordered-tree coefficients on one fixed analytic room. The
factorial compensates chronological orderings. The geometric majorant
retains all event counts and masses, and hence all fixed moments. The
real expansion identifies the SAME original independent scalar kernel.
Source: `08-mixed.tex:209–343,363–382,1491–1508`. -/
structure MixedTreeCoefficients (S : MixedSpec) where
  amplitude : ℝ
  amplitude_positive : 0 < amplitude
  amplitude_inside : 16 * amplitude < S.profileRadius
  inputRadius : ℝ
  input_positive : 0 < inputRadius
  input_inside : 16 * inputRadius < S.stateRadius
  parameterRadius : ℝ
  parameter_positive : 0 < parameterRadius
  parameter_inside : 16 * parameterRadius < S.parameterRadius
  ratio : ℝ
  ratio_positive : 0 < ratio
  ratio_small : ratio < 1
  majorant : OrderedMixedTree S → ℝ
  majorant_nonnegative : ∀ T, 0 ≤ majorant T
  analytic : ∀ T : OrderedMixedTree S, AnalyticOnNhd ℂ T.weight
    (mixedCoefficientBox S (4 * amplitude) (4 * inputRadius) (4 * parameterRadius))
  majorizes : ∀ T x, x ∈ mixedCoefficientBox S
    (4 * amplitude) (4 * inputRadius) (4 * parameterRadius) →
    ‖T.weight x‖ * (1 + 4 / S.fastLower) ^ T.eventCount ≤ majorant T
  summable : Summable (fun T => majorant T / (T.eventCount.factorial : ℝ))
  geometric : ∀ M : ℕ, (∑' T : OrderedMixedTree S,
    if T.mass = M then majorant T / (T.eventCount.factorial : ℝ) else 0) ≤ ratio ^ M
  real_expansion : ∀ (a : ℕ) (K : ScalarKernel a) (C : MixedCertificate K S),
    C.amplitude ≤ amplitude → C.inputRadius ≤ inputRadius → C.parameterSlack ≤ parameterRadius →
    ∀ x ∈ K.domain,
    let (L, W, _, _, _, _) := C.layout x
    HasSum (fun T : OrderedMixedTree S => T.term (L : ℂ) (W : ℂ) (mixedKernelPoint C x))
      ((K.transfer x : ℂ) - mixedFreeOutput S (W : ℂ) (mixedKernelPoint C x))
