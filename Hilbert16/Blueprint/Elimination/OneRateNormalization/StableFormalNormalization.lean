import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalArray
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalEquations
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableSlowBox
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableSlowPoint
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `StableFormalNormalization`

One declaration of `Hilbert16.Blueprint.Elimination.OneRateNormalization`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

/-- Actual stable graph/fiber coefficients, with one summable state-disk
majorant for ALL fiber degrees at each slow order. No numerical large
clock or integration anchor is a recursion datum.
Source: `07-regular.tex:205–219,305–332`. -/
structure StableFormalNormalization (S : StableSpec) where
  timeRadius : ℝ
  time_positive : 0 < timeRadius
  time_inside : 8 * timeRadius < S.timeSlack
  parameterRadius : ℝ
  parameter_positive : 0 < parameterRadius
  parameter_inside : 8 * parameterRadius < S.parameterRadius
  fiberRadius : ℝ
  fiber_positive : 0 < fiberRadius
  fiber_inside : 8 * fiberRadius < S.stateRadius
  transform : StableFormalArray S
  slope : ℕ → StableSlowPoint S → ℂ
  equations : StableFormalEquations S (stableSlowBox S (4 * timeRadius) (4 * parameterRadius))
    transform slope
  analytic : ∀ j m, AnalyticOnNhd ℂ (transform j m)
    (stableSlowBox S (4 * timeRadius) (4 * parameterRadius))
  slope_analytic : ∀ j, AnalyticOnNhd ℂ (slope j)
    (stableSlowBox S (4 * timeRadius) (4 * parameterRadius))
  unique : ∀ T b, StableFormalEquations S (stableSlowBox S (4 * timeRadius) (4 * parameterRadius))
    T b → ∀ j m x, x ∈ stableSlowBox S (4 * timeRadius) (4 * parameterRadius) →
      T j m x = transform j m x ∧ b j x = slope j x
  constant : ℝ
  constant_positive : 0 < constant
  majorant : ℕ → ℕ → ℝ
  majorant_nonnegative : ∀ j m, 0 ≤ majorant j m
  majorizes : ∀ j m x, x ∈ stableSlowBox S (4 * timeRadius) (4 * parameterRadius) →
    ‖transform j m x‖ ≤ majorant j m
  summable : ∀ j, Summable (fun m => majorant j m * fiberRadius ^ m)
  gevrey : ∀ j, (∑' m, majorant j m * fiberRadius ^ m) ≤
    constant ^ (j + 1) * (j.factorial : ℝ)
  slope_gevrey : ∀ j x, x ∈ stableSlowBox S (4 * timeRadius) (4 * parameterRadius) →
    ‖slope j x‖ ≤ constant ^ (j + 1) * (j.factorial : ℝ)
