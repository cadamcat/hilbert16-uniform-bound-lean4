import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.Controls

/-!
# `ComplexTubeEquation`

One declaration of `Hilbert16.Blueprint.FlagCalculus.ComplexTubes`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

/-- An actual square equation on the already identified old graph. The
comparison tube and limiting real linearization precede working accuracy.
Analyticity is required only over the first-band source domain.
Source: 04-calculus.tex:825–855,889–925. -/
structure ComplexTubeEquation (p q : ℕ) where
  sourceDomain : Set (ComplexSpace p)
  source_open : IsOpen sourceDomain
  sourcePoint : ComplexSpace p
  source_contains : sourcePoint ∈ sourceDomain
  tube : Set (ComplexSpace p × ComplexSpace q)
  tube_open : IsOpen tube
  fiber_convex : ∀ y ∈ sourceDomain, Convex ℝ {x | (y, x) ∈ tube}
  equation : (ComplexSpace p × ComplexSpace q) → ComplexSpace q
  /-- All finite independent derivatives on the comparison room.
  Source: 04-calculus.tex:223–228,825–855,889–925. -/
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) equation tube
  firstDomain : Set (ComplexSpace p)
  first_open : IsOpen firstDomain
  first_source : firstDomain ⊆ sourceDomain
  holomorphic : AnalyticOnNhd ℂ equation {z | z ∈ tube ∧ z.1 ∈ firstDomain}
  linearization : ComplexSpace q ≃L[ℝ] ComplexSpace q
  derivative_close : ∀ y ∈ sourceDomain, ∀ x, (y, x) ∈ tube →
    ‖ContinuousLinearMap.id ℝ (ComplexSpace q) - linearization.symm.toContinuousLinearMap.comp
      (fderiv ℝ (fun v => equation (y, v)) x)‖ ≤ (1 / 2 : ℝ)
