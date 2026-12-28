import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems

/-!
# `RealRegularImplicitProblem`

One declaration of `Hilbert16.Blueprint.FlagCalculus.RealImplicit`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

/-- Numerical real implicit data after the ordinary limiting equation's
Jacobian and residual have been controlled on a smaller real room.
Every point of the closed unknown ball lies in the actual analytic domain.
Source: 04-calculus.tex:675–687. -/
structure RealRegularImplicitProblem (p q : ℕ) where
  sourceDomain : Set (Space p)
  source_open : IsOpen sourceDomain
  sourcePoint : Space p
  source_contains : sourcePoint ∈ sourceDomain
  root : Space q
  radius : ℝ
  radius_positive : 0 < radius
  equation : Space (p + q) → Space q
  ambient : Set (Space (p + q))
  ambient_open : IsOpen ambient
  analytic : AnalyticOnNhd ℝ equation ambient
  full_room : ∀ y ∈ sourceDomain, ∀ x ∈ Metric.closedBall root radius,
    Fin.append y x ∈ ambient
  linearization : Space q ≃L[ℝ] Space q
  derivative_close : ∀ y ∈ sourceDomain, ∀ x ∈ Metric.closedBall root radius,
    ‖ContinuousLinearMap.id ℝ (Space q) - linearization.symm.toContinuousLinearMap.comp
      (fderiv ℝ (fun v => equation (Fin.append y v)) x)‖ ≤ (1 / 2 : ℝ)
  residual_small : ∀ y ∈ sourceDomain,
    ‖linearization.symm (equation (Fin.append y root))‖ ≤ radius / 4
