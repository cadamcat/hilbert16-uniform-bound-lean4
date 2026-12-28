import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.Systems

/-!
# `RealOrdinaryBranch`

One declaration of `Hilbert16.Blueprint.FlagCalculus.RealImplicit`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

/-- The real branch is an actual independent analytic map, with uniform
regular inverse, contraction uniqueness, and its exact first derivative.
No complex continuation is included in this record.
Source: 04-calculus.tex:675–687,943–953. -/
structure RealOrdinaryBranch {p q : ℕ} (P : RealRegularImplicitProblem p q) where
  value : Space p → Space q
  analytic : AnalyticOnNhd ℝ value P.sourceDomain
  smooth : ContDiffOn ℝ ⊤ value P.sourceDomain
  inside : ∀ y ∈ P.sourceDomain, value y ∈ Metric.closedBall P.root (P.radius / 2)
  equation : ∀ y ∈ P.sourceDomain, P.equation (Fin.append y (value y)) = 0
  unique : ∀ y ∈ P.sourceDomain, ∀ x ∈ Metric.closedBall P.root P.radius,
    P.equation (Fin.append y x) = 0 → x = value y
  correction : ∀ y ∈ P.sourceDomain,
    ‖value y - P.root‖ ≤ 2 * ‖P.linearization.symm (P.equation (Fin.append y P.root))‖
  jacobian : Space p → (Space q ≃L[ℝ] Space q)
  actual_jacobian : ∀ y ∈ P.sourceDomain,
    fderiv ℝ (fun x => P.equation (Fin.append y x)) (value y) =
      (jacobian y).toContinuousLinearMap
  inverse_bound : ∀ y ∈ P.sourceDomain,
    ‖(jacobian y).symm.toContinuousLinearMap‖ ≤ 2 * ‖P.linearization.symm.toContinuousLinearMap‖
  first_derivative : ∀ y ∈ P.sourceDomain,
    fderiv ℝ value y = -(jacobian y).symm.toContinuousLinearMap.comp
      (fderiv ℝ (fun z => P.equation (Fin.append z (value y))) y)
