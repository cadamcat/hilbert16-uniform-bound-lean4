import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.Center
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeTrial

/-!
# `ComplexTubeRoot`

One declaration of `Hilbert16.Blueprint.FlagCalculus.ComplexTubes`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

/-- Actual independently smooth roots, their regular real Jacobians and
uniqueness on the entire comparison tube. The residual comparison applies
at arbitrary two trial points, rather than just at a selected center.
Source: 04-calculus.tex:889–939,943–953,978–985. -/
structure ComplexTubeRoot {p q N : ℕ} {P : ComplexTubeEquation p q}
    (T : ComplexTubeTrial P N) where
  value : ComplexSpace p → ComplexSpace q
  /-- All finite independent derivatives on the comparison room.
  Source: 04-calculus.tex:223–228,825–855,889–925. -/
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) value P.sourceDomain
  holomorphic : AnalyticOnNhd ℂ value P.firstDomain
  inside : ∀ y ∈ P.sourceDomain, ‖value y - T.center y‖ ≤ T.constant * |T.height y| ^ N
  room : ∀ y ∈ P.sourceDomain, (y, value y) ∈ P.tube
  equation : ∀ y ∈ P.sourceDomain, P.equation (y, value y) = 0
  unique : ∀ y ∈ P.sourceDomain, ∀ x, (y, x) ∈ P.tube →
    P.equation (y, x) = 0 → x = value y
  residual_comparison : ∀ y ∈ P.sourceDomain, ∀ x z,
    (y, x) ∈ P.tube → (y, z) ∈ P.tube →
    ‖x - z‖ ≤ 2 * ‖P.linearization.symm (P.equation (y, x) - P.equation (y, z))‖
  jacobian : ComplexSpace p → (ComplexSpace q ≃L[ℝ] ComplexSpace q)
  actual_jacobian : ∀ y ∈ P.sourceDomain,
    fderiv ℝ (fun x => P.equation (y, x)) (value y) = (jacobian y).toContinuousLinearMap
  inverse_bound : ∀ y ∈ P.sourceDomain,
    ‖(jacobian y).symm.toContinuousLinearMap‖ ≤ 2 * ‖P.linearization.symm.toContinuousLinearMap‖
  first_derivative : ∀ y ∈ P.sourceDomain,
    fderiv ℝ value y = -(jacobian y).symm.toContinuousLinearMap.comp
      (fderiv ℝ (fun z => P.equation (z, value y)) y)
