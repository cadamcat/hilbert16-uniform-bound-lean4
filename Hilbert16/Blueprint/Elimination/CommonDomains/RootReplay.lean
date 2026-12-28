import Hilbert16.Blueprint.Elimination.CommonDomains.RootCenter
import Hilbert16.Blueprint.Elimination.CommonDomains.RootPerturbation
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems

/-!
# `RootReplay`

One declaration of `Hilbert16.Blueprint.Elimination.CommonDomains`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

/-- The reconstructed analytic root on the chosen common source ball. Both
the root comparison and bounds on the actual reconstructed root are recorded.
Source: `05-elimination.tex:539–571`. -/
structure RootReplay {n p k a e c : ℕ} {b d : ℕ → ℕ} {r : NumericalWidth}
    (C : RootCenter n p k a e c b d r) {T : ℕ} (H : RootPerturbation C T)
    (q : ℕ) (sourceRadius unknownRadius constant : ℝ) (accuracy : ℕ)
    (derivativeExponent : ℕ → ℕ) where
  branch : Space n → Space p
  analytic : AnalyticOnNhd ℝ branch (Metric.ball (C.anchor q) sourceRadius)
  domain : ∀ x ∈ Metric.ball (C.anchor q) sourceRadius,
    Fin.append x (branch x) ∈ H.domain q
  equation : ∀ x ∈ Metric.ball (C.anchor q) sourceRadius,
    H.field q (Fin.append x (branch x)) = 0
  inside_trial_tube : ∀ x ∈ Metric.ball (C.anchor q) sourceRadius,
    ‖branch x - C.root q x‖ < unknownRadius
  unique : ∀ x ∈ Metric.ball (C.anchor q) sourceRadius, ∀ v,
    ‖v - C.root q x‖ ≤ unknownRadius →
    H.field q (Fin.append x v) = 0 → v = branch x
  comparison : ∀ j, j ≤ k → ∀ x ∈ Metric.ball (C.anchor q) sourceRadius,
    ‖iteratedFDeriv ℝ j (fun y => branch y - C.root q y) x‖ ≤
      constant * r.value q ^ accuracy
  actual_bounds : ∀ j, 1 ≤ j → j ≤ k → ∀ x ∈ Metric.ball (C.anchor q) sourceRadius,
    ‖iteratedFDeriv ℝ j branch x‖ ≤ constant * (r.value q ^ derivativeExponent j)⁻¹
  jacobian_regular : ∀ x ∈ Metric.ball (C.anchor q) sourceRadius,
    ∃ J : Space p ≃L[ℝ] Space p,
      fderiv ℝ (fun v => H.field q (Fin.append x v)) (branch x) =
        J.toContinuousLinearMap ∧
      ‖J.symm.toContinuousLinearMap‖ ≤ constant * (r.value q ^ c)⁻¹
