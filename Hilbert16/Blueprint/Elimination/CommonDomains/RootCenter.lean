import Hilbert16.Blueprint.Elimination.CommonDomains.RootTube
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems

/-!
# `RootCenter`

One declaration of `Hilbert16.Blueprint.Elimination.CommonDomains`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

/-- A family member's actual center root with preassigned power exponents.
The finite derivative request includes spare derivatives for contraction and
implicit differentiation. Source: `05-elimination.tex:419–428,475–492,520–550`. -/
structure RootCenter (n p k a e c : ℕ) (b d : ℕ → ℕ) (r : NumericalWidth) where
  anchor : ℕ → Space n
  sourceConstant : ℝ
  sourceConstant_positive : 0 < sourceConstant
  unknownConstant : ℝ
  unknownConstant_positive : 0 < unknownConstant
  root : ℕ → Space n → Space p
  root_analytic : ∀ q, AnalyticOnNhd ℝ (root q)
    (Metric.ball (anchor q) (sourceConstant * r.value q ^ a))
  field : ℕ → Space (n + p) → Space p
  domain : ℕ → Set (Space (n + p))
  domain_open : ∀ q, IsOpen (domain q)
  field_analytic : ∀ q, AnalyticOnNhd ℝ (field q) (domain q)
  tube_inside : ∀ q,
    rootTube (anchor q) (root q) (sourceConstant * r.value q ^ a)
      (unknownConstant * r.value q ^ e) ⊆ domain q
  root_equation : ∀ q x,
    x ∈ Metric.ball (anchor q) (sourceConstant * r.value q ^ a) →
      field q (Fin.append x (root q x)) = 0
  jacobian : ℕ → Space n → (Space p ≃L[ℝ] Space p)
  jacobian_identity : ∀ q x,
    x ∈ Metric.ball (anchor q) (sourceConstant * r.value q ^ a) →
      fderiv ℝ (fun v => field q (Fin.append x v)) (root q x) =
        (jacobian q x).toContinuousLinearMap
  constant : ℝ
  constant_positive : 0 < constant
  inverse_bound : ∀ q x,
    x ∈ Metric.ball (anchor q) (sourceConstant * r.value q ^ a) →
      ‖(jacobian q x).symm.toContinuousLinearMap‖ ≤ constant * (r.value q ^ c)⁻¹
  field_bound : ∀ q j, 1 ≤ j → j ≤ max k 2 + 1 → ∀ z,
    z ∈ rootTube (anchor q) (root q) (sourceConstant * r.value q ^ a)
      (unknownConstant * r.value q ^ e) →
        ‖iteratedFDeriv ℝ j (field q) z‖ ≤ constant * (r.value q ^ b j)⁻¹
  root_bound : ∀ q j, 1 ≤ j → j ≤ max k 2 + 1 → ∀ x,
    x ∈ Metric.ball (anchor q) (sourceConstant * r.value q ^ a) →
      ‖iteratedFDeriv ℝ j (root q) x‖ ≤ constant * (r.value q ^ d j)⁻¹
