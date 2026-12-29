import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Hilbert16.Blueprint.Elimination.CommonDomains.RootTube
import Hilbert16.EliminationNumerics.Blocks
import Hilbert16.EliminationNumerics.InverseDerivatives
import Hilbert16.EliminationNumerics.LocalInverse
/-!
# The graph map of a perturbed implicit equation

For a center root `R` of `Φ(x, v) = 0` and a perturbed field `Ψ`, the map
`G(x, v) = (x, Ψ(x, v))` has an explicit block inverse for its Jacobian at
`(x₀, R x₀)` once the unknown block of `DΨ` is close to the center Jacobian.
All quantities are explicit real numbers here; the power-law dependence on a
numerical width is imposed later.
-/

noncomputable section

namespace Hilbert16.EliminationNumerics

open Set Filter Metric ContinuousLinearMap
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {n p : ℕ}

/-- An operator close to an invertible one is invertible, with a doubled inverse bound. -/
theorem exists_equiv_of_near {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (J : E ≃L[ℝ] E) (N : E →L[ℝ] E) {l δ : ℝ}
    (hJ : ‖(J.symm : E →L[ℝ] E)‖ ≤ l) (hN : ‖N - (J : E →L[ℝ] E)‖ ≤ δ) (hlδ : l * δ ≤ 1 / 2) :
    ∃ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) = N ∧ ‖(e.symm : E →L[ℝ] E)‖ ≤ 2 * l := by
  set M := (J.symm : E →L[ℝ] E) ∘L N
  have hM : ‖M - 1‖ ≤ 1 / 2 := by
    have : M - 1 = (J.symm : E →L[ℝ] E) ∘L (N - (J : E →L[ℝ] E)) := by
      ext v; simp [M]
    rw [this]
    calc _ ≤ ‖(J.symm : E →L[ℝ] E)‖ * ‖N - (J : E →L[ℝ] E)‖ := opNorm_comp_le _ _
      _ ≤ l * δ := mul_le_mul hJ hN (norm_nonneg _) (le_trans (norm_nonneg _) hJ)
      _ ≤ 1 / 2 := hlδ
  have h2 := norm_inverse_le_two hM
  obtain ⟨eM, heM⟩ := isInvertible_of_norm_sub_one_lt (lt_of_le_of_lt hM (by norm_num))
  have hNe : N = (J : E →L[ℝ] E) ∘L (eM : E →L[ℝ] E) := by
    rw [heM]; ext v; simp [M]
  refine ⟨eM.trans J, by rw [hNe]; rfl, ?_⟩
  have hs : ((eM.trans J).symm : E →L[ℝ] E) =
      (eM.symm : E →L[ℝ] E) ∘L (J.symm : E →L[ℝ] E) := rfl
  rw [hs]
  have h2' : ‖(eM.symm : E →L[ℝ] E)‖ ≤ 2 := by
    rw [← inverse_equiv, heM]; exact h2
  calc _ ≤ ‖(eM.symm : E →L[ℝ] E)‖ * ‖(J.symm : E →L[ℝ] E)‖ := opNorm_comp_le _ _
    _ ≤ 2 * l := mul_le_mul h2' hJ (norm_nonneg _) zero_le_two

/-- Explicit hypotheses for one regular root replay. -/
structure ReplayInput (n p K : ℕ) where
  x₀ : Space n
  root : Space n → Space p
  Φ : Space (n + p) → Space p
  Ψ : Space (n + p) → Space p
  domΦ : Set (Space (n + p))
  domΨ : Set (Space (n + p))
  domΦ_open : IsOpen domΦ
  domΨ_open : IsOpen domΨ
  Φ_analytic : AnalyticOnNhd ℝ Φ domΦ
  Ψ_analytic : AnalyticOnNhd ℝ Ψ domΨ
  Sx : ℝ
  Su : ℝ
  Sx_pos : 0 < Sx
  Su_pos : 0 < Su
  root_analytic : AnalyticOnNhd ℝ root (ball x₀ Sx)
  tubeΦ : rootTube x₀ root Sx Su ⊆ domΦ
  tubeΨ : rootTube x₀ root Sx Su ⊆ domΨ
  root_eq : ∀ x ∈ ball x₀ Sx, Φ (Fin.append x (root x)) = 0
  J : Space n → (Space p ≃L[ℝ] Space p)
  J_eq : ∀ x ∈ ball x₀ Sx,
    fderiv ℝ (fun v => Φ (Fin.append x v)) (root x) = (J x : Space p →L[ℝ] Space p)
  lJ : ℝ
  ΛΦ : ℝ
  ΛR : ℝ
  ε : ℝ
  lJ_ge : 1 ≤ lJ
  ΛΦ_ge : 1 ≤ ΛΦ
  ΛR_ge : 1 ≤ ΛR
  ε_pos : 0 < ε
  J_bound : ∀ x ∈ ball x₀ Sx, ‖((J x).symm : Space p →L[ℝ] Space p)‖ ≤ lJ
  Φ_bound : ∀ j, 1 ≤ j → j ≤ K → ∀ z ∈ rootTube x₀ root Sx Su,
    ‖iteratedFDeriv ℝ j Φ z‖ ≤ ΛΦ
  R_bound : ∀ j, 1 ≤ j → j ≤ K → ∀ x ∈ ball x₀ Sx, ‖iteratedFDeriv ℝ j root x‖ ≤ ΛR
  E_bound : ∀ j, j ≤ K → ∀ z ∈ rootTube x₀ root Sx Su,
    ‖iteratedFDeriv ℝ j (fun y => Ψ y - Φ y) z‖ ≤ ε

namespace ReplayInput

variable {K : ℕ} (I : ReplayInput n p K)

end ReplayInput

end Hilbert16.EliminationNumerics
