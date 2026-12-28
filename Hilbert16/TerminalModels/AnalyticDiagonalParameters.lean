import Mathlib.Analysis.Calculus.FDeriv.Add
import Hilbert16.TerminalModels.AnalyticDiagonalRealization
import Hilbert16.TerminalModels.CoordinateEuler
/-! # Joint ordinary-parameter neighborhoods for rational diagonal primitives -/

noncomputable section

namespace Hilbert16.TerminalModels

open scoped Topology
open Filter

universe u

variable {𝕜 : Type u} [RCLike 𝕜] {n : ℕ}

/-- Coordinates of weight zero may have arbitrary ordinary base values.
They remain joint analytic arguments throughout the diagonal construction. -/
theorem analytic_diagonal_decomposition_at (f : (Fin n → 𝕜) → 𝕜)
    (c : Fin n → 𝕜) (hf : AnalyticAt 𝕜 f c) (r : Fin n → ℚ) (lam : ℚ)
    (hc : ∀ j, (r j : 𝕜) * c j = 0) :
    ∃ H R : (Fin n → 𝕜) → 𝕜, AnalyticAt 𝕜 H c ∧ AnalyticAt 𝕜 R c ∧
      (∀ᶠ x in 𝓝 c,
        f x = (lam : 𝕜) * H x +
          fderiv 𝕜 H x (eulerDirection (fun j => (r j : 𝕜)) x) + R x ∧
        fderiv 𝕜 R x (eulerDirection (fun j => (r j : 𝕜)) x) = -(lam : 𝕜) * R x) ∧
      (lam = 0 → H c = 0) := by
  have htranslate : AnalyticAt 𝕜 (fun y : Fin n → 𝕜 => c + y) 0 :=
    analyticAt_const.add analyticAt_id
  have hshift : AnalyticAt 𝕜 (fun y => f (c + y)) 0 := by
    apply AnalyticAt.comp (g := f) (f := fun y : Fin n → 𝕜 => c + y)
    · simpa only [add_zero] using hf
    · exact htranslate
  obtain ⟨H₀, R₀, hH₀, hR₀, hidentity, hconstant⟩ :=
    analytic_diagonal_decomposition (fun y => f (c + y)) hshift r lam
  let H := fun x => H₀ (x - c)
  let R := fun x => R₀ (x - c)
  have hsubtract : AnalyticAt 𝕜 (fun x : Fin n → 𝕜 => x - c) c :=
    analyticAt_id.sub analyticAt_const
  have hH : AnalyticAt 𝕜 H c := by
    apply AnalyticAt.comp (g := H₀) (f := fun x : Fin n → 𝕜 => x - c)
    · simpa only [sub_self] using hH₀
    · exact hsubtract
  have hR : AnalyticAt 𝕜 R c := by
    apply AnalyticAt.comp (g := R₀) (f := fun x : Fin n → 𝕜 => x - c)
    · simpa only [sub_self] using hR₀
    · exact hsubtract
  refine ⟨H, R, hH, hR, ?_, ?_⟩
  · have htendsto : Tendsto (fun x : Fin n → 𝕜 => x - c) (𝓝 c) (𝓝 0) := by
      simpa only [sub_self] using hsubtract.continuousAt.tendsto
    filter_upwards [htendsto.eventually hidentity] with x hx
    have harg : c + (x - c) = x := by abel
    have hdir : eulerDirection (fun j => (r j : 𝕜)) (x - c) =
        eulerDirection (fun j => (r j : 𝕜)) x := by
      funext j
      simp [eulerDirection, mul_sub, hc j]
    dsimp only [H, R]
    simp only [fderiv_comp_sub]
    simpa only [harg, hdir] using hx
  · intro hlam
    simpa only [H, sub_self] using hconstant hlam

#print axioms analytic_diagonal_decomposition_at

end Hilbert16.TerminalModels
