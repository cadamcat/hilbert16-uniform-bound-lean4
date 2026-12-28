import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Hilbert16.TerminalModels.StateEuler
/-! # Joint analytic division by a state coordinate -/

noncomputable section

namespace Hilbert16.TerminalModels

open scoped Topology
open Filter

universe u

variable {𝕜 : Type u} [RCLike 𝕜] {n : ℕ}

/-- Vanishing on the whole zero-state slice removes the apparent pole in
division by that state, jointly with all ordinary arguments. The value of
the resulting analytic factor is the actual state derivative at the origin.
Source: 10-terminal.tex:199–211. -/
theorem analytic_state_factor (f : (Fin n → 𝕜) → 𝕜) (j : Fin n)
    (hf : AnalyticAt 𝕜 f 0)
    (hzero : ∀ᶠ x in 𝓝 0, f (zeroState j x) = 0) :
    ∃ u : (Fin n → 𝕜) → 𝕜, AnalyticAt 𝕜 u 0 ∧
      (∀ᶠ x in 𝓝 0, f x = x j * u x) ∧
      u 0 = fderiv 𝕜 f 0 (Pi.single j 1) := by
  obtain ⟨H, hH, hslice, hidentity⟩ := analytic_state_euler_primitive f j hf hzero
  let u := fun x => fderiv 𝕜 H x (Pi.single j 1)
  let L : ((Fin n → 𝕜) →L[𝕜] 𝕜) →L[𝕜] 𝕜 :=
    ContinuousLinearMap.apply 𝕜 𝕜 (Pi.single j 1 : Fin n → 𝕜)
  have hu : AnalyticAt 𝕜 u 0 := (L.analyticAt _).comp hH.fderiv
  refine ⟨u, hu, hidentity, ?_⟩
  have hd := ((ContinuousLinearMap.proj j : (Fin n → 𝕜) →L[𝕜] 𝕜).hasFDerivAt).mul
    hu.differentiableAt.hasFDerivAt
  have heq : fderiv 𝕜 f 0 = fderiv 𝕜 (fun x : Fin n → 𝕜 => x j * u x) 0 :=
    Filter.EventuallyEq.fderiv_eq hidentity
  rw [heq]
  change u 0 = fderiv 𝕜 (((ContinuousLinearMap.proj j :
    (Fin n → 𝕜) →L[𝕜] 𝕜) : (Fin n → 𝕜) → 𝕜) * u) 0 (Pi.single j 1)
  rw [hd.fderiv]
  simp [ContinuousLinearMap.smul_apply, u]

#print axioms analytic_state_factor

end Hilbert16.TerminalModels
