import Hilbert16.TerminalModels.AnalyticStateFactor
import Hilbert16.TerminalModels.SimpleLinearizer
import Hilbert16.TerminalModels.StateEuler
/-! # Exact linearization of joint analytic scalar fields near a simple root -/

noncomputable section

namespace Hilbert16.TerminalModels

open scoped Topology
open Filter

variable {n : ℕ}

/-- The regular analytic linearizer uses the actual derivative of the input
field on the full root slice. No factorization or linearizing coordinate is
assumed as input, and ordinary parameters remain joint analytic arguments.
Source: 10-terminal.tex:199–211. -/
theorem analytic_root_linearization (f : (Fin n → ℝ) → ℝ) (j : Fin n)
    (hf : AnalyticAt ℝ f 0)
    (hzero : ∀ᶠ x in 𝓝 0, f (zeroState j x) = 0)
    (hsimple : fderiv ℝ f 0 (Pi.single j 1) ≠ 0) :
    ∃ ψ : (Fin n → ℝ) → ℝ, AnalyticAt ℝ ψ 0 ∧
      (∀ x, ψ x = 0 ↔ x j = 0) ∧
      ∀ᶠ x in 𝓝 0,
        fderiv ℝ ψ x (Pi.single j 1) * f x =
          fderiv ℝ f (zeroState j x) (Pi.single j 1) * ψ x ∧
        fderiv ℝ ψ x (Pi.single j 1) ≠ 0 ∧
        (x j = 0 → fderiv ℝ ψ x (Pi.single j 1) = 1) := by
  obtain ⟨u, hu, hfactor, hu0⟩ := analytic_state_factor f j hf hzero
  obtain ⟨ψ, hψ, hψzero, hlinear⟩ := analytic_simple_root_linearizer u j hu (by
    rwa [hu0])
  have hrate : ∀ᶠ x in 𝓝 0, x j = 0 → fderiv ℝ f x (Pi.single j 1) = u x := by
    filter_upwards [Filter.EventuallyEq.fderiv (𝕜 := ℝ) hfactor,
      hu.eventually_analyticAt] with x hx hux
    intro hxzero
    rw [hx]
    have hp : HasFDerivAt (fun y : Fin n → ℝ => y j)
        (ContinuousLinearMap.proj j) x :=
      (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ).hasFDerivAt
    rw [fderiv_fun_mul (c := fun y : Fin n → ℝ => y j) (d := u)
      hp.differentiableAt hux.differentiableAt]
    simp [hxzero, hp.fderiv]
  have ht : Tendsto (zeroState (𝕜 := ℝ) j) (𝓝 0) (𝓝 0) := by
    simpa [zeroState] using (continuous_zeroState (𝕜 := ℝ) j).continuousAt.tendsto (x := 0)
  refine ⟨ψ, hψ, hψzero, ?_⟩
  filter_upwards [hlinear, hfactor, ht.eventually hrate] with x hx hfx hrx
  refine ⟨?_, hx.2⟩
  rw [hfx, hrx (by simp [zeroState])]
  exact hx.1

#print axioms analytic_root_linearization

end Hilbert16.TerminalModels
