import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.FramedDiagonalRates
import Hilbert16.TerminalModels.CoordinateEuler
/-!
# Center values of the diagonal at box rates

At a center with vanishing rate-weighted coordinates the Euler direction is
zero, so the diagonal identity gives `R c = 0` and `f c = λ H c` once the
time exponent is nonzero. This is the center clause of the nonzero-exponent
diagonal.
Source: 10-terminal.tex:266–280.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalModels Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The diagonal package at a center has vanishing resonance and the exact
center identity. -/
theorem framed_diagonal_center_values
    {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε)
    (f : Space N.profiles.count → ℝ)
    (c : Space N.profiles.count)
    (hf : AnalyticAt ℝ f c)
    (hc : ∀ j, (N.profiles.clockPower j : ℝ) * c j = 0)
    (hlam : N.clockPower ≠ 0) :
    ∃ H R : Space N.profiles.count → ℝ,
      AnalyticAt ℝ H c ∧ AnalyticAt ℝ R c ∧
      (∀ᶠ x in 𝓝 c,
        f x = (N.clockPower : ℝ) * H x +
          fderiv ℝ H x
            (eulerDirection (fun j => (N.profiles.clockPower j : ℝ)) x) +
          R x ∧
        fderiv ℝ R x
            (eulerDirection (fun j => (N.profiles.clockPower j : ℝ)) x) =
          -(N.clockPower : ℝ) * R x) ∧
      (N.clockPower = 0 → H c = 0) ∧
      R c = 0 ∧ f c = (N.clockPower : ℝ) * H c := by
  obtain ⟨H, R, hH, hR, hid, hHz⟩ :=
    framed_diagonal_decomposition_at_rates N f c hf hc
  have hlamR : (N.clockPower : ℝ) ≠ 0 := by exact_mod_cast hlam
  have hdir : eulerDirection (fun j => (N.profiles.clockPower j : ℝ)) c = 0 :=
    funext hc
  have hpair := hid.self_of_nhds
  have hRc : R c = 0 := by
    have h2 := hpair.2
    rw [hdir, map_zero] at h2
    have h3 : (N.clockPower : ℝ) * R c = 0 := by simpa using h2.symm
    exact (mul_eq_zero.mp h3).resolve_left hlamR
  have hfc : f c = (N.clockPower : ℝ) * H c := by
    simpa [hdir, map_zero, hRc] using hpair.1
  exact ⟨H, R, hH, hR, hid, hHz, hRc, hfc⟩

end Hilbert16.BoxKernels

#print axioms Hilbert16.BoxKernels.framed_diagonal_center_values
