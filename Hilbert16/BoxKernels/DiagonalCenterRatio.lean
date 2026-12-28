import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.DiagonalCenterValues
import Hilbert16.TerminalModels.CoordinateEuler
/-!
# Diagonal center ratio at box rates

From the center identity `f c = λ H c` with nonzero time exponent, the
diagonal value at the center is the ratio `H c = f c / λ`. Together with
the pinned transverse constant this identifies the diagonal's center value
once the transverse function is set up.
Source: 10-terminal.tex:266–280.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalModels Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The diagonal value at the center is the center ratio. -/
theorem framed_diagonal_center_ratio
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
      R c = 0 ∧ f c = (N.clockPower : ℝ) * H c ∧
      H c = f c / (N.clockPower : ℝ) := by
  obtain ⟨H, R, hH, hR, hid, hHz, hRc, hfc⟩ :=
    framed_diagonal_center_values N f c hf hc hlam
  have hlamR : (N.clockPower : ℝ) ≠ 0 := by exact_mod_cast hlam
  have hHc : H c = f c / (N.clockPower : ℝ) := by
    rw [eq_div_iff_mul_eq hlamR, mul_comm]
    exact hfc.symm
  exact ⟨H, R, hH, hR, hid, hHz, hRc, hfc, hHc⟩

end Hilbert16.BoxKernels

#print axioms Hilbert16.BoxKernels.framed_diagonal_center_ratio
