import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalModels.AnalyticDiagonalParameters
import Hilbert16.TerminalModels.CoordinateEuler
/-!
# Diagonal decomposition at box rates

The general diagonal core needs no inert coordinate: any rates and any time
exponent decompose an analytic profile function. For a terminal box the
Euler rates are the profile clock powers and the time exponent is the box
clock power. (The inert-coordinate variant needs a zero-rate profile, which
boxes do not have.) The transverse function and the center stay explicit
inputs for the next leaf.
Source: 10-terminal.tex:266–280.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalModels Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The general diagonal decomposition at the rates of a box. -/
theorem framed_diagonal_decomposition_at_rates
    {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε)
    (f : Space N.profiles.count → ℝ)
    (c : Space N.profiles.count)
    (hf : AnalyticAt ℝ f c)
    (hc : ∀ j, (N.profiles.clockPower j : ℝ) * c j = 0) :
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
      (N.clockPower = 0 → H c = 0) :=
  analytic_diagonal_decomposition_at f c hf _ _ hc

end Hilbert16.BoxKernels

#print axioms Hilbert16.BoxKernels.framed_diagonal_decomposition_at_rates
