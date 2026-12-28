import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.Interpolant
noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Hilbert16.Blueprint

/-- On the real line the exponential interpolant is real. -/
theorem expInterpolant_real {n : ℕ} (b x : Space n) (δ a u : ℝ) :
    expInterpolant b x δ a u =
      fun j => ((b j + (x j - b j) * Real.exp (-(δ * (u - a)) ^ 2) : ℝ) : ℂ) := by
  funext j
  simp [expInterpolant]

end Hilbert16.OneRateLayers.PathSupply
