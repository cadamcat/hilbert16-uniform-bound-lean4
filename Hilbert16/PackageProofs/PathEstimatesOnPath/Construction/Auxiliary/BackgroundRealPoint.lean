import Hilbert16.Blueprint.Controls
set_option autoImplicit false

noncomputable section

namespace Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Auxiliary

open Hilbert16.Blueprint

/-- A real domain point supplies the projection witness with imaginary part
zero. Apply the wider bound without changing its constant or order.
Source: 02-flags.tex:352–364. -/
theorem ControlledBackground.realJetBound_at_real {N : ℕ} (B : ControlledBackground N)
    (a : ℕ) (ha : a ≤ N + 1) (u : ℝ) (hu : (u : ℂ) ∈ B.domain) :
    ‖realJet a B.reference u‖ ≤ B.constant := by
  exact B.real_jet_bound a ha u ⟨0, by simpa using hu⟩

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Auxiliary
