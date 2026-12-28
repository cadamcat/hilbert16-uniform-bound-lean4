import Hilbert16.Blueprint.Controls
set_option autoImplicit false

namespace Hilbert16.Blueprint

/-- A vertical projection onto a right half-plane has the same real-part
gate. Extract its witness and simplify the real part of the complex line.
Source: 02-flags.tex:352–364,366–407. -/
theorem halfplane_projection_realPart (s u : ℝ)
    (h : ∃ v : ℝ, (u : ℂ) + Complex.I * v ∈ {z : ℂ | s < z.re}) : s < u := by
  rcases h with ⟨v, hv⟩
  simpa using hv

end Hilbert16.Blueprint
