import Hilbert16.OneRateLayers.PassageSetup
/-!
# The complex domain of comparable clocks

Source: `08-mixed.tex:209–343`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.OneRateLayers

/-- The complex domain of comparable clocks: `L` in a clock sector, `W/L` within `δ₀`
of the limiting ratio, and the real part of the detuning `W - c₀ L` below `δ₀ Re L` (so that
`Re W` is comparable to `Re L` even where `L` has a large imaginary part; the imaginary part
of the detuning is not bounded by `Re L`, `08-mixed.tex:217–246`). -/
def mixedComparableDomain (c₀ threshold slope δ₀ : ℝ) : Set (ℂ × ℂ) :=
  {p | p.1 ∈ clockSector threshold slope ∧ ‖p.2 / p.1 - (c₀ : ℂ)‖ < δ₀ ∧
    |(p.2 - (c₀ : ℂ) * p.1).re| < δ₀ * p.1.re}

end Hilbert16.MixedLayers
