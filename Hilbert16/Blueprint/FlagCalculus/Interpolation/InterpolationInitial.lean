import Mathlib.Analysis.Complex.Trigonometric
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationBasis
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationBump
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems

/-!
# `interpolationInitial`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Interpolation`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {n : ℕ} {b : Space n}

/-- The initial finite triangular jet match, with the value offset carried
separately by the broad bump. Source: 04-calculus.tex:711–727. -/
def interpolationInitial {Q : OrdinaryInterpolationRequest n b}
    (D : OrdinaryInterpolationDatum Q) (c c₀ : ℝ) (coeff : ℕ → Space n)
    (z : ℂ) : ComplexSpace n := fun j =>
  (b j : ℂ) + interpolationBump c₀ D.anchor z * ((D.jet 0 j - b j : ℝ) : ℂ) +
    ∑ a ∈ Finset.range (Q.matchOrder + 1),
      if a = 0 then 0 else (coeff a j : ℂ) * interpolationBasis c c₀ D.anchor a z
