import Mathlib.Analysis.Complex.Trigonometric
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationBump
import Hilbert16.Blueprint.PacketTests

/-!
# `interpolationBasis`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Interpolation`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {n : ℕ} {b : Space n}

def interpolationBasis (c c₀ u : ℝ) (a : ℕ) (z : ℂ) : ℂ :=
  interpolationBump c₀ u z * Complex.tanh ((c : ℂ) * (z - (u : ℂ))) ^ a
