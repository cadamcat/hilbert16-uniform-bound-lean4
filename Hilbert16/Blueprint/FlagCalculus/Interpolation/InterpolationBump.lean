import Mathlib.Analysis.Complex.Trigonometric
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems

/-!
# `interpolationBump`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Interpolation`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {n : ℕ} {b : Space n}

/-- The actual decaying value bump and finite jet basis.
Source: 04-calculus.tex:711–727. -/
def interpolationBump (c₀ u : ℝ) (z : ℂ) : ℂ :=
  1 - Complex.tanh ((c₀ : ℂ) * (z - (u : ℂ))) ^ 2
