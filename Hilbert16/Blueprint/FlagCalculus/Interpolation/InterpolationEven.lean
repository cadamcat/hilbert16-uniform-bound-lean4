import Mathlib.Analysis.Complex.Trigonometric
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems

/-!
# `interpolationEven`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Interpolation`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {n : ℕ} {b : Space n}

/-- The first even and odd correction degrees strictly above the preserved
jet order. Source: 04-calculus.tex:729–741. -/
def interpolationEven (r : ℕ) : ℕ := 2 * ((r + 2) / 2)
