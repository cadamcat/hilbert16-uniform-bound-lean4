import Mathlib.Analysis.Complex.Trigonometric
import Hilbert16.Blueprint.PacketTests

/-!
# `interpolationOdd`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Interpolation`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {n : ℕ} {b : Space n}

def interpolationOdd (r : ℕ) : ℕ := 2 * ((r + 1) / 2) + 1
