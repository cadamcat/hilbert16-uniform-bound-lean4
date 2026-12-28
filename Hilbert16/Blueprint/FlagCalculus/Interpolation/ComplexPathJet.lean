import Mathlib.Analysis.Complex.Trigonometric
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems

/-!
# `complexPathJet`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Interpolation`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {n : ℕ} {b : Space n}

def complexPathJet (a : ℕ) (f : ℂ → ℂ) : ℂ → ℂ :=
  ((fun g : ℂ → ℂ => deriv g)^[a]) f
