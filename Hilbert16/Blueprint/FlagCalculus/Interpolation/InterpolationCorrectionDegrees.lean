import Mathlib.Analysis.Complex.Trigonometric
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationEven
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationOdd
import Hilbert16.Blueprint.PacketTests

/-!
# `interpolation_correction_degrees`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Interpolation`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {n : ℕ} {b : Space n}

theorem interpolation_correction_degrees (r : ℕ) :
    r < interpolationEven r ∧ interpolationEven r ≤ r + 2 ∧
      r < interpolationOdd r ∧ interpolationOdd r ≤ r + 2 := by
  dsimp [interpolationEven, interpolationOdd]
  omega
