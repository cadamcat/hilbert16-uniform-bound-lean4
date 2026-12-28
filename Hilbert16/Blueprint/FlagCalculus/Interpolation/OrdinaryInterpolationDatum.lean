import Mathlib.Analysis.Complex.Trigonometric
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems

/-!
# `OrdinaryInterpolationDatum`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Interpolation`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {n : ℕ} {b : Space n}

/-- Finite real jets and the actual proposed complex trial input.
The target is compared to these specified jets, before interpolation.
Source: 04-calculus.tex:695–709. -/
structure OrdinaryInterpolationDatum (Q : OrdinaryInterpolationRequest n b) where
  anchor : ℝ
  height : ℝ
  height_ne : height ≠ 0
  jet : ℕ → Space n
  value_room : (fun j => (jet 0 j : ℂ)) ∈ Q.room.smaller
  target : ComplexSpace n
  target_error : ‖target - (fun j =>
    ∑ a ∈ Finset.range (Q.matchOrder + 1),
      (Complex.I * (height : ℂ)) ^ a / (a.factorial : ℂ) * (jet a j : ℂ))‖ ≤
        Q.targetError * |height| ^ Q.errorOrder
