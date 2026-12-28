import Hilbert16.AdditiveA.LateralParts
/-!
# Monotone legs in the lateral polygons

A leg from `p` to `p'` is admissible for the exponential kernel of rate
`ε k` with endpoint `w` if either it moves away from the starting vertex
`ε · factor · R` with bounded slope and ends at most `3 / 32` behind `w` in the
decaying direction, or it is short and stays at most `3 / 32` behind `w`.
Along an admissible leg the kernel `exp (ε k (w - γ))` integrates to at most
`4 e ^ (k / 8) / k` against `|dγ|`.
Source: `06-additive.tex:206–234`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set

/-- An admissible leg from `p` to `p'` for the endpoint `w` and the direction
sign `ε`. Source: `06-additive.tex:206–234`. -/
def LateralLeg (ε : ℝ) (w p p' : ℂ) : Prop :=
  (ε * (p' - p).re ≤ 0 ∧ ‖p' - p‖ ≤ 4 * |(p' - p).re| ∧ ε * (w - p').re ≤ 3 / 32) ∨
    (‖p' - p‖ ≤ 3 / 32 ∧ ∀ τ ∈ Icc (0 : ℝ) 1, ε * (w - (p + (τ : ℂ) * (p' - p))).re ≤ 3 / 32)

end Hilbert16.AdditiveA
