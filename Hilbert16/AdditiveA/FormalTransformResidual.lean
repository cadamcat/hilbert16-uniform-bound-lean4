import Hilbert16.AdditiveA.FormalGraph
import Hilbert16.AdditiveA.FormalTransform
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Truncations and residual of the formal fiber change

The truncation `P^T_J (Y, u, h) = ∑_{j<J} T̂_j (Y, u) h ^ j`, the slope truncation
`∑_{i<J} s_i h ^ i`, and the residual of the fiber equation
`h (D - h ∂_h) P + (σ (1 + Z) + h ŝ) u ∂_u P - σ (1 + Z) P - h g (P)`, written
with the Euler operator applied coefficientwise. Along the actual lateral path,
with `h = 1 / w`, it is the defect of the linearized fiber equation.
Source: `06-additive.tex:285–316,351–364,475–560`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The truncation `∑_{j<J} T̂_j (Y, u) h ^ j` of the formal fiber change. -/
def formalTransformPartial (S : AdditiveASpec) (J : ℕ) (Y : FormalPoint S) (u h : ℂ) : ℂ :=
  ∑ j ∈ Finset.range J, formalTransform S j Y u * h ^ j

/-- The slope truncation `∑_{i<J} s_i (Y) h ^ i`. -/
def formalSlopeTrunc (S : AdditiveASpec) (J : ℕ) (Y : FormalPoint S) (h : ℂ) : ℂ :=
  ∑ i ∈ Finset.range J, formalSlope S i Y * h ^ i

/-- The residual of the fiber equation for the truncation of order `J`. -/
def formalTransformResidual (S : AdditiveASpec) (J : ℕ) (Y : FormalPoint S) (u h : ℂ) : ℂ :=
  (∑ j ∈ Finset.range J, h ^ (j + 1) *
      (formalEuler S (fun Y' => formalTransform S j Y' u) Y - (j : ℂ) * formalTransform S j Y u)) +
    (formalDiagonal S Y + h * formalSlopeTrunc S J Y h) *
      (u * deriv (fun u' => formalTransformPartial S J Y u' h) u) -
    formalDiagonal S Y * formalTransformPartial S J Y u h -
    h * formalField S Y (formalTransformPartial S J Y u h)

end Hilbert16.AdditiveA
