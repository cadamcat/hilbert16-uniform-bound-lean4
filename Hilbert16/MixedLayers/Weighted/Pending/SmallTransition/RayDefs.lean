import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.SectorDefs
/-!
# Ray and arc integrals of annular sectors

The ray integral of `f` from the vertex `V` in the direction `e`, between the distances `a` and `b`, and the arc
integral about `V` at radius `ρ` between the angles `θ₁` and `θ₂`. The boundary integral of an annular sector is the
ray integral along its first edge, minus the one along its second edge, plus `I` times the outer arc integral, minus
`I` times the inner one.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Complex

/-- The integral of `f` along the ray from `V` in the direction `e`, between the parameters `a` and `b`:
`∫ ρ in a..b, f (V + ρ e) e`. -/
def sectorRay (f : ℂ → ℂ) (V e : ℂ) (a b : ℝ) : ℂ :=
  ∫ ρ : ℝ in a..b, f (V + (ρ : ℂ) * e) * e

/-- The integral of `f` along the arc about `V` of radius `ρ` between the angles `θ₁` and `θ₂`, with respect to the
angle: `∫ y in θ₁..θ₂, f (V + ρ exp (y I)) ρ exp (y I)`. -/
def sectorArc (f : ℂ → ℂ) (V : ℂ) (ρ θ₁ θ₂ : ℝ) : ℂ :=
  ∫ y : ℝ in θ₁..θ₂, f (V + (ρ : ℂ) * exp ((y : ℂ) * I)) * ((ρ : ℂ) * exp ((y : ℂ) * I))

end Hilbert16.MixedLayers
