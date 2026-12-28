import Mathlib.Analysis.Complex.CauchyIntegral
/-!
# Boundary integrals over annular sectors

The boundary integral of a function over the annular sector with vertex `V`, radii `r₀ ≤ R` and angles `θ₁ ≤ θ₂` is
written in logarithmic polar coordinates about the vertex: it is the counterclockwise boundary integral, over the
rectangle `[log r₀, log R] × [θ₁, θ₂]`, of `w ↦ f (V + exp w) * exp w`. The two horizontal sides are the rays of angles
`θ₁` (outward) and `θ₂` (inward), the two vertical sides the arcs of radii `R` and `r₀`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Complex

/-- The counterclockwise boundary integral of `f` over the annular sector with vertex `V`, radii `r₀ ≤ R` and angles
`θ₁ ≤ θ₂`, in the rectangle form of `Complex.integral_boundary_rect_eq_zero_of_differentiableOn` for
`w ↦ f (V + exp w) * exp w` on `[log r₀, log R] × [θ₁, θ₂]`. -/
def sectorBoundaryIntegral (f : ℂ → ℂ) (V : ℂ) (r₀ R θ₁ θ₂ : ℝ) : ℂ :=
  (∫ x : ℝ in Real.log r₀..Real.log R,
      f (V + exp ((x : ℂ) + (θ₁ : ℂ) * I)) * exp ((x : ℂ) + (θ₁ : ℂ) * I)) -
    (∫ x : ℝ in Real.log r₀..Real.log R,
      f (V + exp ((x : ℂ) + (θ₂ : ℂ) * I)) * exp ((x : ℂ) + (θ₂ : ℂ) * I)) +
    I * (∫ y : ℝ in θ₁..θ₂,
      f (V + exp ((Real.log R : ℂ) + (y : ℂ) * I)) * exp ((Real.log R : ℂ) + (y : ℂ) * I)) -
    I * ∫ y : ℝ in θ₁..θ₂,
      f (V + exp ((Real.log r₀ : ℂ) + (y : ℂ) * I)) * exp ((Real.log r₀ : ℂ) + (y : ℂ) * I)

/-- The point `z` lies in the open annular sector with vertex `V`, radii `r₀ < ρ < R` and angles `θ₁ < θ < θ₂`. -/
def InSector (V : ℂ) (r₀ R θ₁ θ₂ : ℝ) (z : ℂ) : Prop :=
  ∃ ρ ∈ Set.Ioo r₀ R, ∃ θ ∈ Set.Ioo θ₁ θ₂, z = V + (ρ : ℂ) * exp ((θ : ℂ) * I)

/-- The point `z` lies outside the closed annular sector with vertex `V`, radii `[r₀, R]` and angles `[θ₁, θ₂]`. -/
def OffSector (V : ℂ) (r₀ R θ₁ θ₂ : ℝ) (z : ℂ) : Prop :=
  ∀ ρ ∈ Set.Icc r₀ R, ∀ θ ∈ Set.Icc θ₁ θ₂, z ≠ V + (ρ : ℂ) * exp ((θ : ℂ) * I)

end Hilbert16.MixedLayers
