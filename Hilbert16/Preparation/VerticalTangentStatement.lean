import Hilbert16.Preparation.Statements
/-!
# Tangent determinant signs on vertical arcs

The requirement below records transfer of the first vector-field
coordinate sign to the tangent determinant along a regular vertical arc.
-/

namespace Hilbert16.Preparation

open Set

/-- A constant-sign first field coordinate controls the tangent sign on a vertical arc. -/
def VerticalArcTangentSigns : Prop :=
  ∀ (I : Set ℝ) (γ : ℝ → Space 2), IsRegularAnalyticArc I γ →
    ∀ (a : ℝ), (∀ t ∈ I, γ t 0 = a) →
      ∀ V : Space 2 → Space 2,
        HasConstantSign (fun t => V (γ t) 0) I →
          HasConstantSign (fun t =>
            V (γ t) 0 * deriv γ t 1 - V (γ t) 1 * deriv γ t 0) I

end Hilbert16.Preparation
