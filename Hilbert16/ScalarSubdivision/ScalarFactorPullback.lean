import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.StateIndependentFactor
/-! # Parameter pullback of scalar factors with fixed analytic rooms -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

/-- Only the ordinary parameter map changes under a parameter pullback.
The analytic field and both room radii are retained exactly.
Source: 09-subdivision.tex:138–146,243–261. -/
def parameterPullbackFactor {a b r : ℕ} (f : ScalarFactor a r)
    (g : Space b → Space a) : ScalarFactor b r where
  ordinaryCount := f.ordinaryCount
  ordinary := f.ordinary ∘ g
  center := f.center
  radius := f.radius
  radius_positive := f.radius_positive
  field := f.field
  larger_room := f.larger_room

theorem parameterPullbackFactor_arguments {a b r : ℕ} (f : ScalarFactor a r)
    (g : Space b → Space a) (p : Space b) (X : Space r) (z : ℝ) :
    (parameterPullbackFactor f g).arguments p X z = f.arguments (g p) X z := rfl

theorem parameterPullbackFactor_value {a b r : ℕ} (f : ScalarFactor a r)
    (g : Space b → Space a) (p : Space b) (X : Space r) (z : ℝ) :
    (parameterPullbackFactor f g).value p X z = f.value (g p) X z := rfl

theorem parameterPullbackFactor_stateIndependent {a b n r : ℕ}
    (E : BoundedAnalyticField (n + r)) (ordinary : Space a → Space n)
    (center : ComplexSpace (n + r)) (radius : ℝ) (hradius : 0 < radius)
    (hroom : Metric.ball center (2 * radius) ⊆ E.domain) (g : Space b → Space a) :
    parameterPullbackFactor (stateIndependentFactor E ordinary center radius hradius hroom) g =
      stateIndependentFactor E (ordinary ∘ g) center radius hradius hroom := rfl

/-- The identity ordinary map disappears after a parameter pullback. -/
theorem parameterPullbackFactor_id {b n r : ℕ}
    (E : BoundedAnalyticField (n + r))
    (center : ComplexSpace (n + r)) (radius : ℝ) (hradius : 0 < radius)
    (hroom : Metric.ball center (2 * radius) ⊆ E.domain)
    (g : Space b → Space n) :
    parameterPullbackFactor
        (stateIndependentFactor E (id : Space n → Space n) center radius hradius hroom) g =
      stateIndependentFactor E g center radius hradius hroom := by
  rw [parameterPullbackFactor_stateIndependent]
  rfl

#print axioms parameterPullbackFactor
#print axioms parameterPullbackFactor_value
#print axioms parameterPullbackFactor_stateIndependent
#print axioms parameterPullbackFactor_id

end Hilbert16.ScalarSubdivision
