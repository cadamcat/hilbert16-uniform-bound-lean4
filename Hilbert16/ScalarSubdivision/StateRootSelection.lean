import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.StateFieldDerivatives
import Hilbert16.ScalarSubdivision.StateProfileArguments
/-! # Selection of regular real roots in fixed state intervals -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

def selectedStateRoot {n r : ℕ} (E : BoundedAnalyticField (n + r + 1))
    (center : Space n → ℝ) (radius margin : ℝ) (y : Space n) (X : Space r) : ℝ :=
  Classical.epsilon (fun z => z ∈ Ioo (center y - radius) (center y + radius) ∧
    stateFieldValue E y X z = 0 ∧ margin ≤ |stateFieldDerivative E ((y, X), z)|)

theorem selectedStateRoot_spec {n r : ℕ} (E : BoundedAnalyticField (n + r + 1))
    (center : Space n → ℝ) (radius margin : ℝ) (y : Space n) (X : Space r)
    (hroot : ∃ z ∈ Ioo (center y - radius) (center y + radius),
      stateFieldValue E y X z = 0 ∧ margin ≤ |stateFieldDerivative E ((y, X), z)|) :
    stateFieldValue E y X (selectedStateRoot E center radius margin y X) = 0 ∧
      margin ≤ |deriv (stateFieldValue E y X) (selectedStateRoot E center radius margin y X)| ∧
      |selectedStateRoot E center radius margin y X - center y| < radius := by
  have h : selectedStateRoot E center radius margin y X ∈
        Ioo (center y - radius) (center y + radius) ∧
      stateFieldValue E y X (selectedStateRoot E center radius margin y X) = 0 ∧
      margin ≤ |stateFieldDerivative E ((y, X), selectedStateRoot E center radius margin y X)| :=
    Classical.epsilon_spec hroot
  exact ⟨h.2.1, h.2.2, abs_lt.mpr ⟨by linarith [h.1.1], by linarith [h.1.2]⟩⟩

#print axioms selectedStateRoot_spec

end Hilbert16.ScalarSubdivision
