import Hilbert16.CleanRoom.CalibratedError
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CorrectedEstimates
import Hilbert16.CleanRoom.SelectedEstimates
/-! # Accuracy needed for the calibrated inverse

Choose the comparison accuracy after both sets of powers. The same
ambient estimate then serves for every requested record precision,
the square error at the original anchor, and the final displacement.
Source: `05-elimination.tex:184–200,383–400,425–435,653–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

def comparisonPower (old initial out : Powers) (pw precision : ℕ) :=
  max (max initial.image (pw + initial.inverseJacobian))
    (imagePower old out initial.inverseJacobian precision)

theorem comparisonPower.source (old initial out : Powers) (pw precision : ℕ) :
    max initial.image (pw + initial.inverseJacobian) ≤ comparisonPower old initial out pw precision :=
  le_max_left _ _

theorem comparisonPower.image (old initial out : Powers) (pw : ℕ) {j precision : ℕ} (le : j ≤ precision) :
    imagePower old out initial.inverseJacobian j ≤ comparisonPower old initial out pw precision := by
  unfold comparisonPower imagePower correctionPower
  refine le_trans (max_le_max (max_le_max le_rfl le) (Nat.add_le_add_right ?_ _)) (le_max_right _ _)
  exact max_le_max (max_le_max le_rfl (max_le_max le_rfl (Nat.add_le_add_right le _))) le_rfl

theorem comparisonPower.precision (old initial out : Powers) (pw : ℕ) {j precision : ℕ}
    (le : j ≤ precision) : j ≤ comparisonPower old initial out pw precision := by
  unfold comparisonPower imagePower
  omega

#print axioms comparisonPower.source
#print axioms comparisonPower.image
#print axioms comparisonPower.precision

end Hilbert16.CleanRoom.LiftRequest
