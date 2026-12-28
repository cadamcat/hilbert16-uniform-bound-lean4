import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
/-! # The least integer room buffer -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

/-- Side powers at most four admit an integer buffer at most six.
Any original admissible buffer is at least this least choice.
Source: `02-flags.tex:602–630`. -/
theorem initialRoom_least_buffer_bounds {K : ℝ} (sidePower : K ≤ 4) {n : ℕ}
    (admissible : K + 2 ≤ (n : ℝ)) :
    let b := ⌈K + 2⌉₊
    K + 2 ≤ (b : ℝ) ∧ b ≤ 6 ∧ b ≤ n :=
  ⟨Nat.le_ceil _, Nat.ceil_le.mpr (by norm_num <;> linarith only [sidePower]),
    Nat.ceil_le.mpr admissible⟩

#print axioms initialRoom_least_buffer_bounds

end Hilbert16.FramePolynomial.ChartRoomAssembly
