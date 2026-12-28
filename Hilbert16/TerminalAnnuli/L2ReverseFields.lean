import Hilbert16.TerminalAnnuli.L2KSign
import Hilbert16.TerminalAnnuli.LogReverse
import Hilbert16.TerminalAnnuli.LogSpec
/-!
# Reverse-spec projections and the reversed sign

The reversed spec negates `σ`-order, rates and `κ`, keeping the bounds.
Its sign at the negated actual slope follows from the forward sign.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint

variable {nL nR r k : ℕ} (D : LogSpecData nL nR r k)

theorem reverse_σ : D.reverse.σ = (Equiv.sumComm (Fin nR) (Fin nL)).trans D.σ :=
  rfl

theorem reverse_a : D.reverse.a = fun j => -D.a j := rfl

theorem reverse_β : D.reverse.β = D.β := rfl

theorem reverse_κ : D.reverse.κ = -D.κ := rfl

theorem reverse_lower : D.reverse.lower = D.lower := rfl

theorem reverse_slope : D.reverse.slope = D.slope := rfl

/-- The reversed sign signs the negated slope. -/
theorem reverse_sign (A0 : ℝ) (hκ' : (D.κ : ℝ) * A0 = |A0|) :
    ((D.reverse.κ : ℚ) : ℝ) * (-A0) = |-A0| := by
  rw [reverse_κ]
  push_cast
  rw [show (-(D.κ : ℝ)) * (-A0) = (D.κ : ℝ) * A0 by ring, hκ']
  exact (abs_neg _).symm

#print axioms reverse_κ
#print axioms reverse_sign

end Hilbert16.TerminalAnnuli
