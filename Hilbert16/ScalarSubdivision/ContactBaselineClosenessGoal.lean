import Hilbert16.Blueprint.Controls
import Hilbert16.ScalarSubdivision.ContactComplexPowers
/-! # Uniform contact-power perturbations of bounded baseline tuples -/

namespace Hilbert16.ScalarSubdivision

open Hilbert16.Blueprint

/-- A fixed exponent list acts uniformly close to the identity on a
bounded complex baseline tuple. Source: 09-subdivision.tex:130–146. -/
def ContactBaselineClosenessStatement : Prop :=
  ∀ (N : ℕ) (r : Fin N → ℝ) (M ε : ℝ), 0 ≤ M → 0 < ε →
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧
      ∀ (B : ComplexSpace N), ‖B‖ ≤ M → ∀ z : ℂ, ‖z‖ < η →
        ‖(fun j => B j * contactComplexPower (r j) z) - B‖ < ε

end Hilbert16.ScalarSubdivision
