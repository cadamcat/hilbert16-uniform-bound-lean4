import Hilbert16.RegularSubdivision.Box.ReclockedSmallSlopeBoxes
import Hilbert16.ScalarSubdivision.PreparedCriticalRadius
import Hilbert16.ScalarSubdivision.PreparedSlopeData
/-! # Lower-order inner boxes on actual prepared physical cuts -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn PreparedFamily parameterBase)

variable {d a m : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
  {B : UniformBoxForm P} {n : ℕ} {θ : ℝ}

def criticalLeadingSlot_reg (n m : ℕ) : Fin (n + 2 + (5 + m)) :=
  Fin.castAdd (5 + m) ⟨n + 1, by omega⟩

namespace RegularCriticalBranch

theorem preparationData_leading_reg (C : RegularCriticalBranch P B n θ)
    (earlier : Fin m → Space (a + 1) → ℝ) (q : Space (a + 1)) :
    C.preparationData earlier (criticalLeadingSlot_reg n m) q = C.coefficient (n + 1) q := by
  simp only [preparationData, criticalLeadingSlot_reg, Fin.append_left]

theorem preparedLeading_definable_reg (C : RegularCriticalBranch P B n θ)
    (earlier : Fin m → Space (a + 1) → ℝ) {V : Set (Space (a + 1))}
    (hV : V ⊆ C.center.base) (hdef : GloballySubanalytic V) :
    GloballySubanalyticOn V (C.preparationData earlier (criticalLeadingSlot_reg n m)) := by
  apply globallySubanalyticOn_eqOn
    (globallySubanalyticOn_mono (C.coefficient_definable (n + 1)) hdef hV)
  intro q _
  exact (C.preparationData_leading_reg earlier q).symm

theorem preparedLeading_nonzero_reg (C : RegularCriticalBranch P B n θ)
    (earlier : Fin m → Space (a + 1) → ℝ) {V : Set (Space (a + 1))}
    (hV : V ⊆ C.center.base) :
    ∀ q ∈ V, C.preparationData earlier (criticalLeadingSlot_reg n m) q ≠ 0 := by
  intro q hq
  rw [C.preparationData_leading_reg earlier]
  exact C.coefficient_leading_ne_zero (hV hq)

end RegularCriticalBranch

end Hilbert16.ScalarSubdivision
