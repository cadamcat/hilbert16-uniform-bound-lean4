import Hilbert16.Blueprint.Interfaces.SimultaneousPreparation
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ActualScalarDefinability
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ClockDerivatives
import Hilbert16.ScalarSubdivision.CoefficientScaleRadius
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinableBoxScales
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.PreparedRadii
import Hilbert16.ScalarSubdivision.PreparedUnitBounds
/-! # Full-branch preparation before lower state jet restrictions -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalyticOn AnalyticCellPartition PreparedFamily
  SimultaneousPreparation)

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
  {B : UniformBoxForm P} {n : ℕ} {θ : ℝ}

namespace RegularCriticalBranch

def radius (C : RegularCriticalBranch P B n θ) (q : Space (a + 1)) : ℝ :=
  coefficientScaleRadius (C.coefficient (n + 1) q) (fun j : Fin (n + 1) => C.coefficient j.val q)

theorem radius_nonneg (C : RegularCriticalBranch P B n θ) (q : Space (a + 1)) :
    0 ≤ C.radius q := coefficientScaleRadius_nonneg _ _

theorem radius_definable (C : RegularCriticalBranch P B n θ) :
    GloballySubanalyticOn C.center.base C.radius :=
  coefficientScaleRadius_definable (C.coefficient_definable (n + 1))
    (fun j => C.coefficient_definable j.val)

theorem radius_eq_zero_iff (C : RegularCriticalBranch P B n θ)
    {q : Space (a + 1)} (hq : q ∈ C.center.base) :
    C.radius q = 0 ↔ ∀ j : Fin (n + 1), C.coefficient j.val q = 0 :=
  coefficientScaleRadius_eq_zero_iff (C.coefficient_leading_ne_zero hq) _

theorem radius_attained (C : RegularCriticalBranch P B n θ)
    {q : Space (a + 1)} (hq : 0 < C.radius q) :
    ∃ j : Fin (n + 1),
      coefficientBalanceRadius (C.coefficient (n + 1) q)
        (fun j : Fin (n + 1) => C.coefficient j.val q) j = C.radius q :=
  coefficientScaleRadius_attained _ _ hq

theorem clock_derivative_definable (C : RegularCriticalBranch P B n θ) :
    GloballySubanalyticOn C.center.base (clockDerivative C.center.center) := by
  apply globallySubanalyticOn_eqOn C.center.derivative_definable
  intro q _
  rfl

def basicPreparationData (C : RegularCriticalBranch P B n θ) : Fin 5 → Space (a + 1) → ℝ :=
  ![C.radius, C.center.center, clockDerivative C.center.center,
    fun q => scalarBoxScale P B (Fin.init q) (q (Fin.last a)), fun q => q (Fin.last a)]

theorem basicPreparationData_definable (C : RegularCriticalBranch P B n θ) (j : Fin 5) :
    GloballySubanalyticOn C.center.base (C.basicPreparationData j) := by
  have hscale := globallySubanalyticOn_mono (scalarBoxScale_definable P B)
    C.center.base_definable (fun _ hq => C.base_mem_clockDomain hq)
  have ht := globallySubanalytic_polynomialGraphOn C.center.base_definable
    (MvPolynomial.X (Fin.last a))
  simp only [MvPolynomial.eval_X] at ht
  fin_cases j
  · exact C.radius_definable
  · exact C.center.center_definable
  · exact C.clock_derivative_definable
  · exact hscale
  · exact ht

/-- The complete coefficient list, radius, center and its derivative,
scale, old clock and all earlier data are prepared together on the full
branch. Source: 09-subdivision.tex:433–470. -/
def preparationData {m : ℕ} (C : RegularCriticalBranch P B n θ)
    (earlier : Fin m → Space (a + 1) → ℝ) : Fin (n + 2 + (5 + m)) → Space (a + 1) → ℝ :=
  Fin.append (fun j : Fin (n + 2) => C.coefficient j.val)
    (Fin.append C.basicPreparationData earlier)

theorem preparationData_definable {m : ℕ} (C : RegularCriticalBranch P B n θ)
    (earlier : Fin m → Space (a + 1) → ℝ)
    (hearlier : ∀ j, GloballySubanalyticOn C.center.base (earlier j))
    (j : Fin (n + 2 + (5 + m))) :
    GloballySubanalyticOn C.center.base (C.preparationData earlier j) := by
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · simpa only [preparationData, Fin.append_left] using C.coefficient_definable k.val
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · simpa only [preparationData, Fin.append_right, Fin.append_left] using
        C.basicPreparationData_definable k
    · simpa only [preparationData, Fin.append_right] using hearlier k

def radiusIndex (n m : ℕ) : Fin (n + 2 + (5 + m)) :=
  Fin.natAdd (n + 2) (Fin.castAdd m (0 : Fin 5))

theorem preparationData_radius {m : ℕ} (C : RegularCriticalBranch P B n θ)
    (earlier : Fin m → Space (a + 1) → ℝ) (q : Space (a + 1)) :
    C.preparationData earlier (radiusIndex n m) q = C.radius q := by
  simp [preparationData, radiusIndex, basicPreparationData]

theorem prepare_of_preparation (hPrep : SimultaneousPreparation) {m : ℕ}
    (C : RegularCriticalBranch P B n θ) (earlier : Fin m → Space (a + 1) → ℝ)
    (hearlier : ∀ j, GloballySubanalyticOn C.center.base (earlier j)) :
    ∃ D : AnalyticCellPartition {q ∈ C.center.base | q (Fin.last a) ≠ 0},
      ∃ Q : ∀ c, PreparedFamily (D.cell c) (C.preparationData earlier),
        ∃ K : ℝ, 1 ≤ K ∧ ∀ c q, q ∈ D.cell c →
          K⁻¹ * PreparedFamily.pureRepresentative (Q c) (radiusIndex n m) q ≤ C.radius q ∧
            C.radius q ≤ K * PreparedFamily.pureRepresentative (Q c) (radiusIndex n m) q := by
  obtain ⟨D, Q, K, hK, hbounds⟩ := preparation_with_comparisons_of_preparation hPrep
    C.center.base_definable (C.preparationData earlier) (C.preparationData_definable earlier hearlier)
  refine ⟨D, Q, K, hK, fun c q hq => ?_⟩
  have h := hbounds c (radiusIndex n m) q hq
  rw [C.preparationData_radius earlier q] at h
  exact h (C.radius_nonneg q)

theorem prepare {m : ℕ} (C : RegularCriticalBranch P B n θ)
    (earlier : Fin m → Space (a + 1) → ℝ)
    (hearlier : ∀ j, GloballySubanalyticOn C.center.base (earlier j)) :
    ∃ D : AnalyticCellPartition {q ∈ C.center.base | q (Fin.last a) ≠ 0},
      ∃ Q : ∀ c, PreparedFamily (D.cell c) (C.preparationData earlier),
        ∃ K : ℝ, 1 ≤ K ∧ ∀ c q, q ∈ D.cell c →
          K⁻¹ * PreparedFamily.pureRepresentative (Q c) (radiusIndex n m) q ≤ C.radius q ∧
            C.radius q ≤ K * PreparedFamily.pureRepresentative (Q c) (radiusIndex n m) q :=
  C.prepare_of_preparation Packages.simultaneous_preparation earlier hearlier

theorem prepared_cells_cover (C : RegularCriticalBranch P B n θ)
    (D : AnalyticCellPartition {q ∈ C.center.base | q (Fin.last a) ≠ 0})
    (q : Space (a + 1)) : q ∈ C.center.base ↔ ∃ c, q ∈ D.cell c := by
  rw [← D.cover]
  exact ⟨fun hq => ⟨hq, ne_of_gt (C.base_clock_positive hq)⟩, fun hq => hq.1⟩

end RegularCriticalBranch

#print axioms RegularCriticalBranch.radius_definable
#print axioms RegularCriticalBranch.radius_eq_zero_iff
#print axioms RegularCriticalBranch.preparationData_definable
#print axioms RegularCriticalBranch.prepare_of_preparation
#print axioms RegularCriticalBranch.prepare
#print axioms RegularCriticalBranch.prepared_cells_cover

end Hilbert16.ScalarSubdivision
