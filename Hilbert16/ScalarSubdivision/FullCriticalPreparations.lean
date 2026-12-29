import Hilbert16.ScalarSubdivision.FullMarginCriticalBranches
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
/-! # Fixed preparations of the complete valid critical family -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalyticOn AnalyticCellPartition PreparedFamily
  AnalyticCellRefinement SimultaneousPreparation)

variable {d a n m : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {B : UniformBoxForm P} {θ : ℝ}

/-- Actual simultaneous preparation of a full branch, retaining all
Taylor coefficients, its radius, center drift, scale, clock and earlier
data. No lower-jet or displacement cutoff occurs in these data.
Source: 09-subdivision.tex:433–470. -/
structure FullCriticalPreparation (C : RegularCriticalBranch P B n θ)
    (earlier : Fin m → Space (a + 1) → ℝ) where
  partition : AnalyticCellPartition {v ∈ C.center.base | v (Fin.last a) ≠ 0}
  prepared : ∀ c, PreparedFamily (partition.cell c) (C.preparationData earlier)
  constant : ℝ
  constant_ge_one : 1 ≤ constant
  radius_bounds : ∀ c v, v ∈ partition.cell c →
    constant⁻¹ * PreparedFamily.pureRepresentative (prepared c)
        (RegularCriticalBranch.radiusIndex n m) v ≤ C.radius v ∧
      C.radius v ≤ constant * PreparedFamily.pureRepresentative (prepared c)
        (RegularCriticalBranch.radiusIndex n m) v

theorem RegularCriticalBranch.fullPreparation_of_preparation
    (hPrep : SimultaneousPreparation) (C : RegularCriticalBranch P B n θ)
    (earlier : Fin m → Space (a + 1) → ℝ)
    (hearlier : ∀ i, GloballySubanalyticOn C.center.base (earlier i)) :
    Nonempty (FullCriticalPreparation C earlier) := by
  obtain ⟨D, Q, K, hK, hb⟩ := C.prepare_of_preparation hPrep earlier hearlier
  exact ⟨⟨D, Q, K, hK, hb⟩⟩

variable {M q : ℕ} {R : RationalScalarData P M q} {ρ : ℝ}

end Hilbert16.ScalarSubdivision
