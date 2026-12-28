import Hilbert16.Blueprint.Interfaces.AnalyticCellRefinement
import Hilbert16.Blueprint.Interfaces.SimultaneousPreparation
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.AnalyticGraphs
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.CriticalClockBands
import Hilbert16.ScalarSubdivision.DefinableBoxScales
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.FullMarginCriticalBranches
import Hilbert16.ScalarSubdivision.PreparedUnitBounds
import Hilbert16.ScalarSubdivision.RationalDataDefinability
import Hilbert16.ScalarSubdivision.RationalDiskData
import Hilbert16.ScalarSubdivision.RationalScalarData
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

def fullCriticalRetainedData (R : RationalScalarData P M q)
    (earlier : Fin m → Space (a + 1) → ℝ) :
    Fin (((M + 1) + (q + 1)) + m) → Space (a + 1) → ℝ :=
  Fin.append R.preparationData earlier

theorem fullCriticalRetainedData_definable (R : RationalScalarData P M q)
    (hR : R.DefinableOn (scalarClockDomain P)) (earlier : Fin m → Space (a + 1) → ℝ)
    (hearlier : ∀ i, GloballySubanalyticOn (scalarClockDomain P) (earlier i))
    (i : Fin (((M + 1) + (q + 1)) + m)) :
    GloballySubanalyticOn (scalarClockDomain P) (fullCriticalRetainedData R earlier i) := by
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · simpa only [fullCriticalRetainedData, Fin.append_left] using R.preparationData_definable hR k
  · simpa only [fullCriticalRetainedData, Fin.append_right] using hearlier k

/-- The entire finite valid graph family and all its full preparations
are produced before selecting lower-jet or tracking tolerances. Exact
raw rational coefficients are retained in each preparation.
Source: 09-subdivision.tex:433–470,566–573. -/
theorem RationalDiskData.prepared_full_critical_family_of_inputs
    (hRefine : AnalyticCellRefinement) (hPrep : SimultaneousPreparation)
    (D : RationalDiskData R ρ)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    (B : UniformBoxForm P) (hR : R.DefinableOn (scalarClockDomain P))
    (earlier : Fin m → Space (a + 1) → ℝ)
    (hearlier : ∀ i, GloballySubanalyticOn (scalarClockDomain P) (earlier i))
    (k : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ G : FiniteAnalyticGraphs (D.fullCriticalRootSet hN B k θ),
      Nonempty ((j : OpenGraphClockBand G) →
        FullCriticalPreparation (D.fullCriticalBranch hN B hR k hθ G j)
          (fullCriticalRetainedData R earlier)) := by
  classical
  obtain ⟨G⟩ := D.fullCriticalRootGraphs_of_refinement hRefine hN B hR k θ
  have hpreps (j : OpenGraphClockBand G) :
      Nonempty (FullCriticalPreparation (D.fullCriticalBranch hN B hR k hθ G j)
        (fullCriticalRetainedData R earlier)) := by
    let C := D.fullCriticalBranch hN B hR k hθ G j
    apply C.fullPreparation_of_preparation hPrep (fullCriticalRetainedData R earlier)
    intro i
    exact globallySubanalyticOn_mono (fullCriticalRetainedData_definable R hR earlier hearlier i)
      C.center.base_definable (fun v hv => C.clock_domain v hv)
  exact ⟨G, ⟨fun j => Classical.choice (hpreps j)⟩⟩

theorem RationalDiskData.prepared_full_critical_family (D : RationalDiskData R ρ)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    (B : UniformBoxForm P) (hR : R.DefinableOn (scalarClockDomain P))
    (earlier : Fin m → Space (a + 1) → ℝ)
    (hearlier : ∀ i, GloballySubanalyticOn (scalarClockDomain P) (earlier i))
    (k : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ G : FiniteAnalyticGraphs (D.fullCriticalRootSet hN B k θ),
      Nonempty ((j : OpenGraphClockBand G) →
        FullCriticalPreparation (D.fullCriticalBranch hN B hR k hθ G j)
          (fullCriticalRetainedData R earlier)) :=
  D.prepared_full_critical_family_of_inputs Packages.analytic_cell_refinement
    Packages.simultaneous_preparation hN B hR earlier hearlier k hθ

#print axioms RegularCriticalBranch.fullPreparation_of_preparation
#print axioms fullCriticalRetainedData_definable
#print axioms RationalDiskData.prepared_full_critical_family_of_inputs
#print axioms RationalDiskData.prepared_full_critical_family

end Hilbert16.ScalarSubdivision
