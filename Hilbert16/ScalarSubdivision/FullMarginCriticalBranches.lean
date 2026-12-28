import Hilbert16.Blueprint.Interfaces.AnalyticCellRefinement
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.AnalyticGraphs
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalClockBands
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinableBoxScales
import Hilbert16.ScalarSubdivision.DefinableCoefficients
import Hilbert16.ScalarSubdivision.DefinablePolynomialCalculus
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.MarginCriticalRootGraphs
import Hilbert16.ScalarSubdivision.RationalCriticalBranches
import Hilbert16.ScalarSubdivision.RationalCriticalRootGraphs
import Hilbert16.ScalarSubdivision.RationalDataDefinability
import Hilbert16.ScalarSubdivision.RationalDiskData
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
/-! # Actual full critical branches on valid open clock bases -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalyticOn AnalyticCellRefinement)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {R : RationalScalarData P M q} {ρ : ℝ}

namespace RationalDiskData

def fullCriticalRootSet (D : RationalDiskData R ρ)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    (B : UniformBoxForm P) (k : ℕ) (θ : ℝ) : Set (Space (a + 1 + 1)) :=
  marginCriticalRootSet (scalarClockDomain P)
    (D.normalizedData hN).numerator (D.normalizedData hN).denominator
    (D.normalizedData hN).scale
    (fun v => θ * scalarBoxScale P B (Fin.init v) (v (Fin.last a))) k (min ρ B.radius)

theorem fullCriticalRootGraphs_of_refinement (hRefine : AnalyticCellRefinement)
    (D : RationalDiskData R ρ)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    (B : UniformBoxForm P) (hR : R.DefinableOn (scalarClockDomain P)) (k : ℕ) (θ : ℝ) :
    Nonempty (FiniteAnalyticGraphs (D.fullCriticalRootSet hN B k θ)) := by
  have hC := scalarClockDomain_definable P
  have hdef := D.normalizedData_definable hN hC hR
  have hc : GloballySubanalyticOn (scalarClockDomain P) (fun _ => θ) := by
    simpa using globallySubanalytic_polynomialGraphOn hC (MvPolynomial.C θ)
  exact marginCriticalRootGraphs_of_refinement hRefine hC hdef.1 hdef.2.1 hdef.2.2
    (globallySubanalyticOn_mul hc (scalarBoxScale_definable P B))
    (D.normalizedData hN).numerator_degree (D.normalizedData hN).denominator_degree k _

/-- The full finite list retains clock membership, smaller center room
and the actual definable-box derivative margin. It has no lower-jet or
displacement cutoff. Source: 09-subdivision.tex:433–465. -/
theorem fullCriticalRootGraphs (D : RationalDiskData R ρ)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    (B : UniformBoxForm P) (hR : R.DefinableOn (scalarClockDomain P)) (k : ℕ) (θ : ℝ) :
    Nonempty (FiniteAnalyticGraphs (D.fullCriticalRootSet hN B k θ)) :=
  D.fullCriticalRootGraphs_of_refinement Packages.analytic_cell_refinement hN B hR k θ

/-- Each open clock band of the constrained full family constructs the
same full branch used by the Taylor coefficients and inner induction.
All branch contracts follow from membership in the candidate relation.
Source: 09-subdivision.tex:403–465. -/
def fullCriticalBranch (D : RationalDiskData R ρ)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    (B : UniformBoxForm P) (hR : R.DefinableOn (scalarClockDomain P)) (k : ℕ)
    {θ : ℝ} (hθ : 0 < θ) (G : FiniteAnalyticGraphs (D.fullCriticalRootSet hN B k θ))
    (j : OpenGraphClockBand G) : RegularCriticalBranch P B k θ := by
  let C := graphClockBandCenter G j
  have hmem (v : Space (a + 1)) (hv : v ∈ C.base) :
      Fin.snoc v (C.center v) ∈ D.fullCriticalRootSet hN B k θ :=
    (G.covers v (C.center v)).mpr ⟨j.val, hv, rfl⟩
  have hcontracts (v : Space (a + 1)) (hv : v ∈ C.base) :=
    (marginCriticalRootSet_mem_iff _ _ _ _ _ _ _ v (C.center v)).mp (hmem v hv)
  have hclock : C.base ⊆ scalarClockDomain P := by
    intro v hv
    exact ((rationalCriticalRootSet_mem_iff _ _ _ _ _ _).mp (hcontracts v hv).1).1
  have hRC : R.DefinableOn C.base :=
    ⟨hR.1.mono C.base_definable hclock, hR.2.mono C.base_definable hclock⟩
  exact regularCriticalBranch_of_rational_candidate D hN B C hRC hclock
    (fun v hv => (hcontracts v hv).2.1) k hθ
    (fun v hv => (hcontracts v hv).1) (fun v hv => (hcontracts v hv).2.2)

theorem fullCriticalBranch_center (D : RationalDiskData R ρ)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    (B : UniformBoxForm P) (hR : R.DefinableOn (scalarClockDomain P)) (k : ℕ)
    {θ : ℝ} (hθ : 0 < θ) (G : FiniteAnalyticGraphs (D.fullCriticalRootSet hN B k θ))
    (j : OpenGraphClockBand G) :
    (D.fullCriticalBranch hN B hR k hθ G j).center = graphClockBandCenter G j := rfl

end RationalDiskData

#print axioms RationalDiskData.fullCriticalRootGraphs_of_refinement
#print axioms RationalDiskData.fullCriticalRootGraphs
#print axioms RationalDiskData.fullCriticalBranch
#print axioms RationalDiskData.fullCriticalBranch_center

end Hilbert16.ScalarSubdivision
