import Hilbert16.Preparation.BoundaryFiberFiniteness
import Hilbert16.Preparation.SetCellRefinement
import Hilbert16.Preparation.Statements
/-!
# Equivalent cell decomposition requirements

Compatible analytic decomposition of definable sets is equivalent to
analytic refinement of finite definable function families. It also
supplies uniform finiteness of the required boundary-fiber pieces.
-/

namespace Hilbert16.Preparation

/-- Analytic refinement includes compatible decomposition of sets as
the case with no function tests. -/
theorem AnalyticCellRefinement.compatibleAnalyticCellDecomposition
    (h : AnalyticCellRefinement) : CompatibleAnalyticCellDecomposition := by
  intro n M S hS
  obtain ⟨D, hD, _⟩ := h n M 0 S (fun i => Fin.elim0 i) hS (fun i => Fin.elim0 i)
  exact ⟨D, hD⟩

/-- Set decomposition and full function refinement are equivalent requirements. -/
theorem compatibleAnalyticCellDecomposition_iff_analyticCellRefinement :
    CompatibleAnalyticCellDecomposition ↔ AnalyticCellRefinement :=
  ⟨analyticCellRefinement_of_compatibleAnalyticCellDecomposition,
    AnalyticCellRefinement.compatibleAnalyticCellDecomposition⟩

/-- Compatible analytic decomposition of sets implies uniform finiteness
of the required point and regular-arc boundary pieces. -/
theorem CompatibleAnalyticCellDecomposition.uniformBoundaryFiberFiniteness
    (h : CompatibleAnalyticCellDecomposition) : UniformBoundaryFiberFiniteness :=
  uniformBoundaryFiberFiniteness_of_analyticCellRefinement
    (analyticCellRefinement_of_compatibleAnalyticCellDecomposition h)

end Hilbert16.Preparation
