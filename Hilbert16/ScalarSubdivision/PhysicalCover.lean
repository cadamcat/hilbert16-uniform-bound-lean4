import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.Subdivision.Covers.ScalarCover
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Challenge
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.FiberFrontiers
import Hilbert16.ScalarSubdivision.PhysicalCharts
/-! # The scalar cover before pole normalization -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

/-- Component charts give an actual cover, with the union of their physical
frontiers as its boundary. Source: 09-subdivision.tex:148–158,657–681. -/
def physicalCover {d a : ℕ} (A : PolynomialFieldFamily d a) : ScalarCover A where
  count := 2
  piece := ![horizontalPiece A, verticalPiece A]
  boundary := physicalFiberFrontier (horizontalPiece A).region ∪
    physicalFiberFrontier (verticalPiece A).region
  boundary_definable := globallySubanalytic_union
    (globallySubanalytic_physicalFiberFrontier (horizontalPiece A).region_definable)
    (globallySubanalytic_physicalFiberFrontier (verticalPiece A).region_definable)
  covers p z hz hV := by
    right
    rcases physicalPieces_cover A p z hz hV with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  boundary_actual p z := by
    simp only [mem_union]
    rw [mem_physicalFiberFrontier_iff _ p ((horizontalPiece A).region_fiber_open p),
      mem_physicalFiberFrontier_iff _ p ((verticalPiece A).region_fiber_open p)]
    constructor
    · intro h
      rcases h with h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
    · rintro ⟨j, hj⟩
      fin_cases j
      · exact Or.inl hj
      · exact Or.inr hj

#print axioms physicalCover

end Hilbert16.ScalarSubdivision
