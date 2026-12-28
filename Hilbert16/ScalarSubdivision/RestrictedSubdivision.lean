import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.ScalarRestrictions
/-! # Restricting finite physical subdivisions to open scalar subregions -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Intersect the physical region while retaining the first chart's exact
coordinate and scalar field. Source: 09-subdivision.tex:115–146,254–269. -/
def intersectScalarPiece (P Q : ScalarIdentityPiece A) : ScalarIdentityPiece A :=
  restrictScalarPiece P (Q.region ∩ P.region) (fun _ hx => hx.2)
    (fun p => (Q.region_fiber_open p).inter (P.region_fiber_open p))
    (Q.region_definable.inter P.region_definable)

/-- A dense finite subdivision remains dense after intersection with any
open physical subregion. The child's original coordinate changes remain
exact. Source: 09-subdivision.tex:115–146,254–269. -/
theorem ScalarPieceSubdivision.exists_restrict {P : ScalarIdentityPiece A}
    (D : ScalarPieceSubdivision P) (Q : ScalarIdentityPiece A) (hsub : Q.region ⊆ P.region) :
    ∃ E : ScalarPieceSubdivision Q, ∀ k, ∃ l : Fin D.count,
      E.piece k = intersectScalarPiece (D.piece l) Q := by
  refine ⟨{
    count := D.count
    piece := fun k => intersectScalarPiece (D.piece k) Q
    subset := fun _ _ hx => hx.1
    dense := ?_ }, fun k => ⟨k, rfl⟩⟩
  intro p z hz
  obtain ⟨k, hk⟩ := mem_iUnion.mp (D.dense p (hsub hz))
  exact mem_iUnion.mpr ⟨k, (Q.region_fiber_open p).inter_closure ⟨hz, hk⟩⟩

#print axioms intersectScalarPiece
#print axioms ScalarPieceSubdivision.exists_restrict

end Hilbert16.ScalarSubdivision
