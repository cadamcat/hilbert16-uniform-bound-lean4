import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.BoxRecursion
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.ScalarRestrictions
/-! # Finite unions of actual scalar pieces with terminal subdivisions -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a n : ℕ} {A : PolynomialFieldFamily d a}

def scalarPieceUnion_reg (P : ScalarIdentityPiece A) (pieces : Fin n → ScalarIdentityPiece A)
    (hsub : ∀ j, (pieces j).region ⊆ P.region) : ScalarIdentityPiece A := by
  let U := {x | ∃ j, x ∈ (pieces j).region}
  have hU : Preparation.GloballySubanalytic U :=
    globallySubanalytic_exists_fin (fun j => (pieces j).region) (fun j => (pieces j).region_definable)
  have hopen (p : Space a) : IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ U} := by
    change IsOpen {z : Plane | ∃ j, Fin.append p (planeCoordinates z) ∈ (pieces j).region}
    simp only [ofPred_exists]
    exact isOpen_iUnion (fun j => (pieces j).region_fiber_open p)
  exact restrictScalarPiece P U (fun x hx => by obtain ⟨j, hj⟩ := hx; exact hsub j hj) hopen hU

def scalarPieceUnionSubdivision_reg (P : ScalarIdentityPiece A) (pieces : Fin n → ScalarIdentityPiece A)
    (hsub : ∀ j, (pieces j).region ⊆ P.region) : ScalarPieceSubdivision (scalarPieceUnion_reg P pieces hsub) where
  count := n
  piece := pieces
  subset := fun j x hx => ⟨j, hx⟩
  dense := by
    intro p z hz
    obtain ⟨j, hj⟩ := hz
    exact mem_iUnion.mpr ⟨j, subset_closure hj⟩

/-- Actual terminal subdivisions of finitely many open scalar pieces
assemble over their physical union, preserving the parent coordinates
and scalar function. Source: 09-subdivision.tex:384–401,543–555. -/
theorem exists_terminalPieceUnion_reg (P : ScalarIdentityPiece A) (pieces : Fin n → ScalarIdentityPiece A)
    (hsub : ∀ j, (pieces j).region ⊆ P.region)
    (terminal : ScalarIdentityPiece A → Prop)
    (D : ∀ j, ScalarPieceSubdivision (pieces j))
    (hterminal : ∀ j k, terminal ((D j).piece k)) :
    ∃ S : ScalarIdentityPiece A,
      S.region = {x | ∃ j, x ∈ (pieces j).region} ∧ S.coordinate = P.coordinate ∧ S.scalar = P.scalar ∧
      ∃ E : ScalarPieceSubdivision S, ∀ k, terminal (E.piece k) := by
  obtain ⟨E, hE⟩ := (scalarPieceUnionSubdivision_reg P pieces hsub).exists_compose_reg D
  refine ⟨scalarPieceUnion_reg P pieces hsub, rfl, rfl, rfl, E, ?_⟩
  intro k
  obtain ⟨j, l, hjl⟩ := hE k
  rw [hjl]
  exact hterminal j l

#print axioms exists_terminalPieceUnion_reg

end Hilbert16.ScalarSubdivision
