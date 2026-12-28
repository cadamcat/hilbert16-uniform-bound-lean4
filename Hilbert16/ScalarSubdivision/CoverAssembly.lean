import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.Subdivision.Covers.ScalarCover
import Hilbert16.Blueprint.Subdivision.Covers.ScalarCoverRefinement
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Challenge
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.FiberFrontiers
import Hilbert16.ScalarSubdivision.FiberInteriors
/-! # Finite physical subdivisions and preservation of actual boundaries -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic)

theorem globallySubanalytic_exists_fin {n m : ℕ} (S : Fin m → Set (Space n))
    (hS : ∀ j, GloballySubanalytic (S j)) :
    GloballySubanalytic {x | ∃ j, x ∈ S j} := by
  classical
  convert (globallySubanalytic_forall_fin (fun j => (S j)ᶜ) (fun j => (hS j).compl)).compl using 1
  ext x
  simp

/-- The new physical pieces are dense in the old piece, with a finite
number of pieces on each fixed parameter fiber. -/
structure ScalarPieceSubdivision {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) where
  count : ℕ
  piece : Fin count → ScalarIdentityPiece A
  subset : ∀ j, (piece j).region ⊆ P.region
  dense : ∀ p, {z : Plane | Fin.append p (planeCoordinates z) ∈ P.region} ⊆
    ⋃ j, closure {z : Plane | Fin.append p (planeCoordinates z) ∈ (piece j).region}

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

theorem ScalarPieceSubdivision.closure_subset {P : ScalarIdentityPiece A}
    (D : ScalarPieceSubdivision P) (p : Space a) :
    closure {z : Plane | Fin.append p (planeCoordinates z) ∈ P.region} ⊆
      ⋃ j, closure {z : Plane | Fin.append p (planeCoordinates z) ∈ (D.piece j).region} :=
  closure_minimal (D.dense p) (isClosed_iUnion_of_finite (fun _ => isClosed_closure))

theorem ScalarPieceSubdivision.frontier_subset {P : ScalarIdentityPiece A}
    (D : ScalarPieceSubdivision P) (p : Space a) (z : Plane)
    (hz : z ∈ frontier {w : Plane | Fin.append p (planeCoordinates w) ∈ P.region}) :
    ∃ j, z ∈ frontier {w : Plane | Fin.append p (planeCoordinates w) ∈ (D.piece j).region} := by
  rw [(P.region_fiber_open p).frontier_eq] at hz
  obtain ⟨j, hj⟩ := mem_iUnion.mp (D.closure_subset p hz.1)
  refine ⟨j, ?_⟩
  rw [((D.piece j).region_fiber_open p).frontier_eq]
  exact ⟨hj, fun h => hz.2 (D.subset j h)⟩

theorem ScalarPieceSubdivision.covers {P : ScalarIdentityPiece A}
    (D : ScalarPieceSubdivision P) (p : Space a) (z : Plane)
    (hz : Fin.append p (planeCoordinates z) ∈ P.region) :
    ∃ j, Fin.append p (planeCoordinates z) ∈ (D.piece j).region ∨
      z ∈ frontier {w : Plane | Fin.append p (planeCoordinates w) ∈ (D.piece j).region} := by
  obtain ⟨j, hj⟩ := mem_iUnion.mp (D.dense p hz)
  exact ⟨j, by simpa only [closure_eq_self_union_frontier, mem_union, mem_setOf_eq] using hj⟩

def assembledCover (S : ScalarCover A) (D : ∀ j, ScalarPieceSubdivision (S.piece j)) :
    ScalarCover A := by
  classical
  let I := (j : Fin S.count) × Fin (D j).count
  let e := Fintype.equivFin I
  let Q (k : Fin (Fintype.card I)) := (D (e.symm k).1).piece (e.symm k).2
  refine {
    count := Fintype.card I
    piece := Q
    boundary := {x | ∃ k, x ∈ physicalFiberFrontier (Q k).region}
    boundary_definable := globallySubanalytic_exists_fin _
      (fun k => globallySubanalytic_physicalFiberFrontier (Q k).region_definable)
    covers := ?_
    boundary_actual := ?_ }
  · intro p z hz hV
    have hex : ∃ j, Fin.append p (planeCoordinates z) ∈ (S.piece j).region ∨
        z ∈ frontier {w : Plane | Fin.append p (planeCoordinates w) ∈ (S.piece j).region} := by
      rcases S.covers p z hz hV with hb | ⟨j, hj⟩
      · obtain ⟨j, hj⟩ := (S.boundary_actual p z).mp hb
        exact ⟨j, Or.inr hj⟩
      · exact ⟨j, Or.inl hj⟩
    obtain ⟨j, hj⟩ := hex
    have hex' : ∃ k, Fin.append p (planeCoordinates z) ∈ ((D j).piece k).region ∨
        z ∈ frontier {w : Plane | Fin.append p (planeCoordinates w) ∈ ((D j).piece k).region} := by
      rcases hj with hi | hb
      · exact (D j).covers p z hi
      · obtain ⟨k, hk⟩ := (D j).frontier_subset p z hb
        exact ⟨k, Or.inr hk⟩
    obtain ⟨k, hk⟩ := hex'
    have hQ : Q (e ⟨j, k⟩) = (D j).piece k := by
      exact congrArg (fun t : I => (D t.1).piece t.2) (e.symm_apply_apply ⟨j, k⟩)
    rcases hk with hi | hb
    · right
      exact ⟨e ⟨j, k⟩, by rwa [hQ]⟩
    · left
      refine ⟨e ⟨j, k⟩, ?_⟩
      rw [hQ, mem_physicalFiberFrontier_iff _ p (((D j).piece k).region_fiber_open p)]
      exact hb
  · intro p z
    exact exists_congr (fun k => mem_physicalFiberFrontier_iff _ p ((Q k).region_fiber_open p) z)

def assembledRefinement (S : ScalarCover A) (D : ∀ j, ScalarPieceSubdivision (S.piece j)) :
    ScalarCoverRefinement S (assembledCover S D) := by
  classical
  let I := (j : Fin S.count) × Fin (D j).count
  let e := Fintype.equivFin I
  refine { parent := fun k => (e.symm k).1
           subset := fun k => (D (e.symm k).1).subset (e.symm k).2
           old_boundary := ?_ }
  intro x hx
  let p : Space a := fun i => x (Fin.castAdd 2 i)
  let z : Plane := (x (Fin.natAdd a 0), x (Fin.natAdd a 1))
  have heq : Fin.append p (planeCoordinates z) = x := physicalTuple_reconstruction x
  obtain ⟨j, hj⟩ := (S.boundary_actual p z).mp (by rwa [heq])
  obtain ⟨k, hk⟩ := (D j).frontier_subset p z hj
  have hb := ((assembledCover S D).boundary_actual p z).mpr
    ⟨e ⟨j, k⟩, by
      change z ∈ frontier {w : Plane | Fin.append p (planeCoordinates w) ∈
        ((D (e.symm (e ⟨j, k⟩)).1).piece (e.symm (e ⟨j, k⟩)).2).region}
      have hpiece : (D (e.symm (e ⟨j, k⟩)).1).piece (e.symm (e ⟨j, k⟩)).2 = (D j).piece k :=
        congrArg (fun t : I => (D t.1).piece t.2) (e.symm_apply_apply ⟨j, k⟩)
      rw [hpiece]
      exact hk⟩
  simpa only [heq] using hb

#print axioms assembledCover
#print axioms assembledRefinement

end Hilbert16.ScalarSubdivision
