import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ActualScalarDefinability
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinableImages
import Hilbert16.ScalarSubdivision.FiberInteriors
import Hilbert16.ScalarSubdivision.ScalarChartRooms
/-! # Actual scalar coordinate domains and their definable fields -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

def scalarCoordinateTuple (P : ScalarIdentityPiece A) (x : Space (a + 2)) : Space (a + 2) :=
  Fin.append (fun j => x (Fin.castAdd 2 j)) (planeCoordinates (P.coordinate x))

def scalarCoordinateDomain (P : ScalarIdentityPiece A) : Set (Space (a + 2)) :=
  scalarCoordinateTuple P '' P.region

def scalarCoordinateValue (P : ScalarIdentityPiece A) (y : Space (a + 2)) : ℝ :=
  P.scalar (fun j => y (Fin.castAdd 2 j)) (y (Fin.natAdd a 0), y (Fin.natAdd a 1))

theorem scalarCoordinateTuple_definable (P : ScalarIdentityPiece A) (j : Fin (a + 2)) :
    GloballySubanalyticOn P.region (fun x => scalarCoordinateTuple P x j) := by
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · simpa only [scalarCoordinateTuple, Fin.append_left, MvPolynomial.eval_X] using
      globallySubanalytic_polynomialGraphOn P.region_definable (MvPolynomial.X (Fin.castAdd 2 k))
  · fin_cases k
    · simpa [scalarCoordinateTuple, planeCoordinates] using P.coordinate_definable 0
    · simpa [scalarCoordinateTuple, planeCoordinates] using P.coordinate_definable 1

theorem scalarCoordinateDomain_definable (P : ScalarIdentityPiece A) :
    GloballySubanalytic (scalarCoordinateDomain P) :=
  globallySubanalytic_definable_image P.region_definable (scalarCoordinateTuple P)
    (scalarCoordinateTuple_definable P)

/-- The exact scalar field is definable on its actual coordinate image.
Source: 09-subdivision.tex:355–363,407–419. -/
theorem scalarCoordinateValue_definable (P : ScalarIdentityPiece A) :
    GloballySubanalyticOn (scalarCoordinateDomain P) (scalarCoordinateValue P) := by
  have hvalue : GloballySubanalyticOn P.region
      (fun x => scalarCoordinateValue P (scalarCoordinateTuple P x)) := by
    simpa [scalarCoordinateValue, scalarCoordinateTuple, planeCoordinates] using
      ScalarIdentityPiece.actual_scalar_definable P
  have hgraph := globallySubanalytic_definable_image P.region_definable
    (fun x => Fin.snoc (scalarCoordinateTuple P x) (scalarCoordinateValue P (scalarCoordinateTuple P x)))
    (fun j => Fin.lastCases
      (by simpa only [Fin.snoc_last] using hvalue)
      (fun k => by simpa only [Fin.snoc_castSucc] using scalarCoordinateTuple_definable P k) j)
  unfold GloballySubanalyticOn
  convert hgraph using 1
  ext q
  change (Fin.init q ∈ scalarCoordinateDomain P ∧
    q (Fin.last (a + 2)) = scalarCoordinateValue P (Fin.init q)) ↔
      ∃ x ∈ P.region, Fin.snoc (scalarCoordinateTuple P x)
        (scalarCoordinateValue P (scalarCoordinateTuple P x)) = q
  constructor
  · rintro ⟨⟨x, hx, htuple⟩, hvalue⟩
    refine ⟨x, hx, ?_⟩
    rw [htuple, ← hvalue, Fin.snoc_init_self]
  · rintro ⟨x, hx, hq⟩
    have htuple := congrArg Fin.init hq
    have hvalue := congrArg (fun y : Space (a + 2 + 1) => y (Fin.last (a + 2))) hq
    simp only [Fin.init_snoc] at htuple
    simp only [Fin.snoc_last] at hvalue
    exact ⟨⟨x, hx, htuple⟩, by rw [← htuple]; exact hvalue.symm⟩

theorem scalarCoordinateDomain_mem_iff (P : ScalarIdentityPiece A) (p : Space a) (q : Plane) :
    Fin.append p (planeCoordinates q) ∈ scalarCoordinateDomain P ↔
      ∃ z : Plane, Fin.append p (planeCoordinates z) ∈ P.region ∧
        P.coordinate (Fin.append p (planeCoordinates z)) = q := by
  constructor
  · rintro ⟨x, hx, heq⟩
    let z : Plane := (x (Fin.natAdd a 0), x (Fin.natAdd a 1))
    have hparam : (fun j : Fin a => x (Fin.castAdd 2 j)) = p := by
      funext j
      simpa only [scalarCoordinateTuple, Fin.append_left] using congr_fun heq (Fin.castAdd 2 j)
    have hxphys : Fin.append p (planeCoordinates z) = x := by
      simpa only [hparam] using physicalTuple_reconstruction x
    have hcoordinate : P.coordinate x = q := by
      apply Prod.ext
      · simpa [scalarCoordinateTuple, planeCoordinates] using congr_fun heq (Fin.natAdd a 0)
      · simpa [scalarCoordinateTuple, planeCoordinates] using congr_fun heq (Fin.natAdd a 1)
    exact ⟨z, by rwa [hxphys], by rwa [hxphys]⟩
  · rintro ⟨z, hz, hcoordinate⟩
    refine ⟨Fin.append p (planeCoordinates z), hz, ?_⟩
    simp only [scalarCoordinateTuple, Fin.append_left, hcoordinate]

/-- Actual physical openness transfers to the full two-dimensional scalar
coordinate fiber. Source: 09-subdivision.tex:365–379. -/
theorem scalarCoordinateDomain_fiber_open (P : ScalarIdentityPiece A) (p : Space a) :
    IsOpen {q : Plane | Fin.append p (planeCoordinates q) ∈ scalarCoordinateDomain P} := by
  have heq : {q : Plane | Fin.append p (planeCoordinates q) ∈ scalarCoordinateDomain P} =
      (fun z : Plane => P.coordinate (Fin.append p (planeCoordinates z))) ''
        {z | Fin.append p (planeCoordinates z) ∈ P.region} := by
    ext q
    exact scalarCoordinateDomain_mem_iff P p q
  rw [heq]
  apply isOpen_iff_mem_nhds.mpr
  rintro q ⟨z, hz, rfl⟩
  exact ScalarIdentityPiece.coordinate_image_mem_nhds P p z hz

#print axioms scalarCoordinateDomain_definable
#print axioms scalarCoordinateValue_definable
#print axioms scalarCoordinateDomain_mem_iff
#print axioms scalarCoordinateDomain_fiber_open

end Hilbert16.ScalarSubdivision
