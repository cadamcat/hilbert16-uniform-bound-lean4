import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.PlaneStateJetSmoothness
import Hilbert16.ScalarSubdivision.ScalarCoordinateDomains
import Hilbert16.ScalarSubdivision.ScalarCoordinateSmoothness
import Hilbert16.ScalarSubdivision.ScalarJetBounds
import Hilbert16.ScalarSubdivision.ScalarStateJets
/-! # Definable continuous state jets on actual physical fibers -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalyticOn)
open scoped Topology ContDiff

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

def physicalScalarJet (P : ScalarIdentityPiece A) (k : ℕ) (x : Space (a + 2)) : ℝ :=
  scalarStateJet P k (scalarCoordinateTuple P x)

theorem physicalScalarJet_definable (P : ScalarIdentityPiece A) (B : UniformBoxForm P) (k : ℕ) :
    GloballySubanalyticOn P.region (physicalScalarJet P k) := by
  have h := globallySubanalyticOn_comp_tuple P.region_definable
    (fun j x => scalarCoordinateTuple P x j) (scalarCoordinateTuple_definable P)
    (scalarStateJet_definable P B k)
  exact globallySubanalyticOn_mono h P.region_definable (fun x hx => ⟨hx, x, hx, rfl⟩)

theorem scalarStateJet_append (P : ScalarIdentityPiece A) (p : Space a) (k : ℕ) (q : Plane) :
    scalarStateJet P k (Fin.append p (planeCoordinates q)) = planeStateJet (P.scalar p) k q := by
  rw [scalarStateTuple_eq]
  simp only [scalarStateJet, lastCoordinateJet, planeStateJet, Fin.init_snoc, Fin.snoc_last]
  congr 2
  funext t
  rw [← scalarStateTuple_eq]
  simp only [scalarCoordinateValue, Fin.append_left, Fin.append_right, planeCoordinates,
    Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Every state jet of an arbitrary actual scalar chart is continuous
on each physical fiber.
Source: 09-subdivision.tex:355–363,403–419. -/
theorem physicalScalarJet_continuousOn (P : ScalarIdentityPiece A) (k : ℕ) (p : Space a) :
    ContinuousOn (fun z : Plane => physicalScalarJet P k (Fin.append p (planeCoordinates z)))
      {z | Fin.append p (planeCoordinates z) ∈ P.region} := by
  have hjet := (planeStateJet_contDiffOn (scalarCoordinateDomain_fiber_open P p)
    (scalarCoordinateValue_contDiffOn P p) k).continuousOn
  have hcoord : ContinuousOn (fun z : Plane => P.coordinate (Fin.append p (planeCoordinates z)))
      {z | Fin.append p (planeCoordinates z) ∈ P.region} :=
    fun z hz => (P.coordinate_analytic p z hz).continuousAt.continuousWithinAt
  have hmap : MapsTo (fun z : Plane => P.coordinate (Fin.append p (planeCoordinates z)))
      {z | Fin.append p (planeCoordinates z) ∈ P.region}
      {q | Fin.append p (planeCoordinates q) ∈ scalarCoordinateDomain P} := by
    intro z hz
    exact (scalarCoordinateDomain_mem_iff P p _).mpr ⟨z, hz, rfl⟩
  apply (hjet.comp hcoord hmap).congr
  intro z hz
  simp only [physicalScalarJet, scalarCoordinateTuple, Fin.append_left, scalarStateJet_append]
  rfl

theorem physicalScalarJet_abs_eq_norm (P : ScalarIdentityPiece A) (B : UniformBoxForm P)
    {x : Space (a + 2)} (hx : x ∈ P.region) (k : ℕ) :
    |physicalScalarJet P k x| =
      ‖iteratedDeriv k (B.extension (fun j => x (Fin.castAdd 2 j))
        (P.coordinate x).1) ((P.coordinate x).2 : ℂ)‖ :=
  scalarStateJet_abs_eq_norm P B hx k

#print axioms physicalScalarJet_definable
#print axioms scalarStateJet_append
#print axioms physicalScalarJet_continuousOn
#print axioms physicalScalarJet_abs_eq_norm

end Hilbert16.ScalarSubdivision
