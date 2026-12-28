import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.PrecutOuterGeometry
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.PhysicalRadiusCuts
import Hilbert16.ScalarSubdivision.ScalarRestrictions
import Hilbert16.ScalarSubdivision.SignedNearCenterPieces
/-! # Open outer cutoff regions inside a signed-near chart -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The state lies below the cutoff and the center radius lies strictly
inside the outer monomial tube. Source: 09-subdivision.tex:540–571. -/
def outerCutoffRegion_reg (P : ScalarIdentityPiece A) (radius : Space (a + 2) → ℝ)
    (α δ : ℝ) : Set (Space (a + 2)) :=
  {x | x ∈ P.region ∧ (P.coordinate x).2 < δ ∧
    radius x < (α / 2) * (P.coordinate x).2}

theorem outerCutoffRegion_definable_reg (P : ScalarIdentityPiece A)
    (radius : Space (a + 2) → ℝ) (hdef : GloballySubanalyticOn P.region radius)
    (α δ : ℝ) : GloballySubanalytic (outerCutoffRegion_reg P radius α δ) := by
  have hstate : GloballySubanalyticOn P.region (fun x => (P.coordinate x).2) := by
    simpa using P.coordinate_definable 1
  have hc (c : ℝ) : GloballySubanalyticOn P.region (fun _ => c) := by
    simpa using globallySubanalytic_polynomialGraphOn P.region_definable (MvPolynomial.C c)
  have hscaled := globallySubanalyticOn_const_mul hstate (α / 2)
  have h := (globallySubanalytic_lt hstate (hc δ)).inter
    (globallySubanalytic_lt hdef hscaled)
  convert h using 1
  ext x
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _) ∧ (_ ∧ _)
  tauto

theorem outerCutoffRegion_fiber_open_reg (P : ScalarIdentityPiece A)
    (radius : Space (a + 2) → ℝ)
    (hcont : ∀ p : Space a, ContinuousOn
      (fun z : Plane => radius (Fin.append p (planeCoordinates z)))
      {z : Plane | Fin.append p (planeCoordinates z) ∈ P.region})
    (α δ : ℝ) (p : Space a) :
    IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈
      outerCutoffRegion_reg P radius α δ} := by
  have hstate (p : Space a) : ContinuousOn
      (fun z : Plane => (P.coordinate (Fin.append p (planeCoordinates z))).2)
      {z : Plane | Fin.append p (planeCoordinates z) ∈ P.region} :=
    fun z hz => (P.coordinate_analytic p z hz).continuousAt.snd.continuousWithinAt
  have hc (c : ℝ) (p : Space a) : ContinuousOn (fun _ : Plane => c)
      {z : Plane | Fin.append p (planeCoordinates z) ∈ P.region} := continuousOn_const
  have hscaled (p : Space a) : ContinuousOn
      (fun z : Plane => (α / 2) * (P.coordinate (Fin.append p (planeCoordinates z))).2)
      {z : Plane | Fin.append p (planeCoordinates z) ∈ P.region} :=
    (hstate p).const_mul (α / 2)
  have h := (scalarComparison_fiber_open P (fun x => (P.coordinate x).2) (fun _ => δ)
      hstate (hc δ) p).inter
    (scalarComparison_fiber_open P radius (fun x => (α / 2) * (P.coordinate x).2)
      hcont hscaled p)
  convert h using 1
  ext z
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _) ∧ (_ ∧ _)
  tauto

def outerCutoffPiece_reg (P : ScalarIdentityPiece A) (radius : Space (a + 2) → ℝ)
    (hdef : GloballySubanalyticOn P.region radius)
    (hcont : ∀ p : Space a, ContinuousOn
      (fun z : Plane => radius (Fin.append p (planeCoordinates z)))
      {z : Plane | Fin.append p (planeCoordinates z) ∈ P.region})
    (α δ : ℝ) : ScalarIdentityPiece A :=
  restrictScalarPiece P (outerCutoffRegion_reg P radius α δ) (fun _ hx => hx.1)
    (outerCutoffRegion_fiber_open_reg P radius hcont α δ)
    (outerCutoffRegion_definable_reg P radius hdef α δ)

/-- Membership gives the cutoff and the non-strict radius tube used by
the outer annulus. Source: 09-subdivision.tex:540–571. -/
theorem outerCutoffPiece_bounds_reg (P : ScalarIdentityPiece A)
    (radius : Space (a + 2) → ℝ) (hdef : GloballySubanalyticOn P.region radius)
    (hcont : ∀ p : Space a, ContinuousOn
      (fun z : Plane => radius (Fin.append p (planeCoordinates z)))
      {z : Plane | Fin.append p (planeCoordinates z) ∈ P.region})
    (α δ : ℝ) {x : Space (a + 2)} (hx : x ∈ (outerCutoffPiece_reg P radius hdef hcont α δ).region) :
    ((outerCutoffPiece_reg P radius hdef hcont α δ).coordinate x).2 < δ ∧
      radius x ≤ α * ((outerCutoffPiece_reg P radius hdef hcont α δ).coordinate x).2 / 2 := by
  refine ⟨hx.2.1, ?_⟩
  have hlt : radius x < (α / 2) * (P.coordinate x).2 := hx.2.2
  have heq : (α / 2) * (P.coordinate x).2 = α * (P.coordinate x).2 / 2 := by ring
  exact (lt_of_lt_of_eq hlt heq).le

variable {P : ScalarIdentityPiece A} {B : UniformBoxForm P} {n : ℕ} {θ : ℝ}

/-- The branch radius, read on the signed-near clock, is definable on
that chart. Source: 09-subdivision.tex:540–571. -/
theorem signedNearCenterPiece_radius_definable_reg (C : RegularCriticalBranch P B n θ)
    (η : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    GloballySubanalyticOn (signedNearCenterPiece P C.center η hσ).region
      (fun x => C.radius (clockBasePoint (signedNearCenterPiece P C.center η hσ) x)) := by
  let L := signedNearCenterPiece P C.center η hσ
  have hsub := globallySubanalyticOn_comp_tuple L.region_definable (clockInput L)
    (clockInput_definable L) C.radius_definable
  have hset : {p | p ∈ L.region ∧ (fun j => clockInput L j p) ∈ C.center.base} = L.region := by
    ext p
    constructor
    · exact And.left
    · intro hp
      exact ⟨hp, signedNearCenterPiece_clockBase_mem_reg P C.center η hσ hp⟩
  rw [hset] at hsub
  change GloballySubanalyticOn L.region (fun p => C.radius (fun j => clockInput L j p))
  exact hsub

#print axioms outerCutoffRegion_definable_reg
#print axioms outerCutoffRegion_fiber_open_reg
#print axioms outerCutoffPiece_reg
#print axioms outerCutoffPiece_bounds_reg
#print axioms signedNearCenterPiece_radius_definable_reg

end Hilbert16.ScalarSubdivision
