import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.PhysicalRadiusCuts
import Hilbert16.ScalarSubdivision.RestrictedSubdivision
import Hilbert16.ScalarSubdivision.ScalarRestrictions
/-! # Open physical subdivisions into overlapping slope regimes -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

def scalarLessPiece (P : ScalarIdentityPiece A) (f g : Space (a + 2) → ℝ)
    (hf : GloballySubanalyticOn P.region f) (hg : GloballySubanalyticOn P.region g)
    (hcf : ∀ p, ContinuousOn (fun z : Plane => f (Fin.append p (planeCoordinates z)))
      {z : Plane | Fin.append p (planeCoordinates z) ∈ P.region})
    (hcg : ∀ p, ContinuousOn (fun z : Plane => g (Fin.append p (planeCoordinates z)))
      {z : Plane | Fin.append p (planeCoordinates z) ∈ P.region}) : ScalarIdentityPiece A :=
  restrictScalarPiece P {x | x ∈ P.region ∧ f x < g x} (fun _ hx => hx.1)
    (scalarComparison_fiber_open P f g hcf hcg) (globallySubanalytic_lt hf hg)

def SlopeRegimeProperty (P : ScalarIdentityPiece A) (ρ : Space (a + 2) → ℝ)
    (α β : ℝ) (R : ScalarIdentityPiece A) : Prop :=
  R.coordinate = P.coordinate ∧ R.scalar = P.scalar ∧
    ((∀ x ∈ R.region, ρ x < α) ∨ (∀ x ∈ R.region, β < ρ x) ∨
      ∀ x ∈ R.region, α / 2 < ρ x ∧ ρ x < 2 * β)

/-- Three overlapping strict intervals cover every slope, including
both equality thresholds, by actual open definable physical pieces.
Source: 09-subdivision.tex:499–520. -/
theorem exists_slopeRegimeSubdivision (P : ScalarIdentityPiece A)
    (ρ : Space (a + 2) → ℝ) (hρ : GloballySubanalyticOn P.region ρ)
    (hcρ : ∀ p, ContinuousOn (fun z : Plane => ρ (Fin.append p (planeCoordinates z)))
      {z : Plane | Fin.append p (planeCoordinates z) ∈ P.region})
    {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    ∃ D : ScalarPieceSubdivision P, ∀ k, SlopeRegimeProperty P ρ α β (D.piece k) := by
  have hconst (c : ℝ) : GloballySubanalyticOn P.region (fun _ => c) := by
    simpa using globallySubanalytic_polynomialGraphOn P.region_definable (MvPolynomial.C c)
  have hcconst (c : ℝ) (p : Space a) : ContinuousOn (fun _ : Plane => c)
      {z : Plane | Fin.append p (planeCoordinates z) ∈ P.region} := continuousOn_const
  let Q₀ := scalarLessPiece P ρ (fun _ => α) hρ (hconst α) hcρ (hcconst α)
  let Q₁ := scalarLessPiece P (fun _ => β) ρ (hconst β) hρ (hcconst β) hcρ
  let Q₂ := intersectScalarPiece
    (scalarLessPiece P (fun _ => α / 2) ρ (hconst (α / 2)) hρ (hcconst (α / 2)) hcρ)
    (scalarLessPiece P ρ (fun _ => 2 * β) hρ (hconst (2 * β)) hcρ (hcconst (2 * β)))
  let piece : Fin 3 → ScalarIdentityPiece A := ![Q₀, Q₁, Q₂]
  have hsub : ∀ k, (piece k).region ⊆ P.region := by
    intro k x hx
    fin_cases k
    · exact hx.1
    · exact hx.1
    · exact hx.1.1
  have hcover : ∀ x ∈ P.region, ∃ k, x ∈ (piece k).region := by
    intro x hx
    by_cases hs : ρ x < α
    · exact ⟨0, hx, hs⟩
    · by_cases hl : β < ρ x
      · exact ⟨1, hx, hl⟩
      · refine ⟨2, ⟨hx, ?_⟩, ⟨hx, ?_⟩⟩ <;> linarith
  refine ⟨{
    count := 3
    piece := piece
    subset := hsub
    dense := ?_ }, ?_⟩
  · intro p z hz
    obtain ⟨k, hk⟩ := hcover _ hz
    exact mem_iUnion.mpr ⟨k, subset_closure hk⟩
  · intro k
    fin_cases k
    · exact ⟨rfl, rfl, Or.inl (fun x hx => hx.2)⟩
    · exact ⟨rfl, rfl, Or.inr (Or.inl (fun x hx => hx.2))⟩
    · exact ⟨rfl, rfl, Or.inr (Or.inr (fun x hx => ⟨hx.2.2, hx.1.2⟩))⟩

#print axioms scalarLessPiece
#print axioms exists_slopeRegimeSubdivision

end Hilbert16.ScalarSubdivision
