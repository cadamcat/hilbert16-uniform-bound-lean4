import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.ScalarSubdivision.CenterSignSubdivision
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.NearCenterClockPieces
import Hilbert16.ScalarSubdivision.NearestCharts
/-! # Signed near-center charts and their actual center graph frontiers -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

def signedNearCenterPiece (P : ScalarIdentityPiece A) (C : ClockBandCenter a)
    (η : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : ScalarIdentityPiece A :=
  clockBandPiece (nearCenterClockPiece P C η) C hσ

theorem signedNearCenterPiece_coordinate (P : ScalarIdentityPiece A) (C : ClockBandCenter a)
    (η : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (x : Space (a + 2)) :
    (signedNearCenterPiece P C η hσ).coordinate x =
      ((P.coordinate x).1, σ * ((P.coordinate x).2 - C.center (clockBasePoint P x))) := by
  change ((P.coordinate x).1, σ * ((P.coordinate x).2 -
    C.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1)) = _
  rw [ClockBandCenter.value, ← clockBasePoint_eq]

theorem signedNearCenterPiece_clockBasePoint (P : ScalarIdentityPiece A) (C : ClockBandCenter a)
    (η : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    clockBasePoint (signedNearCenterPiece P C η hσ) = clockBasePoint P := by
  funext x
  rw [clockBasePoint_eq, signedNearCenterPiece_coordinate, clockBasePoint_eq]

theorem signedNearCenterPiece_state_bounds (P : ScalarIdentityPiece A) (C : ClockBandCenter a)
    (η : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {x : Space (a + 2)} (hx : x ∈ (signedNearCenterPiece P C η hσ).region) :
    0 < ((signedNearCenterPiece P C η hσ).coordinate x).2 ∧
      |((signedNearCenterPiece P C η hσ).coordinate x).2| < η := by
  have hpos := (clockBandDomain (nearCenterClockPiece P C η) C σ).positive_state x hx
  have hnear := hx.1.2
  constructor
  · exact hpos
  · rw [signedNearCenterPiece_coordinate]
    rcases hσ with rfl | rfl <;> simpa only [one_mul, neg_one_mul, abs_neg] using hnear

/-- Both signs retain the full Euler-clock center derivative in their
scalar field, on every state input. Source: 09-subdivision.tex:407–419. -/
theorem signedNearCenterPiece_scalar (P : ScalarIdentityPiece A) (C : ClockBandCenter a)
    (η : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : Space a) (τ z : ℝ) :
    (signedNearCenterPiece P C η hσ).scalar p (τ, z) =
      σ * P.scalar p (τ, C.value p τ + σ * z) - σ * τ * deriv (C.value p) τ := rfl

/-- The two signed pieces are dense in the original near-center piece;
the omitted center graph is retained on their actual physical frontiers.
Source: 09-subdivision.tex:472–474,566–573. -/
def nearCenterSignSubdivision (P : ScalarIdentityPiece A) (C : ClockBandCenter a) (η : ℝ) :
    ScalarPieceSubdivision (nearCenterClockPiece P C η) where
  count := 2
  piece := ![signedNearCenterPiece P C η (Or.inr rfl),
    signedNearCenterPiece P C η (Or.inl rfl)]
  subset j x hx := by
    fin_cases j <;> exact hx.1
  dense p z hz := by
    have hb : clockBasePoint (nearCenterClockPiece P C η) (Fin.append p (planeCoordinates z)) ∈
        C.base := hz.1.2
    exact (centerSignSubdivision (nearCenterClockPiece P C η) C).dense p ⟨hz, hb⟩

theorem near_center_graph_frontier (P : ScalarIdentityPiece A) (C : ClockBandCenter a)
    (η : ℝ) (p : Space a) (z : Plane)
    (hz : Fin.append p (planeCoordinates z) ∈ (nearCenterClockPiece P C η).region)
    (hcenter : (P.coordinate (Fin.append p (planeCoordinates z))).2 =
      C.center (clockBasePoint P (Fin.append p (planeCoordinates z)))) :
    ∃ j, z ∈ frontier {w : Plane | Fin.append p (planeCoordinates w) ∈
      ((nearCenterSignSubdivision P C η).piece j).region} := by
  have hb : clockBasePoint (nearCenterClockPiece P C η) (Fin.append p (planeCoordinates z)) ∈
      C.base := hz.1.2
  exact center_graph_frontier (nearCenterClockPiece P C η) C p z ⟨hz, hb⟩ hcenter

#print axioms signedNearCenterPiece_coordinate
#print axioms signedNearCenterPiece_clockBasePoint
#print axioms signedNearCenterPiece_state_bounds
#print axioms signedNearCenterPiece_scalar
#print axioms nearCenterSignSubdivision
#print axioms near_center_graph_frontier

end Hilbert16.ScalarSubdivision
