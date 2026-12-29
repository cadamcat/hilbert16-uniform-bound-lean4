import Hilbert16.ScalarSubdivision.SignedNearCenterPieces
import Hilbert16.ScalarSubdivision.FullCriticalPreparations
import Hilbert16.ScalarSubdivision.PreparedRationalSubdivision
import Hilbert16.ScalarSubdivision.SignedNearRationalDisks
/-! # Fixed full preparations on actual signed critical pieces -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a n m M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {B : UniformBoxForm P} {θ : ℝ} {C : RegularCriticalBranch P B n θ}
    {earlier : Fin m → Space (a + 1) → ℝ}

theorem FullCriticalPreparation.signedNear_base (F : FullCriticalPreparation C earlier)
    (Q : ScalarIdentityPiece A) (η : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {x : Space (a + 2)} (hx : x ∈ (signedNearCenterPiece Q C.center η hσ).region) :
    clockBasePoint (signedNearCenterPiece Q C.center η hσ) x ∈
      {v ∈ C.center.base | v (Fin.last a) ≠ 0} := by
  rw [signedNearCenterPiece_clockBasePoint]
  have hb : clockBasePoint Q x ∈ C.center.base := hx.1.1.2
  exact ⟨hb, ne_of_gt (C.base_clock_positive hb)⟩

end Hilbert16.ScalarSubdivision
