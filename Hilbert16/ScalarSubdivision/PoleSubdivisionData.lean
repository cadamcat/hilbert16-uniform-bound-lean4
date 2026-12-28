import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.FiberInteriors
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestPoleBounds
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.PoleGeometry
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.RegularClockBands
import Hilbert16.ScalarSubdivision.RegularPoles
/-! # Recovery of the pole bands and distance estimates of subdivided pieces -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

theorem poleSubdivisionPiece_piece {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) {f : MvPolynomial (Fin (a + 1 + 1)) ℝ}
    (F : RegularPolynomialFactorizations f) (k : Fin (poleSubdivisionCount F)) :
    ∃ (j : OpenPoleBand F) (i : Fin (poleBandCenterCount F j) × Bool),
      poleSubdivisionPiece P F k = nearestCenterPiece P (regularPoleBandCenters F j) i := by
  let t := (poleSubdivisionEnumeration F).symm k
  exact ⟨t.1, t.2, rfl⟩

theorem polePieceSubdivision_piece {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) {f : MvPolynomial (Fin (a + 1 + 1)) ℝ}
    (F : RegularPolynomialFactorizations f)
    (hnonzero : NonzeroClockFibers P f)
    (k : Fin (polePieceSubdivision P F hnonzero).count) :
    ∃ (j : OpenPoleBand F) (i : Fin (poleBandCenterCount F j) × Bool),
      (polePieceSubdivision P F hnonzero).piece k =
        nearestCenterPiece P (regularPoleBandCenters F j) i := by
  let k' := Fin.cast (polePieceSubdivision_count P F hnonzero) k
  have heq : (polePieceSubdivision P F hnonzero).piece k = poleSubdivisionPiece P F k' := by
    simpa only [k', Fin.cast_cast, Fin.cast_refl, id_eq] using
      polePieceSubdivision_piece_cast P F hnonzero k'
  rw [heq]
  exact poleSubdivisionPiece_piece P F k'

theorem regularPoleBandPiece_all_roots {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) {f : MvPolynomial (Fin (a + 1 + 1)) ℝ}
    (F : RegularPolynomialFactorizations f) (j : OpenPoleBand F)
    (i : Fin (poleBandCenterCount F j) × Bool) (x : Space (a + 2))
    (hx : x ∈ (nearestCenterPiece P (regularPoleBandCenters F j) i).region)
    (z : ℂ) (hz : MvPolynomial.eval₂ Complex.ofRealHom
      (Fin.snoc (fun k => (clockBasePoint P x k : ℂ)) z) f = 0) :
    ((nearestCenterPiece P (regularPoleBandCenters F j) i).coordinate x).2 ≤
      ‖((P.coordinate x).2 : ℂ) - z‖ := by
  have hbase : clockBasePoint P x ∈ F.base j.val := (physicalFiberInterior_subset _ hx).1.2
  obtain ⟨k, rfl⟩ := F.root_covered j.val (clockBasePoint P x) hbase z hz
  rw [nearestCenterPiece_abs_state P _ i x hx]
  have hnear := nearestCenterPiece_nearest P (regularPoleBandCenters F j) i x hx k.castSucc
  apply hnear.trans
  have hc : (regularPoleBandCenters F j).center k.castSucc (clockBasePoint P x) =
      (F.pole j.val k (clockBasePoint P x)).re := by
    simp [regularPoleBandCenters, Fin.lastCases]
  simpa only [centerDisplacement, hc] using
    real_distance_le_pole_distance (P.coordinate x).2 (F.pole j.val k (clockBasePoint P x))

theorem polePieceSubdivision_positive_state {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) {f : MvPolynomial (Fin (a + 1 + 1)) ℝ}
    (F : RegularPolynomialFactorizations f)
    (hnonzero : NonzeroClockFibers P f)
    (k : Fin (@polePieceSubdivision d a A P f F hnonzero).count) (x : Space (a + 2))
    (hx : x ∈ ((@polePieceSubdivision d a A P f F hnonzero).piece k).region) :
    0 < (((@polePieceSubdivision d a A P f F hnonzero).piece k).coordinate x).2 := by
  obtain ⟨j, i, heq⟩ := polePieceSubdivision_piece P F hnonzero k
  rw [heq] at hx ⊢
  exact movingCenterPiece_positive_state P ((regularPoleBandCenters F j).single i.1).value
    (stateSign_sign i.2) (nearestCenterDomain P (regularPoleBandCenters F j) i) x hx

theorem polePieceSubdivision_all_roots {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) {f : MvPolynomial (Fin (a + 1 + 1)) ℝ}
    (F : RegularPolynomialFactorizations f) (hnonzero : NonzeroClockFibers P f)
    (k : Fin (polePieceSubdivision P F hnonzero).count) (x : Space (a + 2))
    (hx : x ∈ ((polePieceSubdivision P F hnonzero).piece k).region)
    (z : ℂ) (hz : MvPolynomial.eval₂ Complex.ofRealHom
      (Fin.snoc (fun i => (clockBasePoint P x i : ℂ)) z) f = 0) :
    (((polePieceSubdivision P F hnonzero).piece k).coordinate x).2 ≤
      ‖((P.coordinate x).2 : ℂ) - z‖ := by
  obtain ⟨j, i, heq⟩ := polePieceSubdivision_piece P F hnonzero k
  rw [heq] at hx ⊢
  exact regularPoleBandPiece_all_roots P F j i x hx z hz

#print axioms polePieceSubdivision_all_roots

#print axioms polePieceSubdivision_piece
#print axioms regularPoleBandPiece_all_roots
#print axioms polePieceSubdivision_positive_state

end Hilbert16.ScalarSubdivision
