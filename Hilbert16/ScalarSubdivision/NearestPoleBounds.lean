import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.FiberInteriors
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.PoleGeometry
import Hilbert16.ScalarSubdivision.PolynomialRoots
import Hilbert16.ScalarSubdivision.RegularPoles
/-! # Pole-distance bounds on the actual nearest-center charts -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic)

theorem RegularPolynomialFactorizations.root_covered {n : ℕ}
    {f : MvPolynomial (Fin (n + 1)) ℝ} (F : RegularPolynomialFactorizations f)
    (j : Fin F.count) (p : Space n) (hp : p ∈ F.base j) (z : ℂ)
    (hz : MvPolynomial.eval₂ Complex.ofRealHom (Fin.snoc (fun k => (p k : ℂ)) z) f = 0) :
    ∃ k, z = F.pole j k p := by
  classical
  have hlead : ((fiberPolynomial f p).leadingCoeff : ℂ) ≠ 0 := by
    exact_mod_cast Polynomial.leadingCoeff_ne_zero.mpr (F.nonzero j p hp)
  have h := F.eval j p hp z
  rw [hz] at h
  have hprod : (∏ k, (z - F.pole j k p)) = 0 := (mul_eq_zero.mp h.symm).resolve_left hlead
  obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.mp hprod
  exact ⟨k, sub_eq_zero.mp hk⟩

theorem nearestCenterPiece_state {d a q : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) (C : ClockBandCenters a q) (i : Fin q × Bool)
    (x : Space (a + 2)) :
    ((nearestCenterPiece P C i).coordinate x).2 = stateSign i.2 * centerDisplacement P C i.1 x := by
  change stateSign i.2 * ((P.coordinate x).2 -
      C.center i.1 (Fin.snoc (fun k => x (Fin.castAdd 2 k)) (P.coordinate x).1)) =
    stateSign i.2 * ((P.coordinate x).2 - C.center i.1 (clockBasePoint P x))
  rw [clockBasePoint_eq]

theorem nearestCenterPiece_abs_state {d a q : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) (C : ClockBandCenters a q) (i : Fin q × Bool)
    (x : Space (a + 2)) (hx : x ∈ (nearestCenterPiece P C i).region) :
    ((nearestCenterPiece P C i).coordinate x).2 = |centerDisplacement P C i.1 x| := by
  have hpos := movingCenterPiece_positive_state P (C.single i.1).value (stateSign_sign i.2)
    (nearestCenterDomain P C i) x hx
  change 0 < ((nearestCenterPiece P C i).coordinate x).2 at hpos
  rw [nearestCenterPiece_state] at hpos ⊢
  exact positive_signed_state_eq_abs (stateSign i.2) (P.coordinate x).2
    (C.center i.1 (clockBasePoint P x)) (stateSign_sign i.2) hpos

theorem nearestPolePiece_distance {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) {f : MvPolynomial (Fin (a + 1 + 1)) ℝ}
    (F : RegularPolynomialFactorizations f) (j : Fin F.count)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ F.base j})
    (i : Fin (F.degree j) × Bool) (x : Space (a + 2))
    (hx : x ∈ (nearestCenterPiece P (poleClockBandCenters F j hopen) i).region)
    (k : Fin (F.degree j)) :
    ((nearestCenterPiece P (poleClockBandCenters F j hopen) i).coordinate x).2 ≤
      ‖((P.coordinate x).2 : ℂ) - F.pole j k (clockBasePoint P x)‖ := by
  rw [nearestCenterPiece_abs_state P _ i x hx]
  exact (nearestCenterPiece_nearest P _ i x hx k).trans
    (real_distance_le_pole_distance (P.coordinate x).2 (F.pole j k (clockBasePoint P x)))

/-- Every actual complex root is controlled, including all repeated and
nonreal denominator roots. Source: 09-subdivision.tex:158–170. -/
theorem nearestPolePiece_all_roots {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) {f : MvPolynomial (Fin (a + 1 + 1)) ℝ}
    (F : RegularPolynomialFactorizations f) (j : Fin F.count)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ F.base j})
    (i : Fin (F.degree j) × Bool) (x : Space (a + 2))
    (hx : x ∈ (nearestCenterPiece P (poleClockBandCenters F j hopen) i).region)
    (z : ℂ) (hz : MvPolynomial.eval₂ Complex.ofRealHom
      (Fin.snoc (fun k => (clockBasePoint P x k : ℂ)) z) f = 0) :
    ((nearestCenterPiece P (poleClockBandCenters F j hopen) i).coordinate x).2 ≤
      ‖((P.coordinate x).2 : ℂ) - z‖ := by
  have hbase : clockBasePoint P x ∈ F.base j := (physicalFiberInterior_subset _ hx).1.2
  obtain ⟨k, rfl⟩ := F.root_covered j (clockBasePoint P x) hbase z hz
  exact nearestPolePiece_distance P F j hopen i x hx k

/-- A constant nonzero denominator uses the zero center. -/
def zeroClockBandCenters {a : ℕ} (B : Set (Space (a + 1))) (hB : GloballySubanalytic B)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ B}) : ClockBandCenters a 1 where
  base := B
  base_definable := hB
  fiber_open := hopen
  center := fun _ _ => 0
  center_definable _ := by simpa using globallySubanalytic_polynomialGraphOn hB 0
  center_analytic _ := analyticOn_const

#print axioms RegularPolynomialFactorizations.root_covered
#print axioms nearestPolePiece_all_roots

end Hilbert16.ScalarSubdivision
