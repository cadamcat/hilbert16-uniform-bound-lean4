import Hilbert16.Blueprint.Subdivision.Covers.Certified
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.FarContactSubdivision
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestPoleBounds
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.NormalizedRationalBoundsGoal
import Hilbert16.ScalarSubdivision.PhysicalPoleRational
import Hilbert16.ScalarSubdivision.PhysicalScalarData
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleGeometry
import Hilbert16.ScalarSubdivision.PolePrefactorData
import Hilbert16.ScalarSubdivision.PoleSignPatterns
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PolynomialRoots
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedInitialForms
import Hilbert16.ScalarSubdivision.RationalJetFormulaGoal
import Hilbert16.ScalarSubdivision.RegularClockBands
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPoleBands
import Hilbert16.ScalarSubdivision.StratifiedPreparation
import Hilbert16.ScalarSubdivision.TranslatedRational
/-! # Initial forms on signed nearest-pole charts -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a}
    {g : MvPolynomial (Fin (a + 1 + 1)) ℝ}

theorem nearestCenterPiece_displaced_pole_norm (P : ScalarIdentityPiece A)
    (F : RegularPolynomialFactorizations g) (j : OpenPoleBand F)
    (i : Fin (poleBandCenterCount F j) × Bool) (x : Space (a + 2))
    (k : Fin (F.degree j.val)) :
    ‖(((nearestCenterPiece P (regularPoleBandCenters F j) i).coordinate x).2 : ℂ) -
      poleBandDisplacement F j i k
        (clockBasePoint (nearestCenterPiece P (regularPoleBandCenters F j) i) x)‖ =
      ‖((P.coordinate x).2 : ℂ) - F.pole j.val k (clockBasePoint P x)‖ := by
  simp only [poleBandDisplacement, nearestCenterPiece_clockBasePoint,
    nearestCenterPiece_state, centerDisplacement]
  exact translated_pole_distance _ _ _ _ (stateSign_sign i.2)

theorem nearestCenterPiece_displaced_pole_distance (P : ScalarIdentityPiece A)
    (F : RegularPolynomialFactorizations g) (j : OpenPoleBand F)
    (i : Fin (poleBandCenterCount F j) × Bool) (x : Space (a + 2))
    (hx : x ∈ (nearestCenterPiece P (regularPoleBandCenters F j) i).region)
    (k : Fin (F.degree j.val)) :
    ((nearestCenterPiece P (regularPoleBandCenters F j) i).coordinate x).2 ≤
      ‖(((nearestCenterPiece P (regularPoleBandCenters F j) i).coordinate x).2 : ℂ) -
        poleBandDisplacement F j i k
          (clockBasePoint (nearestCenterPiece P (regularPoleBandCenters F j) i) x)‖ := by
  rw [nearestCenterPiece_displaced_pole_norm, nearestCenterPiece_abs_state P _ i x hx]
  have hnear := nearestCenterPiece_nearest P (regularPoleBandCenters F j) i x hx k.castSucc
  apply hnear.trans
  have hc : (regularPoleBandCenters F j).center k.castSucc (clockBasePoint P x) =
      (F.pole j.val k (clockBasePoint P x)).re := by
    simp [regularPoleBandCenters, Fin.lastCases]
  simpa only [centerDisplacement, hc] using
    real_distance_le_pole_distance (P.coordinate x).2 (F.pole j.val k (clockBasePoint P x))

/-- Each signed nearest-pole chart has a finite physical subdivision
into zero fields, uniform boxes or normalized annuli.
Source: 09-subdivision.tex:148–340. -/
theorem nearestCenterPiece_initialForms
    (hformula : RationalJetFormulaStatement) (hupper : NormalizedRationalUpperBoundStatement)
    (P : ScalarIdentityPiece A) (f : MvPolynomial (Fin (a + 1 + 1)) ℝ)
    (hR : ∀ p τ u, P.scalar p (τ, u) =
      (fiberPolynomial f (Fin.snoc p τ)).eval u /
        (fiberPolynomial g (Fin.snoc p τ)).eval u)
    (hD : ∀ x ∈ P.region, (fiberPolynomial g (clockBasePoint P x)).eval (P.coordinate x).2 ≠ 0)
    (F : RegularPolynomialFactorizations g) (j : OpenPoleBand F)
    (i : Fin (poleBandCenterCount F j) × Bool)
    (G : FixedPoleHalfplanes (F.base j.val) (F.pole j.val)) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ScalarPieceSubdivision (nearestCenterPiece P (regularPoleBandCenters F j) i),
      ∀ k, (∀ x ∈ (D.piece k).region,
        (D.piece k).scalar (fun l => x (Fin.castAdd 2 l)) ((D.piece k).coordinate x) = 0) ∨
        (∃ B : UniformBoxForm (D.piece k), B.Certified) ∨ Nonempty (AnnulusForm (D.piece k) ε) := by
  let earlier : Fin 0 → Space (a + 1) → ℝ := fun k => Fin.elim0 k
  obtain ⟨E⟩ := preparedPoleBandWithPrefactors f F j i earlier (fun k => Fin.elim0 k)
  let Q := nearestCenterPiece P (regularPoleBandCenters F j) i
  obtain ⟨hpos, hscalar⟩ := nearestCenterPiece_rational_scalar_data P f g hR hD F j i
  have hden : ∀ x ∈ Q.region,
      (translatedPolynomial (fiberPolynomial g (clockBasePoint Q x))
        ((regularPoleBandCenters F j).center i.1 (clockBasePoint Q x)) (stateSign i.2)).eval
          (Q.coordinate x).2 ≠ 0 := by
    intro x hx
    exact poleBand_translated_denominator_ne P F j i x
      (hD x ((nearestCenterDomain P (regularPoleBandCenters F j) i).subset hx))
  apply (E.subdivision P).exists_refine_property (fun Q =>
    (∀ x ∈ Q.region, Q.scalar (fun l => x (Fin.castAdd 2 l)) (Q.coordinate x) = 0) ∨
      (∃ B : UniformBoxForm Q, B.Certified) ∨ Nonempty (AnnulusForm Q ε))
  intro k
  obtain ⟨c, hc⟩ := E.subdivision_piece P k
  rw [hc]
  exact E.prepared_initialForms hformula hupper G Q hpos hscalar hden
    (nearestCenterPiece_displaced_pole_distance P F j i) hε c

#print axioms nearestCenterPiece_displaced_pole_norm
#print axioms nearestCenterPiece_displaced_pole_distance
#print axioms nearestCenterPiece_initialForms

end Hilbert16.ScalarSubdivision
