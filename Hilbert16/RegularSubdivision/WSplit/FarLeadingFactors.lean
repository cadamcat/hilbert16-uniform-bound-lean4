import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.WSplit.PoleBandData
import Hilbert16.RegularSubdivision.WSplit.PoleSubdivision
import Hilbert16.RegularSubdivision.WSplit.PolyFamily
import Hilbert16.RegularSubdivision.WSplit.PreparedFarEstimates
import Hilbert16.RegularSubdivision.WSplit.PreparedNumerators
import Hilbert16.RegularSubdivision.WSplit.PreparedPoleRadii
import Hilbert16.RegularSubdivision.WSplit.PreparedRadiusCuts
import Hilbert16.RegularSubdivision.WSplit.PreparedRadiusRegularity
import Hilbert16.RegularSubdivision.WSplit.RegularClockBands
import Hilbert16.RegularSubdivision.WSplit.RegularPoles
import Hilbert16.RegularSubdivision.WSplit.StratifiedPoleBands
import Hilbert16.RegularSubdivision.WSplit.TranslatedCoefficients
import Hilbert16.ScalarSubdivision.CellFibers
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.FarLeadingFactors
import Hilbert16.ScalarSubdivision.FiberInteriors
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestPoleBounds
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.NormalizedNumerator
import Hilbert16.ScalarSubdivision.PhysicalNumeratorCuts
import Hilbert16.ScalarSubdivision.PhysicalRadiusCuts
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleGeometry
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PoleSubdivisionData
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedNumerators
import Hilbert16.ScalarSubdivision.RadiusCutSubdivision
import Hilbert16.ScalarSubdivision.RadiusFamily
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPreparation
/-! # Exact normalized numerator factors on prepared far charts -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

theorem polynomial_eval_leading_factorization_w {N : ℕ} (Q : Polynomial ℝ)
    (hQ : Q.natDegree ≤ N) (r : Fin (N + 1)) {u : ℝ}
    (hu : u ≠ 0) (hr : Q.coeff r.val ≠ 0) :
    Q.eval u = Q.coeff r.val * u ^ r.val *
      (1 + numeratorCorrection (fun l : Fin (N + 1) => Q.coeff l.val) r u) := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hQ)]
  rw [← Fin.sum_univ_eq_sum_range (fun l => Q.coeff l * u ^ l)]
  exact
    numerator_leading_factorization (fun l : Fin (N + 1) => Q.coeff l.val) r hu hr

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : PolyFamily_w (a + 1)} {F : RegularPolynomialFactorizations_w g}
    {j : OpenPoleBand_w F} {i : Fin (poleBandCenterCount_w F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

theorem poleBandNumerator_leading_factorization_w
    (f : PolyFamily_w (a + 1)) (F : RegularPolynomialFactorizations_w g)
    (j : OpenPoleBand_w F) (i : Fin (poleBandCenterCount_w F j) × Bool)
    (v : Space (a + 1)) (r : Fin (max f.totalDegree g.totalDegree + 1))
    {u : ℝ} (hu : u ≠ 0) (hr : poleBandCoefficients_w f F j i r v ≠ 0) :
    (poleBandNumerator_w f F j i v).eval u =
      poleBandCoefficients_w f F j i r v * u ^ r.val *
        (1 + numeratorCorrection (fun l => poleBandCoefficients_w f F j i l v) r u) :=
  polynomial_eval_leading_factorization_w _ (poleBandNumerator_degree_w f F j i v) r hu hr

/-- The normalized factor and its true logarithmic derivative have
explicit bounds on the actual fixed-leading physical piece.
Source: 09-subdivision.tex:213–254. -/
theorem PreparedPoleBand_w.far_leading_factor
    (E : PreparedPoleBand_w f F j i earlier) (P : ScalarIdentityPiece A)
    (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (c : OpenStratifiedClockCell E.preparation) (H δ : ℝ)
    (b : Fin (Fintype.card (RadiusIndex (F.degree j.val)
      (max f.totalDegree g.totalDegree))) → Bool)
    (r : Fin (max f.totalDegree g.totalDegree + 1)) (x : Space (a + 2))
    (hx : x ∈ (dominantNumeratorPiece _ (E.farNumeratorFamily P c H b) δ r).region) :
    let v := clockBasePoint P x
    let u := (P.coordinate x).2
    let n := fun l => poleBandCoefficients_w f F j i l v
    n r ≠ 0 ∧
      (poleBandNumerator_w f F j i v).eval u =
        n r * u ^ r.val * (1 + numeratorCorrection n r u) ∧
      |numeratorCorrection n r u| ≤ (↑(max f.totalDegree g.totalDegree) : ℝ) * δ ∧
      |u * deriv (numeratorCorrection n r) u| ≤
        (↑(max f.totalDegree g.totalDegree) : ℝ) ^ 2 * δ := by
  have hu : 0 < (P.coordinate x).2 := hpos x hx.1.1.1
  obtain ⟨hr, hdom⟩ := dominantNumeratorPiece_ratios _ (E.farNumeratorFamily P c H b) δ r x hx
  have hb := numeratorCorrection_bounds (fun l => poleBandCoefficients_w f F j i l (clockBasePoint P x))
    r hu hdom
  exact ⟨hr, poleBandNumerator_leading_factorization_w f F j i _ r (ne_of_gt hu) hr, hb.1,
    by rw [numeratorCorrection_log_deriv _ r (ne_of_gt hu)]; exact hb.2⟩

theorem PreparedPoleBand_w.far_leading_factor_small
    (E : PreparedPoleBand_w f F j i earlier) (P : ScalarIdentityPiece A)
    (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (c : OpenStratifiedClockCell E.preparation) (H δ ε : ℝ)
    (b : Fin (Fintype.card (RadiusIndex (F.degree j.val)
      (max f.totalDegree g.totalDegree))) → Bool)
    (r : Fin (max f.totalDegree g.totalDegree + 1)) (x : Space (a + 2))
    (hx : x ∈ (dominantNumeratorPiece _ (E.farNumeratorFamily P c H b) δ r).region)
    (hsmall : (↑(max f.totalDegree g.totalDegree) : ℝ) *
      ((↑(max f.totalDegree g.totalDegree) : ℝ) + 1) * δ < ε) :
    let n := fun l => poleBandCoefficients_w f F j i l (clockBasePoint P x)
    let u := (P.coordinate x).2
    |numeratorCorrection n r u| + |u * deriv (numeratorCorrection n r) u| < ε := by
  have hu := hpos x hx.1.1.1
  have hdom := (dominantNumeratorPiece_ratios _ (E.farNumeratorFamily P c H b) δ r x hx).2
  exact numeratorCorrection_small _ r hu hdom hsmall

theorem PreparedPoleBand_w.far_numerator_nonzero
    (E : PreparedPoleBand_w f F j i earlier) (P : ScalarIdentityPiece A)
    (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (c : OpenStratifiedClockCell E.preparation) (H δ : ℝ)
    (b : Fin (Fintype.card (RadiusIndex (F.degree j.val)
      (max f.totalDegree g.totalDegree))) → Bool)
    (r : Fin (max f.totalDegree g.totalDegree + 1)) (x : Space (a + 2))
    (hx : x ∈ (dominantNumeratorPiece _ (E.farNumeratorFamily P c H b) δ r).region)
    (hsmall : (↑(max f.totalDegree g.totalDegree) : ℝ) * δ < 1) :
    (poleBandNumerator_w f F j i (clockBasePoint P x)).eval (P.coordinate x).2 ≠ 0 := by
  obtain ⟨hr, heq, hb, _⟩ := E.far_leading_factor P hpos c H δ b r x hx
  rw [heq]
  apply mul_ne_zero (mul_ne_zero hr (pow_ne_zero _ (ne_of_gt (hpos x hx.1.1.1))))
  apply ne_of_gt
  have h := (abs_lt.mp (hb.trans_lt hsmall)).1
  linarith

#print axioms polynomial_eval_leading_factorization_w
#print axioms PreparedPoleBand_w.far_leading_factor
#print axioms PreparedPoleBand_w.far_leading_factor_small
#print axioms PreparedPoleBand_w.far_numerator_nonzero

end Hilbert16.ScalarSubdivision
