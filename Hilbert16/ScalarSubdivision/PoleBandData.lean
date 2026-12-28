import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ClockDerivatives
import Hilbert16.ScalarSubdivision.CoefficientStrata
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinableCoefficients
import Hilbert16.ScalarSubdivision.DefinableOperations
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PoleSubdivisionData
import Hilbert16.ScalarSubdivision.PolynomialRoots
import Hilbert16.ScalarSubdivision.PolynomialStrata
import Hilbert16.ScalarSubdivision.PreparedRadii
import Hilbert16.ScalarSubdivision.RadiusDefinability
import Hilbert16.ScalarSubdivision.RegularClockBands
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.TranslatedCoefficients
import Hilbert16.ScalarSubdivision.TranslatedRational
/-! # Complete scalar data on a signed regular pole band -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Preparation

variable {a : ℕ} {g : MvPolynomial (Fin (a + 1 + 1)) ℝ}

def poleBandDisplacement (F : RegularPolynomialFactorizations g) (j : OpenPoleBand F)
    (i : Fin (poleBandCenterCount F j) × Bool) (k : Fin (F.degree j.val))
    (v : Space (a + 1)) : ℂ :=
  (stateSign i.2 : ℂ) *
    (F.pole j.val k v - ((regularPoleBandCenters F j).center i.1 v : ℂ))

def poleBandNumerator (f : MvPolynomial (Fin (a + 1 + 1)) ℝ)
    (F : RegularPolynomialFactorizations g) (j : OpenPoleBand F)
    (i : Fin (poleBandCenterCount F j) × Bool) (v : Space (a + 1)) : Polynomial ℝ :=
  let C := (regularPoleBandCenters F j).single i.1
  translatedNumerator (fiberPolynomial f v) (fiberPolynomial g v)
    (C.center v) (stateSign i.2) (v (Fin.last a))
    (deriv (C.value (Fin.init v)) (v (Fin.last a)))

theorem poleBandNumerator_definable (f : MvPolynomial (Fin (a + 1 + 1)) ℝ)
    (F : RegularPolynomialFactorizations g) (j : OpenPoleBand F)
    (i : Fin (poleBandCenterCount F j) × Bool) :
    DefinablePolynomialFamily (F.base j.val) (poleBandNumerator f F j i) := by
  exact ((regularPoleBandCenters F j).single i.1).translatedNumerator_definable f g (stateSign i.2)

theorem poleBandNumerator_degree (f : MvPolynomial (Fin (a + 1 + 1)) ℝ)
    (F : RegularPolynomialFactorizations g) (j : OpenPoleBand F)
    (i : Fin (poleBandCenterCount F j) × Bool) (v : Space (a + 1)) :
    (poleBandNumerator f F j i v).natDegree ≤ max f.totalDegree g.totalDegree := by
  exact (natDegree_translatedNumerator_le _ _ _ _ _ _).trans
    (max_le_max (natDegree_fiberPolynomial_le f v) (natDegree_fiberPolynomial_le g v))

def poleBandCoefficients (f : MvPolynomial (Fin (a + 1 + 1)) ℝ)
    (F : RegularPolynomialFactorizations g) (j : OpenPoleBand F)
    (i : Fin (poleBandCenterCount F j) × Bool) :
    Fin (max f.totalDegree g.totalDegree + 1) → Space (a + 1) → ℝ :=
  fun k v => (poleBandNumerator f F j i v).coeff k.val

theorem poleBandCoefficients_definable (f : MvPolynomial (Fin (a + 1 + 1)) ℝ)
    (F : RegularPolynomialFactorizations g) (j : OpenPoleBand F)
    (i : Fin (poleBandCenterCount F j) × Bool)
    (k : Fin (max f.totalDegree g.totalDegree + 1)) :
    GloballySubanalyticOn (F.base j.val) (poleBandCoefficients f F j i k) := by
  change GloballySubanalyticOn (F.base j.val) (fun v => (poleBandNumerator f F j i v).coeff k.val)
  exact poleBandNumerator_definable f F j i k.val

theorem poleBand_leading_nonzero (F : RegularPolynomialFactorizations g)
    (j : OpenPoleBand F) (v : Space (a + 1)) (hv : v ∈ F.base j.val) :
    (fiberPolynomial g v).coeff (F.degree j.val) ≠ 0 := by
  rw [F.degree_actual j.val v hv]
  exact Polynomial.leadingCoeff_ne_zero.mpr (F.nonzero j.val v hv)

theorem regularPoleBandCoefficientStrata (f : MvPolynomial (Fin (a + 1 + 1)) ℝ)
    (F : RegularPolynomialFactorizations g) (j : OpenPoleBand F)
    (i : Fin (poleBandCenterCount F j) × Bool) :
    Nonempty (RegularCoefficientStrata (F.base j.val) (poleBandCoefficients f F j i)) :=
  regularCoefficientStrata (F.baseDefinable j.val) (poleBandCoefficients f F j i)
    (poleBandCoefficients_definable f F j i)

theorem poleBandDisplacement_re_definable (F : RegularPolynomialFactorizations g)
    (j : OpenPoleBand F) (i : Fin (poleBandCenterCount F j) × Bool)
    (k : Fin (F.degree j.val)) :
    GloballySubanalyticOn (F.base j.val) (fun v => (poleBandDisplacement F j i k v).re) := by
  simpa only [poleBandDisplacement, Complex.mul_re, Complex.sub_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] using
    globallySubanalyticOn_signed_sub (F.pole_real_definable j.val k)
      ((regularPoleBandCenters F j).center_definable i.1) (stateSign i.2)

theorem poleBandDisplacement_im_definable (F : RegularPolynomialFactorizations g)
    (j : OpenPoleBand F) (i : Fin (poleBandCenterCount F j) × Bool)
    (k : Fin (F.degree j.val)) :
    GloballySubanalyticOn (F.base j.val) (fun v => (poleBandDisplacement F j i k v).im) := by
  have hσ := globallySubanalytic_polynomialGraphOn (F.baseDefinable j.val)
    (MvPolynomial.C (stateSign i.2))
  simpa only [MvPolynomial.eval_C, poleBandDisplacement, Complex.mul_im, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero] using
    globallySubanalyticOn_mul hσ (F.pole_imaginary_definable j.val k)

/-- The retained tuple includes numerator coefficients, both parts of every
normalized direction, the center, its actual clock derivative, the
nonzero denominator leading coefficient, and all earlier time data.
Source: 09-subdivision.tex:180–194. -/
def poleBandExtraData {m : ℕ} (f : MvPolynomial (Fin (a + 1 + 1)) ℝ)
    (F : RegularPolynomialFactorizations g) (j : OpenPoleBand F)
    (i : Fin (poleBandCenterCount F j) × Bool) (earlier : Fin m → Space (a + 1) → ℝ) :
    Fin (max f.totalDegree g.totalDegree + 1 +
      (F.degree j.val + (F.degree j.val + (3 + m)))) → Space (a + 1) → ℝ :=
  let C := (regularPoleBandCenters F j).single i.1
  Fin.append (poleBandCoefficients f F j i)
    (Fin.append (fun k v => (poleBandDisplacement F j i k v).re / ‖poleBandDisplacement F j i k v‖)
      (Fin.append (fun k v => (poleBandDisplacement F j i k v).im / ‖poleBandDisplacement F j i k v‖)
        (Fin.append ![C.center,
          (fun v => deriv (C.value (Fin.init v)) (v (Fin.last a))),
          (fun v => (fiberPolynomial g v).coeff (F.degree j.val))] earlier)))

theorem poleBandExtraData_definable {m : ℕ} (f : MvPolynomial (Fin (a + 1 + 1)) ℝ)
    (F : RegularPolynomialFactorizations g) (j : OpenPoleBand F)
    (i : Fin (poleBandCenterCount F j) × Bool) (earlier : Fin m → Space (a + 1) → ℝ)
    (hearlier : ∀ k, GloballySubanalyticOn (F.base j.val) (earlier k))
    (k : Fin (max f.totalDegree g.totalDegree + 1 +
      (F.degree j.val + (F.degree j.val + (3 + m))))) :
    GloballySubanalyticOn (F.base j.val) (poleBandExtraData f F j i earlier k) := by
  unfold poleBandExtraData
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · simpa only [Fin.append_left] using poleBandCoefficients_definable f F j i k
  · simp only [Fin.append_right]
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · simp only [Fin.append_left]
      exact (globallySubanalyticOn_pole_directions (poleBandDisplacement_re_definable F j i k)
        (poleBandDisplacement_im_definable F j i k)).1
    · simp only [Fin.append_right]
      refine Fin.addCases (fun k => ?_) (fun k => ?_) k
      · simp only [Fin.append_left]
        exact (globallySubanalyticOn_pole_directions (poleBandDisplacement_re_definable F j i k)
          (poleBandDisplacement_im_definable F j i k)).2
      · simp only [Fin.append_right]
        refine Fin.addCases (fun k => ?_) (fun k => ?_) k
        · simp only [Fin.append_left]
          fin_cases k
          · exact (regularPoleBandCenters F j).center_definable i.1
          · exact ((regularPoleBandCenters F j).single i.1).derivative_definable
          · exact fiberPolynomial_definable g (F.baseDefinable j.val) (F.degree j.val)
        · simpa only [Fin.append_right] using hearlier k

#print axioms regularPoleBandCoefficientStrata
#print axioms poleBandNumerator_definable
#print axioms poleBandNumerator_degree
#print axioms poleBandExtraData_definable

end Hilbert16.ScalarSubdivision
