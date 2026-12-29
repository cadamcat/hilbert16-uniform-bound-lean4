import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.TranslatedCoefficients
import Hilbert16.RegularSubdivision.WSplit.PoleSubdivision
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.RegularSubdivision.WSplit.TranslatedCoefficients
/-! # Complete scalar data on a signed regular pole band -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Preparation

variable {a : ℕ} {g : PolyFamily_w (a + 1)}

def poleBandDisplacement_w (F : RegularPolynomialFactorizations_w g) (j : OpenPoleBand_w F)
    (i : Fin (poleBandCenterCount_w F j) × Bool) (k : Fin (F.degree j.val))
    (v : Space (a + 1)) : ℂ :=
  (stateSign i.2 : ℂ) *
    (F.pole j.val k v - ((regularPoleBandCenters_w F j).center i.1 v : ℂ))

def poleBandNumerator_w (f : PolyFamily_w (a + 1))
    (F : RegularPolynomialFactorizations_w g) (j : OpenPoleBand_w F)
    (i : Fin (poleBandCenterCount_w F j) × Bool) (v : Space (a + 1)) : Polynomial ℝ :=
  let C := (regularPoleBandCenters_w F j).single i.1
  translatedNumerator (fiberPolynomial_w f v) (fiberPolynomial_w g v)
    (C.center v) (stateSign i.2) (v (Fin.last a))
    (deriv (C.value (Fin.init v)) (v (Fin.last a)))

theorem poleBandNumerator_definable_w (f : PolyFamily_w (a + 1))
    (F : RegularPolynomialFactorizations_w g) (j : OpenPoleBand_w F)
    (i : Fin (poleBandCenterCount_w F j) × Bool) :
    DefinablePolynomialFamily (F.base j.val) (poleBandNumerator_w f F j i) := by
  exact ((regularPoleBandCenters_w F j).single i.1).translatedNumerator_definable_w f g (stateSign i.2)

theorem poleBandNumerator_degree_w (f : PolyFamily_w (a + 1))
    (F : RegularPolynomialFactorizations_w g) (j : OpenPoleBand_w F)
    (i : Fin (poleBandCenterCount_w F j) × Bool) (v : Space (a + 1)) :
    (poleBandNumerator_w f F j i v).natDegree ≤ max f.totalDegree g.totalDegree := by
  exact (natDegree_translatedNumerator_le _ _ _ _ _ _).trans
    (max_le_max (natDegree_fiberPolynomial_le_w f v) (natDegree_fiberPolynomial_le_w g v))

def poleBandCoefficients_w (f : PolyFamily_w (a + 1))
    (F : RegularPolynomialFactorizations_w g) (j : OpenPoleBand_w F)
    (i : Fin (poleBandCenterCount_w F j) × Bool) :
    Fin (max f.totalDegree g.totalDegree + 1) → Space (a + 1) → ℝ :=
  fun k v => (poleBandNumerator_w f F j i v).coeff k.val

theorem poleBandCoefficients_definable_w (f : PolyFamily_w (a + 1))
    (F : RegularPolynomialFactorizations_w g) (j : OpenPoleBand_w F)
    (i : Fin (poleBandCenterCount_w F j) × Bool)
    (k : Fin (max f.totalDegree g.totalDegree + 1)) :
    GloballySubanalyticOn (F.base j.val) (poleBandCoefficients_w f F j i k) := by
  change GloballySubanalyticOn (F.base j.val) (fun v => (poleBandNumerator_w f F j i v).coeff k.val)
  exact poleBandNumerator_definable_w f F j i k.val

theorem regularPoleBandCoefficientStrata_w (f : PolyFamily_w (a + 1))
    (F : RegularPolynomialFactorizations_w g) (j : OpenPoleBand_w F)
    (i : Fin (poleBandCenterCount_w F j) × Bool) :
    Nonempty (RegularCoefficientStrata (F.base j.val) (poleBandCoefficients_w f F j i)) :=
  regularCoefficientStrata (F.baseDefinable j.val) (poleBandCoefficients_w f F j i)
    (poleBandCoefficients_definable_w f F j i)

theorem poleBandDisplacement_re_definable_w (F : RegularPolynomialFactorizations_w g)
    (j : OpenPoleBand_w F) (i : Fin (poleBandCenterCount_w F j) × Bool)
    (k : Fin (F.degree j.val)) :
    GloballySubanalyticOn (F.base j.val) (fun v => (poleBandDisplacement_w F j i k v).re) := by
  simpa only [poleBandDisplacement_w, Complex.mul_re, Complex.sub_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] using
    globallySubanalyticOn_signed_sub (F.pole_real_definable j.val k)
      ((regularPoleBandCenters_w F j).center_definable i.1) (stateSign i.2)

theorem poleBandDisplacement_im_definable_w (F : RegularPolynomialFactorizations_w g)
    (j : OpenPoleBand_w F) (i : Fin (poleBandCenterCount_w F j) × Bool)
    (k : Fin (F.degree j.val)) :
    GloballySubanalyticOn (F.base j.val) (fun v => (poleBandDisplacement_w F j i k v).im) := by
  have hσ := globallySubanalytic_polynomialGraphOn (F.baseDefinable j.val)
    (MvPolynomial.C (stateSign i.2))
  simpa only [MvPolynomial.eval_C, poleBandDisplacement_w, Complex.mul_im, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero] using
    globallySubanalyticOn_mul hσ (F.pole_imaginary_definable j.val k)

/-- The retained tuple includes numerator coefficients, both parts of every
normalized direction, the center, its actual clock derivative, the
nonzero denominator leading coefficient, and all earlier time data.
Source: 09-subdivision.tex:180–194. -/
def poleBandExtraData_w {m : ℕ} (f : PolyFamily_w (a + 1))
    (F : RegularPolynomialFactorizations_w g) (j : OpenPoleBand_w F)
    (i : Fin (poleBandCenterCount_w F j) × Bool) (earlier : Fin m → Space (a + 1) → ℝ) :
    Fin (max f.totalDegree g.totalDegree + 1 +
      (F.degree j.val + (F.degree j.val + (3 + m)))) → Space (a + 1) → ℝ :=
  let C := (regularPoleBandCenters_w F j).single i.1
  Fin.append (poleBandCoefficients_w f F j i)
    (Fin.append (fun k v => (poleBandDisplacement_w F j i k v).re / ‖poleBandDisplacement_w F j i k v‖)
      (Fin.append (fun k v => (poleBandDisplacement_w F j i k v).im / ‖poleBandDisplacement_w F j i k v‖)
        (Fin.append ![C.center,
          (fun v => deriv (C.value (Fin.init v)) (v (Fin.last a))),
          (fun v => (fiberPolynomial_w g v).coeff (F.degree j.val))] earlier)))

theorem poleBandExtraData_definable_w {m : ℕ} (f : PolyFamily_w (a + 1))
    (F : RegularPolynomialFactorizations_w g) (j : OpenPoleBand_w F)
    (i : Fin (poleBandCenterCount_w F j) × Bool) (earlier : Fin m → Space (a + 1) → ℝ)
    (hearlier : ∀ k, GloballySubanalyticOn (F.base j.val) (earlier k))
    (k : Fin (max f.totalDegree g.totalDegree + 1 +
      (F.degree j.val + (F.degree j.val + (3 + m))))) :
    GloballySubanalyticOn (F.base j.val) (poleBandExtraData_w f F j i earlier k) := by
  unfold poleBandExtraData_w
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · simpa only [Fin.append_left] using poleBandCoefficients_definable_w f F j i k
  · simp only [Fin.append_right]
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · simp only [Fin.append_left]
      exact (globallySubanalyticOn_pole_directions (poleBandDisplacement_re_definable_w F j i k)
        (poleBandDisplacement_im_definable_w F j i k)).1
    · simp only [Fin.append_right]
      refine Fin.addCases (fun k => ?_) (fun k => ?_) k
      · simp only [Fin.append_left]
        exact (globallySubanalyticOn_pole_directions (poleBandDisplacement_re_definable_w F j i k)
          (poleBandDisplacement_im_definable_w F j i k)).2
      · simp only [Fin.append_right]
        refine Fin.addCases (fun k => ?_) (fun k => ?_) k
        · simp only [Fin.append_left]
          fin_cases k
          · exact (regularPoleBandCenters_w F j).center_definable i.1
          · exact ((regularPoleBandCenters_w F j).single i.1).derivative_definable
          · exact fiberPolynomial_definable_w g (F.baseDefinable j.val) (F.degree j.val)
        · simpa only [Fin.append_right] using hearlier k

end Hilbert16.ScalarSubdivision
