import Hilbert16.RegularSubdivision.WSplit.ComparableRationalPolynomials
import Hilbert16.ScalarSubdivision.NormalizedComparableDenominator
import Hilbert16.RegularSubdivision.WSplit.ZeroNumerator
/-! # Exact normalized denominator factors in centered comparable bins -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {a m : ℕ} {f g : PolyFamily_w (a + 1)}
    {F : RegularPolynomialFactorizations_w g} {j : OpenPoleBand_w F}
    {i : Fin (poleBandCenterCount_w F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

theorem PreparedPoleBand_w.centeredComparableDenominator_product
    (E : PreparedPoleBand_w f F j i earlier) (c : Fin E.preparation.count)
    (r : RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree)) (center : ℝ)
    (v : Space (a + 1))
    (hv : PreparedFamily.originalClockPoint (E.preparation.prepared c)
      (Fin.init v) (v (Fin.last a)) ∈ F.base j.val)
    (hs : E.radiusScale c r (Fin.init v) (v (Fin.last a)) ≠ 0) :
    ∃ A : ℂ, A ≠ 0 ∧ ∀ z : ℂ,
      (E.centeredComparableDenominator c r center v).eval₂ Complex.ofRealHom z =
        A * ∏ k, (z - (E.scaledPole c r k v - (center : ℂ))) := by
  let oldv := PreparedFamily.originalClockPoint (E.preparation.prepared c)
    (Fin.init v) (v (Fin.last a))
  let s := E.radiusScale c r (Fin.init v) (v (Fin.last a))
  let L : ℂ := ((fiberPolynomial_w g oldv).leadingCoeff : ℂ) * (stateSign i.2 : ℂ) ^ F.degree j.val
  have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  have hL : L ≠ 0 := by
    apply mul_ne_zero
    · exact_mod_cast Polynomial.leadingCoeff_ne_zero.mpr (F.nonzero j.val oldv hv)
    · apply pow_ne_zero
      rcases stateSign_sign i.2 with h | h <;> rw [h] <;> norm_num
  refine ⟨(s : ℂ) * L * (s : ℂ) ^ F.degree j.val,
    mul_ne_zero (mul_ne_zero hsc hL) (pow_ne_zero _ hsc), fun z => ?_⟩
  change (translatedPolynomial (rescaledDenominator
    (translatedPolynomial (fiberPolynomial_w g oldv)
      ((regularPoleBandCenters_w F j).center i.1 oldv) (stateSign i.2)) s) center 1).eval₂
        Complex.ofRealHom z = _
  rw [eval₂_translatedPolynomial, Complex.ofReal_one, one_mul, eval₂_rescaledDenominator,
    poleBandDenominator_product_w F j i oldv hv]
  have hlin (k : Fin (F.degree j.val)) :
      (s : ℂ) * ((center : ℂ) + z) - poleBandDisplacement_w F j i k oldv =
        (s : ℂ) * (z - (E.scaledPole c r k v - (center : ℂ))) := by
    change _ = (s : ℂ) * (z - (poleBandDisplacement_w F j i k oldv / (s : ℂ) - (center : ℂ)))
    field_simp
    <;> ring
  simp_rw [hlin]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  dsimp only [L]
  ring

/-- After division by its nonzero center value, the exact denominator
is a product of one minus state times inverse pole location.
Source: 09-subdivision.tex:326–329. -/
theorem PreparedPoleBand_w.normalizedComparableDenominator_product
    (E : PreparedPoleBand_w f F j i earlier) (c : Fin E.preparation.count)
    (r : RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree)) (center : ℝ)
    (v : Space (a + 1))
    (hv : PreparedFamily.originalClockPoint (E.preparation.prepared c)
      (Fin.init v) (v (Fin.last a)) ∈ F.base j.val)
    (hs : E.radiusScale c r (Fin.init v) (v (Fin.last a)) ≠ 0)
    (hD : (E.centeredComparableDenominator c r center v).eval 0 ≠ 0) (z : ℂ) :
    (normalizedRationalDenominator (E.centeredComparableDenominator c r center v)).eval₂
      Complex.ofRealHom z = ∏ k, (1 - z / (E.scaledPole c r k v - (center : ℂ))) := by
  let D := E.centeredComparableDenominator c r center v
  let pole := fun k => E.scaledPole c r k v - (center : ℂ)
  obtain ⟨A, hA, hfact⟩ := E.centeredComparableDenominator_product c r center v hv hs
  have hzero := hfact 0
  rw [Polynomial.eval₂_at_zero] at hzero
  change (D.coeff 0 : ℂ) = _ at hzero
  rw [Polynomial.coeff_zero_eq_eval_zero] at hzero
  simp only [zero_sub] at hzero
  have hprod : (∏ k, -pole k) ≠ 0 := by
    intro hz
    have hd : ((D.eval 0 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hD
    apply hd
    rw [hzero, hz, mul_zero]
  have hpole (k : Fin (F.degree j.val)) : pole k ≠ 0 :=
    neg_ne_zero.mp ((Finset.prod_ne_zero_iff.mp hprod) k (Finset.mem_univ k))
  change (Polynomial.C ((D.eval 0)⁻¹) * D).eval₂ Complex.ofRealHom z = _
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]
  change (((D.eval 0)⁻¹ : ℝ) : ℂ) * (D.eval₂ Complex.ofRealHom z) = _
  rw [Complex.ofReal_inv, hfact z, hzero]
  exact normalized_pole_product A pole hA hpole z

theorem PreparedPoleBand_w.normalizedComparableDenominator_inversePolePolynomial
    (E : PreparedPoleBand_w f F j i earlier) (c : Fin E.preparation.count)
    (r : RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree)) (center : ℝ)
    (v : Space (a + 1))
    (hv : PreparedFamily.originalClockPoint (E.preparation.prepared c)
      (Fin.init v) (v (Fin.last a)) ∈ F.base j.val)
    (hs : E.radiusScale c r (Fin.init v) (v (Fin.last a)) ≠ 0)
    (hD : (E.centeredComparableDenominator c r center v).eval 0 ≠ 0) :
    (normalizedRationalDenominator (E.centeredComparableDenominator c r center v)).map
      Complex.ofRealHom = inversePolePolynomial (fun k => (E.scaledPole c r k v - (center : ℂ))⁻¹) := by
  apply Polynomial.funext
  intro z
  rw [Polynomial.eval_map, E.normalizedComparableDenominator_product c r center v hv hs hD z,
    inversePolePolynomial_eval]
  apply Finset.prod_congr rfl
  intro k _
  rw [div_eq_mul_inv, mul_comm z]

end Hilbert16.ScalarSubdivision
