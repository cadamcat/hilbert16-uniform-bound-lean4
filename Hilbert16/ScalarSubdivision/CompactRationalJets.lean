import Mathlib.Topology.Order.Compact
import Hilbert16.ScalarSubdivision.FiniteCoefficientPolynomials
import Hilbert16.ScalarSubdivision.NormalizedCoefficientCompactness
import Hilbert16.ScalarSubdivision.NormalizedRationalBoundsGoal
import Hilbert16.ScalarSubdivision.RationalJetContinuity
import Hilbert16.ScalarSubdivision.RationalJetFormulaGoal
import Hilbert16.ScalarSubdivision.RationalJetNonvanishing
/-! # Positive finite rational jet bounds on compact coefficient sets -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set

theorem rationalJets_continuousOn (hformula : RationalJetFormulaStatement)
    {X : Type*} [TopologicalSpace X] {P Q : X → Polynomial ℂ} {K : Set X}
    (hP : ContinuousPolynomialCoefficients P) (hQ : ContinuousPolynomialCoefficients Q)
    (M q : ℕ) (hdegreeP : ∀ x, (P x).natDegree ≤ M)
    (hdegreeQ : ∀ x, (Q x).natDegree ≤ q) {z : X → ℂ} (hz : Continuous z)
    (hregular : ∀ x ∈ K, (Q x).eval (z x) ≠ 0) (k : ℕ) :
    ContinuousOn (fun x => iteratedDeriv k (fun w => (P x).eval w / (Q x).eval w) (z x)) K := by
  have hnum := (hP.rationalJetNumerator hQ k).eval (M + k * q)
    (fun x => rationalJetNumerator_degree (P x) (Q x) (hdegreeP x) (hdegreeQ x) k) hz
  have hden := hQ.eval q hdegreeQ hz
  exact (hnum.continuousOn.div (hden.pow (k + 1)).continuousOn
    (fun x hx => pow_ne_zero _ (hregular x hx))).congr
      (fun x hx => hformula _ _ k _ (hregular x hx))

/-- A nonzero bounded-degree rational numerator supplies a positive sum
of finitely many jets, uniformly on any compact regular coefficient set.
Source: 09-subdivision.tex:331–340. -/
theorem compact_rational_jet_lower_bound (hformula : RationalJetFormulaStatement)
    {X : Type*} [TopologicalSpace X] {P Q : X → Polynomial ℂ} {K : Set X}
    (hK : IsCompact K) (hP : ContinuousPolynomialCoefficients P)
    (hQ : ContinuousPolynomialCoefficients Q) (M q : ℕ)
    (hdegreeP : ∀ x, (P x).natDegree ≤ M) (hdegreeQ : ∀ x, (Q x).natDegree ≤ q)
    {z : X → ℂ} (hz : Continuous z) (hnonzero : ∀ x ∈ K, P x ≠ 0)
    (hregular : ∀ x ∈ K, (Q x).eval (z x) ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K,
      c ≤ ∑ k ∈ Finset.range (M + 1),
        ‖iteratedDeriv k (fun w => (P x).eval w / (Q x).eval w) (z x)‖ := by
  let J : X → ℝ := fun x => ∑ k ∈ Finset.range (M + 1),
    ‖iteratedDeriv k (fun w => (P x).eval w / (Q x).eval w) (z x)‖
  have hcontinuous : ContinuousOn J K :=
    continuousOn_finset_sum _ (fun k _ =>
      (rationalJets_continuousOn hformula hP hQ M q hdegreeP hdegreeQ hz hregular k).norm)
  have hpositive (x : X) (hx : x ∈ K) : 0 < J x := by
    obtain ⟨k, hk, hjet⟩ := rational_jet_nonvanishing M (P x) (Q x) (z x)
      (hdegreeP x) (hnonzero x hx) (hregular x hx)
    apply (norm_pos_iff.mpr hjet).trans_le
    exact Finset.single_le_sum (fun l _ =>
      norm_nonneg (iteratedDeriv l (fun w => (P x).eval w / (Q x).eval w) (z x))) hk
  by_cases hne : K.Nonempty
  · obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne hcontinuous
    exact ⟨J x, hpositive x hx, fun y hy => hmin hy⟩
  · exact ⟨1, zero_lt_one, fun x hx => (hne ⟨x, hx⟩).elim⟩

abbrev NormalizedRationalParameter (M q : ℕ) :=
  ((Fin (M + 1) → ℝ) × (Fin q → ℂ)) × ℝ

def normalizedRationalParameterSet (M q : ℕ) (B δ : ℝ) :
    Set (NormalizedRationalParameter M q) :=
  (normalizedCoefficientSet M ×ˢ Metric.closedBall (0 : Fin q → ℂ) B) ×ˢ Icc (-δ) δ

theorem normalized_rational_jet_lower_bound_of_regular (hformula : RationalJetFormulaStatement)
    (M q : ℕ) (B δ : ℝ)
    (hregular : ∀ x ∈ normalizedRationalParameterSet M q B δ,
      (inversePolePolynomial x.1.2).eval (x.2 : ℂ) ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ normalizedRationalParameterSet M q B δ,
      c ≤ ∑ k ∈ Finset.range (M + 1),
        ‖iteratedDeriv k (fun w => (finiteComplexCoefficientPolynomial x.1.1).eval w /
          (inversePolePolynomial x.1.2).eval w) (x.2 : ℂ)‖ := by
  exact compact_rational_jet_lower_bound hformula (normalizedRationalParameters_isCompact M q B δ)
    ((finiteComplexCoefficientPolynomial_coefficients_continuous M).comp
      (continuous_fst.comp continuous_fst))
    ((inversePolePolynomial_coefficients_continuous q).comp (continuous_snd.comp continuous_fst))
    M q (fun x => finiteComplexCoefficientPolynomial_degree x.1.1)
    (fun x => inversePolePolynomial_degree x.1.2)
    (Complex.continuous_ofReal.comp continuous_snd)
    (fun _ hx => finiteComplexCoefficientPolynomial_ne_zero hx.1.1) hregular

theorem inversePolePolynomial_regular {q : ℕ} (u : Fin q → ℂ) (z : ℂ)
    (hsmall : ∀ k, ‖u k * z‖ < 1) : (inversePolePolynomial u).eval z ≠ 0 := by
  rw [inversePolePolynomial_eval]
  apply Finset.prod_ne_zero_iff.mpr
  intro k _ hz
  have hunit : u k * z = 1 := (sub_eq_zero.mp hz).symm
  have hk := hsmall k
  rw [hunit, norm_one] at hk
  exact (lt_irrefl _ hk)

theorem normalized_rational_jet_lower_bound (hformula : RationalJetFormulaStatement)
    (M q : ℕ) {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hroom : 2 * δ * B ≤ 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ normalizedRationalParameterSet M q B δ,
      c ≤ ∑ k ∈ Finset.range (M + 1),
        ‖iteratedDeriv k (fun w => (finiteComplexCoefficientPolynomial x.1.1).eval w /
          (inversePolePolynomial x.1.2).eval w) (x.2 : ℂ)‖ := by
  apply normalized_rational_jet_lower_bound_of_regular hformula M q B δ
  intro x hx
  apply inversePolePolynomial_regular
  intro k
  have hu : ‖x.1.2‖ ≤ B := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx.1.2
  have hz : ‖(x.2 : ℂ)‖ ≤ δ := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using abs_le.mpr hx.2
  have hbound : ‖x.1.2 k * (x.2 : ℂ)‖ ≤ B * δ := by
    rw [norm_mul]
    exact mul_le_mul ((norm_le_pi_norm _ k).trans hu) hz (norm_nonneg _) hB
  nlinarith

#print axioms rationalJets_continuousOn
#print axioms compact_rational_jet_lower_bound
#print axioms normalized_rational_jet_lower_bound_of_regular
#print axioms normalized_rational_jet_lower_bound

end Hilbert16.ScalarSubdivision
