import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.BoundedRationalStateFields
import Hilbert16.ScalarSubdivision.CompactRationalJets
import Hilbert16.ScalarSubdivision.NormalizedCoefficientCompactness
import Hilbert16.ScalarSubdivision.NormalizedRationalBoundsGoal
import Hilbert16.ScalarSubdivision.RationalJetContinuity
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.StateProfileArguments
/-! # Compact regular baselines for real normalized rational coefficients -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

def realInversePoleParameters (M l : ℕ) : Set (NormalizedRationalParameter M l) :=
  {x | ∀ k : ℕ, ((inversePolePolynomial x.1.2).coeff k).im = 0}

theorem realInversePoleParameters_isClosed (M l : ℕ) :
    IsClosed (realInversePoleParameters M l) := by
  unfold realInversePoleParameters
  simp only [setOf_forall]
  apply isClosed_iInter
  intro k
  exact isClosed_eq
    (Complex.continuous_im.comp ((inversePolePolynomial_coefficients_continuous l k).comp
      (continuous_snd.comp continuous_fst))) continuous_const

def realRationalCoefficientState (M q l : ℕ) (x : NormalizedRationalParameter M l) :
    Space ((M + 1) + (q + 1) + 1) :=
  stateProfileArguments x.1.1 (fun k => ((inversePolePolynomial x.1.2).coeff k.val).re) x.2

theorem realRationalCoefficientState_continuous (M q l : ℕ) :
    Continuous (realRationalCoefficientState M q l) := by
  apply continuous_pi
  intro j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · simp only [realRationalCoefficientState, stateProfileArguments, Fin.append_left]
      exact (continuous_apply k).comp (continuous_fst.comp continuous_fst)
    · simp only [realRationalCoefficientState, stateProfileArguments, Fin.append_left, Fin.append_right]
      exact Complex.continuous_re.comp ((inversePolePolynomial_coefficients_continuous l k.val).comp
        (continuous_snd.comp continuous_fst))
  · simp only [realRationalCoefficientState, stateProfileArguments, Fin.append_right]
    exact continuous_snd

theorem realRationalCoefficientState_denominator (M q l : ℕ) (hlq : l ≤ q)
    (x : NormalizedRationalParameter M l) (hreal : x ∈ realInversePoleParameters M l) :
    rationalStateDenominator M q (complexify (realRationalCoefficientState M q l x)) =
      (inversePolePolynomial x.1.2).eval (x.2 : ℂ) := by
  rw [rationalStateDenominator_complexify]
  simp only [realRationalCoefficientState, stateProfileArguments, Fin.append_left, Fin.append_right,
    Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
  have hcoeff (k : Fin (q + 1)) :
      (((inversePolePolynomial x.1.2).coeff k.val).re : ℂ) =
        (inversePolePolynomial x.1.2).coeff k.val := by
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im] using (hreal k.val).symm
  simp_rw [hcoeff]
  rw [Polynomial.eval_eq_sum_range'
    (Nat.lt_succ_of_le ((inversePolePolynomial_degree x.1.2).trans hlq))]
  exact Fin.sum_univ_eq_sum_range
    (fun k => (inversePolePolynomial x.1.2).coeff k * (x.2 : ℂ) ^ k) (q + 1)

/-- The compact parameter set retains the real-coefficient constraint
before projecting inverse pole data to denominator coefficients.
Source: 09-subdivision.tex:326–340. -/
def compactRealRationalCoefficients (M q l : ℕ) (B r : ℝ) :
    Set (Space ((M + 1) + (q + 1) + 1)) :=
  realRationalCoefficientState M q l ''
    (normalizedRationalParameterSet M l B r ∩ realInversePoleParameters M l)

theorem compactRealRationalCoefficients_isCompact (M q l : ℕ) (B r : ℝ) :
    IsCompact (compactRealRationalCoefficients M q l B r) :=
  ((normalizedRationalParameters_isCompact M l B r).inter_right
    (realInversePoleParameters_isClosed M l)).image (realRationalCoefficientState_continuous M q l)

theorem compactRealRationalCoefficients_regular (M q l : ℕ) (hlq : l ≤ q)
    {B r : ℝ} (hB : 0 ≤ B) (hr : 0 ≤ r) (hroom : 2 * r * B ≤ 1 / 2)
    {y : Space ((M + 1) + (q + 1) + 1)}
    (hy : y ∈ compactRealRationalCoefficients M q l B r) :
    rationalStateDenominator M q (complexify y) ≠ 0 := by
  obtain ⟨x, ⟨hx, hreal⟩, rfl⟩ := hy
  rw [realRationalCoefficientState_denominator M q l hlq x hreal]
  apply inversePolePolynomial_regular
  intro k
  have hu : ‖x.1.2‖ ≤ B := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx.1.2
  have hz : ‖(x.2 : ℂ)‖ ≤ r := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using abs_le.mpr hx.2
  have hbound : ‖x.1.2 k * (x.2 : ℂ)‖ ≤ B * r := by
    rw [norm_mul]
    exact mul_le_mul ((norm_le_pi_norm _ k).trans hu) hz (norm_nonneg _) hB
  nlinarith

theorem exists_boundedNormalizedRationalField (M q l : ℕ) (hlq : l ≤ q)
    {B r : ℝ} (hB : 0 ≤ B) (hr : 0 ≤ r) (hroom : 2 * r * B ≤ 1 / 2) :
    ∃ E : BoundedAnalyticField ((M + 1) + (q + 1) + 1),
      E.value = rationalStateFunction M q ∧ E.domain ⊆ rationalStateDomain M q ∧
        ∀ x ∈ compactRealRationalCoefficients M q l B r, complexify x ∈ E.domain :=
  exists_boundedRationalStateField M q (compactRealRationalCoefficients_isCompact M q l B r)
    (fun _ hx => compactRealRationalCoefficients_regular M q l hlq hB hr hroom hx)

#print axioms realInversePoleParameters_isClosed
#print axioms realRationalCoefficientState_continuous
#print axioms realRationalCoefficientState_denominator
#print axioms compactRealRationalCoefficients_isCompact
#print axioms compactRealRationalCoefficients_regular
#print axioms exists_boundedNormalizedRationalField

end Hilbert16.ScalarSubdivision
