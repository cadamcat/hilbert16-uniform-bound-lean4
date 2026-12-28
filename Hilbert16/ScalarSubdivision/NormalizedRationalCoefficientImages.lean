import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.BoundedRationalStateFields
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CompactRationalJets
import Hilbert16.ScalarSubdivision.CompactRealRationalCoefficients
import Hilbert16.ScalarSubdivision.NormalizedCoefficientCompactness
import Hilbert16.ScalarSubdivision.NormalizedRationalBoundsGoal
import Hilbert16.ScalarSubdivision.RationalAnalytic
import Hilbert16.ScalarSubdivision.RationalCoefficientNormalization
import Hilbert16.ScalarSubdivision.RationalDiskData
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.StateProfileArguments
/-! # Actual normalized rational coefficient images and their closures -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

def normalizedRationalCoefficientState (M q : ℕ) (N D : Polynomial ℝ) (z : ℝ) :
    Space ((M + 1) + (q + 1) + 1) :=
  stateProfileArguments
    (fun k => (normalizedRationalNumerator M N D).coeff k.val)
    (fun k => (normalizedRationalDenominator D).coeff k.val) z

theorem normalizedRationalCoefficientState_mem {M q l : ℕ} (N D : Polynomial ℝ)
    (hNdegree : N.natDegree ≤ M) (hN : N ≠ 0) (hD : D.eval 0 ≠ 0)
    (u : Fin l → ℂ)
    (hfactor : (normalizedRationalDenominator D).map Complex.ofRealHom = inversePolePolynomial u)
    {B r z : ℝ} (hB : 0 ≤ B) (hu : ∀ k, ‖u k‖ ≤ B) (hz : |z| ≤ r) :
    normalizedRationalCoefficientState M q N D z ∈ compactRealRationalCoefficients M q l B r := by
  let x : NormalizedRationalParameter M l :=
    ((fun k => (normalizedRationalNumerator M N D).coeff k.val, u), z)
  refine ⟨x, ⟨⟨⟨normalizedRationalNumerator_coefficients_mem N D hNdegree hN hD, ?_⟩,
    abs_le.mp hz⟩, ?_⟩, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg hB).mpr hu
  · intro k
    change ((inversePolePolynomial u).coeff k).im = 0
    rw [← hfactor, Polynomial.coeff_map]
    rfl
  · change stateProfileArguments _ (fun k => ((inversePolePolynomial u).coeff k.val).re) z =
      stateProfileArguments _ (fun k => (normalizedRationalDenominator D).coeff k.val) z
    congr 1
    funext k
    rw [← hfactor, Polynomial.coeff_map]
    rfl

theorem normalizedRationalCoefficientState_identity {M q : ℕ} (N D : Polynomial ℝ)
    (hN : N.natDegree ≤ M) (hD : D.natDegree ≤ q) (z : ℝ) :
    rationalStateFunction M q (complexify (normalizedRationalCoefficientState M q N D z)) =
      complexRational (normalizedRationalNumerator M N D) (normalizedRationalDenominator D) z := by
  rw [normalizedRationalCoefficientState, rationalStateFunction_arguments, complexRational_real,
    RationalScalarData.eval_eq_sum_coeff _ ((normalizedRationalNumerator_degree M N D).trans hN),
    RationalScalarData.eval_eq_sum_coeff _ ((normalizedRationalDenominator_degree D).trans hD)]

/-- The closure of an actual normalized coefficient image remains inside
a compact regular set. Numerator normalization and the original real
denominator identity are retained. Source: 09-subdivision.tex:326–340. -/
theorem closure_normalizedRationalCoefficientImage_subset
    {X : Type*} (M q l : ℕ) (N D : X → Polynomial ℝ) (u : X → Fin l → ℂ)
    (z : X → ℝ) (V : Set X) {B r : ℝ} (hB : 0 ≤ B)
    (hNdegree : ∀ x ∈ V, (N x).natDegree ≤ M)
    (hN : ∀ x ∈ V, N x ≠ 0) (hD : ∀ x ∈ V, (D x).eval 0 ≠ 0)
    (hfactor : ∀ x ∈ V,
      (normalizedRationalDenominator (D x)).map Complex.ofRealHom = inversePolePolynomial (u x))
    (hu : ∀ x ∈ V, ∀ k, ‖u x k‖ ≤ B) (hz : ∀ x ∈ V, |z x| ≤ r) :
    closure ((fun x => normalizedRationalCoefficientState M q (N x) (D x) (z x)) '' V) ⊆
      compactRealRationalCoefficients M q l B r := by
  apply (compactRealRationalCoefficients_isCompact M q l B r).isClosed.closure_subset_iff.mpr
  rintro _ ⟨x, hx, rfl⟩
  exact normalizedRationalCoefficientState_mem (N x) (D x) (hNdegree x hx) (hN x hx)
    (hD x hx) (u x) (hfactor x hx) hB (hu x hx) (hz x hx)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
  {R : RationalScalarData P M q} {ρ : ℝ}

/-- The normalized finite coefficient tuple represents the original
physical scalar field with its exact positive coefficient scale.
Source: 09-subdivision.tex:326–340,384–401. -/
theorem RationalDiskData.normalized_actual (D : RationalDiskData R ρ)
    {x : Space (a + 2)} (hx : x ∈ P.region)
    (hN : R.numerator (clockBasePoint P x) ≠ 0) :
    let v := clockBasePoint P x
    (P.scalar (fun j => x (Fin.castAdd 2 j)) (P.coordinate x) : ℂ) =
      (rationalCoefficientScale M (R.numerator v) (R.denominator v) : ℂ) *
        rationalStateFunction M q (complexify
          (normalizedRationalCoefficientState M q (R.numerator v) (R.denominator v)
            (P.coordinate x).2)) := by
  dsimp only
  rw [normalizedRationalCoefficientState_identity _ _ (R.numerator_degree _) (R.denominator_degree _),
    ← rationalCoefficientNormalization_identity _ _ (R.numerator_degree _) hN
      (D.denominator_center_ne (D.base_actual x hx)), complexRational_real, R.actual x hx]

#print axioms normalizedRationalCoefficientState_mem
#print axioms normalizedRationalCoefficientState_identity
#print axioms closure_normalizedRationalCoefficientImage_subset
#print axioms RationalDiskData.normalized_actual

end Hilbert16.ScalarSubdivision
