import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ActualScalarDefinability
import Hilbert16.ScalarSubdivision.DefinableCoefficients
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.DefinableRationalPowers
import Hilbert16.ScalarSubdivision.PolynomialFamilyEvaluation
import Hilbert16.ScalarSubdivision.RealRationalJetNumerators
/-! # Definability and continuity of arbitrary rational state jets -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Preparation

theorem real_rational_jet_definable {n M q : ℕ} {C : Set (Space n)}
    {N D : Space n → Polynomial ℝ} {z : Space n → ℝ} (hC : GloballySubanalytic C)
    (hN : DefinablePolynomialFamily C N) (hD : DefinablePolynomialFamily C D)
    (hdegN : ∀ v, (N v).natDegree ≤ M) (hdegD : ∀ v, (D v).natDegree ≤ q)
    (hz : GloballySubanalyticOn C z) (hregular : ∀ v ∈ C, (D v).eval (z v) ≠ 0) (k : ℕ) :
    GloballySubanalyticOn C (fun v => iteratedDeriv k
      (fun t : ℝ => (N v).eval t / (D v).eval t) (z v)) := by
  have hnum := (hN.realRationalJetNumerator hC hD k).eval_at
    (fun v => realRationalJetNumerator_degree _ _ (hdegN v) (hdegD v) k) hz
  have hden := globallySubanalyticOn_pow (hD.eval_at hdegD hz) (k + 1)
  exact globallySubanalyticOn_eqOn (globallySubanalyticOn_div hnum hden)
    (fun v hv => (real_rational_jet_formula _ _ k _ (hregular v hv)).symm)

theorem polynomialFamily_mul_coeff_continuousOn {T : Type*} [TopologicalSpace T]
    {U : Set T} {N D : T → Polynomial ℝ}
    (hN : ∀ k : ℕ, ContinuousOn (fun v => (N v).coeff k) U)
    (hD : ∀ k : ℕ, ContinuousOn (fun v => (D v).coeff k) U) (k : ℕ) :
    ContinuousOn (fun v => (N v * D v).coeff k) U := by
  simp only [Polynomial.coeff_mul]
  exact continuousOn_finsetSum _ (fun ij _ => (hN ij.1).mul (hD ij.2))

theorem polynomialFamily_realRationalJetNumerator_coeff_continuousOn
    {T : Type*} [TopologicalSpace T] {U : Set T} {N D : T → Polynomial ℝ}
    (hN : ∀ k : ℕ, ContinuousOn (fun v => (N v).coeff k) U)
    (hD : ∀ k : ℕ, ContinuousOn (fun v => (D v).coeff k) U) (k j : ℕ) :
    ContinuousOn (fun v => (realRationalJetNumerator (N v) (D v) k).coeff j) U := by
  induction k generalizing j with
  | zero => exact hN j
  | succ k ih =>
    have hC (l : ℕ) : ContinuousOn (fun v =>
        (Polynomial.C (k + 1 : ℝ) * realRationalJetNumerator (N v) (D v) k).coeff l) U := by
      simpa only [Polynomial.coeff_C_mul] using (ih l).const_mul (k + 1 : ℝ)
    apply ((polynomialFamily_mul_coeff_continuousOn
      (polynomialFamily_derivative_coeff_continuousOn ih) hD j).sub
      (polynomialFamily_mul_coeff_continuousOn hC
        (polynomialFamily_derivative_coeff_continuousOn hD) j)).congr
    intro v _
    simp only [realRationalJetNumerator, Polynomial.coeff_sub, Pi.sub_apply]

theorem real_rational_jet_continuousOn {T : Type*} [TopologicalSpace T]
    {U : Set T} {N D : T → Polynomial ℝ} {z : T → ℝ} {M q : ℕ}
    (hdegN : ∀ v, (N v).natDegree ≤ M) (hdegD : ∀ v, (D v).natDegree ≤ q)
    (hN : ∀ k : ℕ, ContinuousOn (fun v => (N v).coeff k) U)
    (hD : ∀ k : ℕ, ContinuousOn (fun v => (D v).coeff k) U)
    (hz : ContinuousOn z U) (hregular : ∀ v ∈ U, (D v).eval (z v) ≠ 0) (k : ℕ) :
    ContinuousOn (fun v => iteratedDeriv k (fun t : ℝ => (N v).eval t / (D v).eval t) (z v)) U := by
  have hnum := polynomialFamily_eval_continuousOn
    (fun v => realRationalJetNumerator_degree _ _ (hdegN v) (hdegD v) k)
    (polynomialFamily_realRationalJetNumerator_coeff_continuousOn hN hD k) hz
  have hden := (polynomialFamily_eval_continuousOn hdegD hD hz).pow (k + 1)
  exact (hnum.div hden (fun v hv => pow_ne_zero _ (hregular v hv))).congr
    (fun v hv => real_rational_jet_formula _ _ k _ (hregular v hv))

#print axioms real_rational_jet_definable
#print axioms polynomialFamily_realRationalJetNumerator_coeff_continuousOn
#print axioms real_rational_jet_continuousOn

end Hilbert16.ScalarSubdivision
