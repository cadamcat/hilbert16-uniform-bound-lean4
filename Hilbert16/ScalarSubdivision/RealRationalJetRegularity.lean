import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.DefinableRationalPowers
import Hilbert16.ScalarSubdivision.ActualScalarDefinability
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

end Hilbert16.ScalarSubdivision
