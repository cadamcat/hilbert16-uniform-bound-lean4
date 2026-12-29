import Mathlib.Analysis.Analytic.Polynomial
import Hilbert16.ScalarSubdivision.RescaledRational
/-! # Complex rational extensions on admitted bases -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Classical

theorem eval₂_translatedPolynomial (P : Polynomial ℝ) (c s : ℝ) (z : ℂ) :
    (translatedPolynomial P c s).eval₂ Complex.ofRealHom z =
      P.eval₂ Complex.ofRealHom ((c : ℂ) + (s : ℂ) * z) := by
  simp only [translatedPolynomial, Polynomial.eval₂_comp, Polynomial.eval₂_add,
    Polynomial.eval₂_C, Polynomial.eval₂_mul, Polynomial.eval₂_X]
  rfl

theorem eval₂_rescaledDenominator (D : Polynomial ℝ) (s : ℝ) (z : ℂ) :
    (rescaledDenominator D s).eval₂ Complex.ofRealHom z =
      (s : ℂ) * D.eval₂ Complex.ofRealHom ((s : ℂ) * z) := by
  simp only [rescaledDenominator, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    eval₂_translatedPolynomial, Complex.ofReal_zero, zero_add]
  rfl

def complexRational (N D : Polynomial ℝ) (z : ℂ) : ℂ :=
  N.eval₂ Complex.ofRealHom z / D.eval₂ Complex.ofRealHom z

theorem complexRational_real (N D : Polynomial ℝ) (z : ℝ) :
    complexRational N D (z : ℂ) = (N.eval z / D.eval z : ℝ) := by
  change N.eval₂ Complex.ofRealHom (Complex.ofRealHom z) /
    D.eval₂ Complex.ofRealHom (Complex.ofRealHom z) = _
  rw [Polynomial.eval₂_at_apply, Polynomial.eval₂_at_apply]
  exact (Complex.ofReal_div _ _).symm

theorem complexRational_analyticOnNhd (N D : Polynomial ℝ) (U : Set ℂ)
    (hD : ∀ z ∈ U, D.eval₂ Complex.ofRealHom z ≠ 0) :
    AnalyticOnNhd ℂ (complexRational N D) U := by
  intro z hz
  have hN := AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (N.map Complex.ofRealHom) z (mem_univ z)
  have hden := AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (D.map Complex.ofRealHom) z (mem_univ z)
  simp only [Polynomial.eval_map] at hN hden
  exact hN.div hden (hD z hz)

/-- Outside the admitted base use the zero analytic function. On the base
the extension is the actual rational field, with no change in its state.
Source: 09-subdivision.tex:278–289. -/
def admittedRationalExtension {ι : Type*} (B : Set ι) (N D : ι → Polynomial ℝ)
    (v : ι) (z : ℂ) : ℂ :=
  if v ∈ B then complexRational (N v) (D v) z else 0

theorem admittedRationalExtension_eq {ι : Type*} (B : Set ι)
    (N D : ι → Polynomial ℝ) {v : ι} (hv : v ∈ B) :
    admittedRationalExtension B N D v = complexRational (N v) (D v) := by
  funext z
  simp only [admittedRationalExtension, if_pos hv]

theorem admittedRationalExtension_analytic {ι : Type*} (B : Set ι)
    (N D : ι → Polynomial ℝ) (U : Set ℂ)
    (hD : ∀ v ∈ B, ∀ z ∈ U, (D v).eval₂ Complex.ofRealHom z ≠ 0) :
    ∀ v, AnalyticOnNhd ℂ (admittedRationalExtension B N D v) U := by
  intro v
  by_cases hv : v ∈ B
  · rw [admittedRationalExtension_eq B N D hv]
    exact complexRational_analyticOnNhd _ _ _ (hD v hv)
  · have heq : admittedRationalExtension B N D v = fun _ => 0 := by
      funext z
      simp only [admittedRationalExtension, if_neg hv]
    rw [heq]
    exact analyticOnNhd_const

end Hilbert16.ScalarSubdivision
