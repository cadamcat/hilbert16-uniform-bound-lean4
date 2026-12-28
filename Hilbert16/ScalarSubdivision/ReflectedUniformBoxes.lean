import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.ScalarSubdivision.StateReflection
/-! # Reflected holomorphic state fields and actual uniform boxes -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

theorem iteratedDeriv_reflected_field (F : ℂ → ℂ) (n : ℕ) (z : ℂ) :
    iteratedDeriv n (fun w => -F (-w)) z =
      -((-1 : ℂ) ^ n * iteratedDeriv n F (-z)) := by
  rw [iteratedDeriv_fun_neg, iteratedDeriv_comp_neg]
  rfl

theorem iteratedDeriv_reflected_norm (F : ℂ → ℂ) (n : ℕ) (z : ℂ) :
    ‖iteratedDeriv n (fun w => -F (-w)) z‖ = ‖iteratedDeriv n F (-z)‖ := by
  rw [iteratedDeriv_reflected_field]
  simp only [norm_neg, norm_mul, norm_pow, norm_one, one_pow, one_mul]

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- Reflection preserves the jet order, scale, uniform constants and
larger analytic disk of the actual physical box.
Source: 09-subdivision.tex:158–174,355–363. -/
def stateReflectionBox (B : UniformBoxForm P) : UniformBoxForm (stateReflectionPiece P) where
  order := B.order
  radius := B.radius
  constant := B.constant
  radius_positive := B.radius_positive
  constant_positive := B.constant_positive
  scale := B.scale
  scale_positive := B.scale_positive
  extension p τ z := -B.extension p τ (-z)
  analytic p τ z hz := by
    have hm : -z ∈ Metric.ball (0 : ℂ) (2 * B.radius) := by
      simpa only [Metric.mem_ball, dist_zero_right, norm_neg] using hz
    exact ((B.analytic p τ (-z) hm).comp analyticAt_id.neg).neg
  actual x hx := by
    change -B.extension (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1
      (-((-(P.coordinate x).2 : ℝ) : ℂ)) =
      ((-P.scalar _ (stateReflection (stateReflection (P.coordinate x))) : ℝ) : ℂ)
    simpa only [Complex.ofReal_neg, neg_neg, stateReflection_stateReflection] using
      congrArg Neg.neg (B.actual x hx)
  estimates x hx := by
    obtain ⟨hstate, hbound, hjet⟩ := B.estimates x hx
    refine ⟨by simpa only [stateReflectionPiece_coordinate, abs_neg] using hstate, ?_, ?_⟩
    · intro z hz
      change ‖-B.extension _ _ (-z)‖ ≤ _
      rw [norm_neg]
      exact hbound (-z) (by simpa only [Metric.mem_ball, dist_zero_right, norm_neg] using hz)
    · change B.scale _ (P.coordinate x).1 ≤
        ∑ j ∈ Finset.range (B.order + 1),
          ‖iteratedDeriv j (fun z => -B.extension _ (P.coordinate x).1 (-z))
            ((-(P.coordinate x).2 : ℝ) : ℂ)‖
      simpa only [iteratedDeriv_reflected_norm, Complex.ofReal_neg, neg_neg] using hjet

#print axioms iteratedDeriv_reflected_field
#print axioms iteratedDeriv_reflected_norm
#print axioms stateReflectionBox

end Hilbert16.ScalarSubdivision
