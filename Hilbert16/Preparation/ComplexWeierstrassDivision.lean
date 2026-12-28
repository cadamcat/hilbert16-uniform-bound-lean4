import Hilbert16.Preparation.ComplexDivision
import Hilbert16.Preparation.ComplexPreparation
/-!
# Complex analytic Weierstrass division

Every holomorphic germ can be divided by a germ of finite order on its
distinguished coordinate axis. The quotient is holomorphic and the remainder
is a polynomial of smaller degree with holomorphic parameter coefficients.
-/

namespace Hilbert16.Preparation

open Filter
open scoped Topology

/-- A regular holomorphic divisor admits analytic division with a lower-degree remainder. -/
theorem AnalyticAt.exists_complex_weierstrass_division {n d : ℕ}
    {F G : ((Fin n → ℂ) × ℂ) → ℂ}
    (hF : AnalyticAt ℂ F 0) (hG : AnalyticAt ℂ G 0)
    (horder : analyticOrderAt (fun t : ℂ => F (0, t)) 0 = (d : ℕ∞)) :
    ∃ (Q : ((Fin n → ℂ) × ℂ) → ℂ) (R : (Fin n → ℂ) → Polynomial ℂ),
      AnalyticAt ℂ Q 0 ∧
      (∀ k, AnalyticAt ℂ (fun a => (R a).coeff k) 0) ∧
      (∀ᶠ a in 𝓝 (0 : Fin n → ℂ), (R a).degree < d) ∧
      ∀ᶠ z in 𝓝 (0 : (Fin n → ℂ) × ℂ),
        G z = F z * Q z + (R z.1).eval z.2 := by
  obtain ⟨r, A, W, U, hr, hA, hA0, hW0, hW, hcoeff, hWeval, hU, hUnz, hfactor⟩ :=
    AnalyticAt.exists_normalized_complex_preparation hF horder
  obtain ⟨V, R, hV, hR, hdegree, hdivision⟩ :=
    AnalyticAt.exists_complex_polynomial_division hG hA hA0 hW0
      (fun a ha => (hW a ha).2.1) hcoeff hWeval
  have hprod0 : (0 : (Fin n → ℂ) × ℂ) ∈ A ×ˢ Metric.ball 0 r :=
    ⟨hA0, Metric.mem_ball_self hr⟩
  refine ⟨(fun z => V z / U z), R,
    hV.div (hU 0 hprod0) (hUnz 0 hprod0), hR, hdegree, ?_⟩
  have hnbhd : ∀ᶠ z : (Fin n → ℂ) × ℂ in 𝓝 0,
      z ∈ A ×ˢ Metric.ball (0 : ℂ) r :=
    (hA.prod Metric.isOpen_ball).mem_nhds hprod0
  filter_upwards [hdivision, hnbhd] with z hgz hz
  rw [hfactor hz, mul_assoc, mul_comm (U z) (V z / U z),
    div_mul_cancel₀ _ (hUnz z hz)]
  exact hgz

end Hilbert16.Preparation
