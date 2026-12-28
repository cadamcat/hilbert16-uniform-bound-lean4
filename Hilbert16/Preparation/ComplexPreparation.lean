import OAI.Analysis.PathSelection.PreparationStability
import Hilbert16.Preparation.UnitFactorNormalization
/-!
# Normalized complex analytic preparation

A jointly holomorphic germ with finite order on its distinguished axis
admits a monic polynomial factor with holomorphic coefficients and a
nonvanishing holomorphic unit on a parameter-product neighborhood.
At the base parameter the polynomial is a pure coordinate power, and all
nearby polynomial roots lie in the coordinate ball of the factorization.
-/

namespace Hilbert16.Preparation

open Filter
open scoped Topology

/-- A regular complex analytic germ admits normalized preparation on an explicit product region. -/
theorem AnalyticAt.exists_normalized_complex_preparation {n d : ℕ}
    {F : ((Fin n → ℂ) × ℂ) → ℂ} (hF : AnalyticAt ℂ F 0)
    (horder : analyticOrderAt (fun t : ℂ => F (0, t)) 0 = (d : ℕ∞)) :
    ∃ (r : ℝ) (A : Set (Fin n → ℂ))
      (W : (Fin n → ℂ) → Polynomial ℂ) (u : ((Fin n → ℂ) × ℂ) → ℂ),
      0 < r ∧ IsOpen A ∧ (0 : Fin n → ℂ) ∈ A ∧
      W 0 = Polynomial.X ^ d ∧
      (∀ a ∈ A, (W a).Monic ∧ (W a).natDegree = d ∧
        ∀ z, (W a).IsRoot z → z ∈ Metric.ball (0 : ℂ) r) ∧
      (∀ k, AnalyticOnNhd ℂ (fun a => (W a).coeff k) A) ∧
      AnalyticOnNhd ℂ (fun z => (W z.1).eval z.2) (A ×ˢ Set.univ) ∧
      AnalyticOnNhd ℂ u (A ×ˢ Metric.ball 0 r) ∧
      (∀ z ∈ A ×ˢ Metric.ball (0 : ℂ) r, u z ≠ 0) ∧
      Set.EqOn F (fun z => (W z.1).eval z.2 * u z) (A ×ˢ Metric.ball 0 r) := by
  obtain ⟨δ, r, hδ, hr, hdata⟩ :=
    OAI.PathSelection.PreparationLimit.joint_preparation_from_regular_germ
      (a₀ := (0 : Fin n → ℂ)) hF horder
  dsimp only at hdata
  obtain ⟨hW, hcoeff, hWeval, hua, hunz, hfactor⟩ := hdata
  let A : Set (Fin n → ℂ) := Metric.ball 0 δ
  let W : (Fin n → ℂ) → Polynomial ℂ := fun a =>
    OAI.PathSelection.Preparation.preparationPolynomial (fun t => F (a, t)) r d
  let u : ((Fin n → ℂ) × ℂ) → ℂ := fun z =>
    OAI.PathSelection.Preparation.divisionQuotient (fun t => F (z.1, t)) (W z.1) r z.2
  have hA0 : (0 : Fin n → ℂ) ∈ A := Metric.mem_ball_self hδ
  have hua0 : AnalyticAt ℂ u 0 := hua 0 ⟨hA0, Metric.mem_ball_self hr⟩
  have hunz0 : u 0 ≠ 0 := hunz 0 ⟨hA0, Metric.mem_ball_self hr⟩
  have haxisUnit : AnalyticAt ℂ (fun t : ℂ => u (0, t)) 0 :=
    hua0.comp_of_eq ((ContinuousLinearMap.inr ℂ (Fin n → ℂ) ℂ).analyticAt 0)
      (map_zero (ContinuousLinearMap.inr ℂ (Fin n → ℂ) ℂ))
  have haxisFactor : (fun t : ℂ => F (0, t)) =ᶠ[𝓝 0]
      (fun t => (W 0).eval t * u (0, t)) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with t ht
    exact hfactor (show (0, t) ∈ A ×ˢ Metric.ball (0 : ℂ) r from ⟨hA0, ht⟩)
  have hWzero : W 0 = Polynomial.X ^ d :=
    monic_eq_X_pow_of_unit_factorization (hW 0 hA0).1 (hW 0 hA0).2.1
      haxisUnit hunz0 haxisFactor horder
  exact ⟨r, A, W, u, hr, Metric.isOpen_ball, hA0, hWzero, hW, hcoeff,
    hWeval, hua, hunz, hfactor⟩

end Hilbert16.Preparation
