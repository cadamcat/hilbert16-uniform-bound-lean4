import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.MixedLayers.Pending.PolydiscTaylor
import Hilbert16.OneRateLayers.NormalResidualDefs
import Hilbert16.OneRateLayers.Pending.SeriesUniqueness
/-!
# Taylor coefficients of a convergent multi-index power series
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

/- Proof sketch. `f` is continuous on the compact `closedBall 0 (ρ / 2)`, hence bounded by some `M` there. `Hilbert16.MixedLayers.exists_polydisc_taylor m` (with `U = ball 0 ρ`, `R = ρ / 2`) gives `c > 0` and `HasSum (fun α => multiTaylorCoefficient f α * fastMonomial X α) (f X)` for `‖X‖ < c * (ρ / 2)` (the summand there is definitionally this one; `multiTaylorCoefficient`, `fastMonomial` unfold to it). Subtract the given expansion (`HasSum.sub`) and apply `multiIndexSeries_eq_zero` with radius `min ρ (c * ρ / 2)`; conclude by `funext` and `sub_eq_zero`. -/
/-- If an analytic function on a ball about the origin is the sum of a multi-index power series there, its Taylor coefficients are the coefficients of that series. -/
theorem multiTaylorCoefficient_eq_of_hasSum {m : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {f : ComplexSpace m → ℂ} (hf : AnalyticOnNhd ℂ f (Metric.ball 0 ρ))
    {b : (Fin m → ℕ) → ℂ}
    (hb : ∀ X : ComplexSpace m, ‖X‖ < ρ → HasSum (fun α => b α * fastMonomial X α) (f X)) :
    multiTaylorCoefficient f = b := by
  obtain ⟨c, hc, hc_taylor⟩ := Hilbert16.MixedLayers.exists_polydisc_taylor m
  let R : ℝ := ρ / 2
  have hR : 0 < R := by
    dsimp [R]
    linarith
  have hball : Metric.closedBall (0 : ComplexSpace m) R ⊆ Metric.ball 0 ρ := by
    intro X hX
    rw [Metric.mem_closedBall, dist_zero_right] at hX
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [R] at *
    linarith
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ComplexSpace m) R).exists_bound_of_continuousOn
    (hf.continuousOn.mono hball)
  have hrad : 0 < min ρ (c * R) := lt_min hρ (mul_pos hc hR)
  have hzero : ∀ X : ComplexSpace m, ‖X‖ < min ρ (c * R) →
      HasSum (fun α => (multiTaylorCoefficient f α - b α) * fastMonomial X α) 0 := by
    intro X hX
    have hXρ : ‖X‖ < ρ := lt_of_lt_of_le hX (min_le_left _ _)
    have hXR : ‖X‖ < c * R := lt_of_lt_of_le hX (min_le_right _ _)
    have hTaylor := hc_taylor f (Metric.ball 0 ρ) R M hR hf hball hM X hXR
    have hTaylor' : HasSum (fun α : Fin m → ℕ =>
        multiTaylorCoefficient f α * fastMonomial X α) (f X) := by
      simpa [multiTaylorCoefficient, fastMonomial] using hTaylor
    have hDifference := hTaylor'.sub (hb X hXρ)
    have hterms : (fun α : Fin m → ℕ =>
        (multiTaylorCoefficient f α - b α) * fastMonomial X α) =
        (fun α => multiTaylorCoefficient f α * fastMonomial X α -
          b α * fastMonomial X α) := by
      funext α
      ring
    rw [hterms]
    simpa using hDifference
  have hcoeff := multiIndexSeries_eq_zero hrad hzero
  funext α
  have hα := congrFun hcoeff α
  exact sub_eq_zero.mp hα

end Hilbert16.OneRateLayers
