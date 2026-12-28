import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.CauchyBounds
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.FunctionJets
/-! # Iterated directional Cauchy estimates for word jets -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedChargeExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The Cauchy loss for a fixed word depends only on its directions and the ball radius. -/
theorem exists_functionJet_bound {S : MixedSpec} {d : ℕ} {K : ScalarKernel d}
    (C : MixedCertificate K S) (word : List (Fin d)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (f : ((ℂ × ℂ) × MixedCoefficientPoint S) → ℂ)
      (z : (ℂ × ℂ) × MixedCoefficientPoint S) (R M : ℝ), 0 < R →
      AnalyticOnNhd ℂ f (Metric.ball z R) → (∀ w ∈ Metric.ball z R, ‖f w‖ ≤ M) →
      ∀ w ∈ Metric.ball z (R / 2 ^ word.length),
        ‖functionJet C word f w‖ ≤ A * M / R ^ word.length := by
  induction word with
  | nil =>
    refine ⟨1,zero_le_one,fun f z R M hR hf hM w hw => ?_⟩
    simpa [functionJet] using hM w (by simpa using hw)
  | cons j rest ih =>
    obtain ⟨A,hA,hb⟩ := ih
    refine ⟨A * 2 ^ (rest.length + 1) * ‖mixedDirection (C.layout (Pi.single j 1))‖,
      by positivity, fun f z R M hR hf hM w hw => ?_⟩
    have hsub : Metric.ball z (R / 2 ^ rest.length) ⊆ Metric.ball z R :=
      Metric.ball_subset_ball (div_le_self hR.le (one_le_pow₀ (by norm_num)))
    have hrest := functionJet_analytic C rest f _ (hf.mono hsub)
    have hr : 0 < R / 2 ^ rest.length := div_pos hR (by positivity)
    have hw' : w ∈ Metric.ball z ((R / 2 ^ rest.length) / 2) := by
      simpa only [List.length_cons, pow_succ, div_div] using hw
    have hbound := norm_fderiv_ball_le hr hrest (hb f z R M hR hf hM) hw'
      (mixedDirection (C.layout (Pi.single j 1)))
    change ‖fderiv ℂ (functionJet C rest f) w _‖ ≤ _
    refine hbound.trans_eq ?_
    simp only [List.length_cons, pow_succ]
    field_simp <;> ring

end Hilbert16.MixedLayers.MixedChargeExpansion
