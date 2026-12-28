import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Constructions
/-! # Cauchy bounds for words of fixed complex directions -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Set Metric

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def directionalJet (v : ι → E) : List ι → (E → ℂ) → E → ℂ
  | [], f => f
  | j :: rest, f => fun x => fderiv ℂ (directionalJet v rest f) x (v j)

theorem directionalJet_analytic {v : ι → E} {f : E → ℂ} {U : Set E}
    (hf : AnalyticOnNhd ℂ f U) (word : List ι) :
    AnalyticOnNhd ℂ (directionalJet v word f) U := by
  induction word with
  | nil => exact hf
  | cons j rest ih =>
    exact (ContinuousLinearMap.apply ℂ ℂ (v j)).comp_analyticOnNhd ih.fderiv

theorem directionalJet_bound_of_ball {v : ι → E} {f : E → ℂ} {x : E} {R M V : ℝ}
    (hana : AnalyticOnNhd ℂ f (ball x R)) (hM : 0 ≤ M) (hV : 0 ≤ V)
    (hv : ∀ j, ‖v j‖ ≤ V) (hb : ∀ y ∈ ball x R, ‖f y‖ ≤ M)
    (word : List ι) {δ : ℝ} (hδ : 0 < δ) {y : E}
    (hy : y ∈ ball x (R - (word.length : ℝ) * δ)) :
    ‖directionalJet v word f y‖ ≤ M * (2 * V / δ) ^ word.length := by
  induction word generalizing y with
  | nil => simpa only [directionalJet, List.length_nil, Nat.cast_zero, zero_mul,
      sub_zero, pow_zero, mul_one] using hb y (by simpa using hy)
  | cons j rest ih =>
    have hlen : ((j :: rest).length : ℝ) = (rest.length : ℝ) + 1 := by simp
    rw [hlen] at hy
    have hdist : dist y x < R - ((rest.length : ℝ) + 1) * δ := mem_ball.mp hy
    have hnonneg : 0 ≤ (rest.length : ℝ) * δ := mul_nonneg (by positivity) hδ.le
    have hyinner : y ∈ ball x (R - (rest.length : ℝ) * δ) := mem_ball.mpr (by linarith)
    have hsub : ball y δ ⊆ ball x (R - (rest.length : ℝ) * δ) := by
      intro z hz
      have := dist_triangle z y x
      have := mem_ball.mp hz
      exact mem_ball.mpr (by linarith)
    have houter : ball y δ ⊆ ball x R :=
      hsub.trans (ball_subset_ball (by linarith))
    let B := M * (2 * V / δ) ^ rest.length
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hmaps : MapsTo (directionalJet v rest f) (ball y δ)
        (closedBall (directionalJet v rest f y) (2 * B)) := by
      intro z hz
      apply mem_closedBall.mpr
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [ih (hsub hz), ih hyinner])
    have hd : ‖fderiv ℂ (directionalJet v rest f) y‖ ≤ 2 * B / δ :=
      Complex.norm_fderiv_le_div_of_mapsTo_ball
        ((directionalJet_analytic hana rest).mono houter).differentiableOn hmaps hδ
    change ‖fderiv ℂ (directionalJet v rest f) y (v j)‖ ≤ _
    calc
      _ ≤ ‖fderiv ℂ (directionalJet v rest f) y‖ * ‖v j‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (2 * B / δ) * V := mul_le_mul hd (hv j) (norm_nonneg _) (by positivity)
      _ = M * (2 * V / δ) ^ (j :: rest).length := by
        simp only [List.length_cons, pow_succ, B]
        ring

theorem directionalJet_bound_at_center {v : ι → E} {f : E → ℂ} {x : E} {R M V : ℝ}
    (hana : AnalyticOnNhd ℂ f (ball x R)) (hR : 0 < R) (hM : 0 ≤ M) (hV : 0 ≤ V)
    (hv : ∀ j, ‖v j‖ ≤ V) (hb : ∀ y ∈ ball x R, ‖f y‖ ≤ M) (word : List ι) :
    ‖directionalJet v word f x‖ ≤ M * (2 * V * (word.length + 1) / R) ^ word.length := by
  let δ := R / (word.length + 1 : ℝ)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hroom : 0 < R - (word.length : ℝ) * δ := by
    dsimp [δ]
    have heq : R - (word.length : ℝ) * (R / (word.length + 1 : ℝ)) =
        R / (word.length + 1 : ℝ) := by field_simp; ring
    rw [heq]
    positivity
  have hh := directionalJet_bound_of_ball hana hM hV hv hb word hδ (mem_ball_self hroom)
  have heq : 2 * V / δ = 2 * V * (word.length + 1) / R := by dsimp [δ]; field_simp
  simpa only [heq] using hh

end Hilbert16.MixedLayers.MixedSepExpansion
