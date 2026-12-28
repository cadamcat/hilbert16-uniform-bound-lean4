import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.ExactZeroCharts.ComplexJetCauchy
import Hilbert16.MixedLayers.Weighted.Pending.Sources.RealProjection
/-! # Bounded jets of the rational derivative of a coordinate rule -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedWeightedChart.SourceFactory

open Set Hilbert16.Blueprint Hilbert16.ExactZeroCharts

variable {d : ℕ}

def ruleRational (c : Fin d) (x : ComplexSpace d) : ℂ :=
  (Real.pi : ℂ)⁻¹ * (1 + (x c) ^ 2)⁻¹

private theorem quadratic_factor (z : ℂ) : 1 + z ^ 2 = (z - Complex.I) * (z + Complex.I) := by
  have h : (z - Complex.I) * (z + Complex.I) = z ^ 2 - Complex.I ^ 2 := by ring
  rw [h, Complex.I_sq]
  ring

theorem ruleRational_analytic (c : Fin d) :
    AnalyticOnNhd ℂ (ruleRational c) {x | |(x c).im| < 1} := by
  intro x hx
  change |(x c).im| < 1 at hx
  have hminus : x c - Complex.I ≠ 0 := by
    intro h
    have h' := sub_eq_zero.mp h
    rw [h'] at hx
    norm_num at hx
  have hplus : x c + Complex.I ≠ 0 := by
    intro h
    have h' : x c = -Complex.I := eq_neg_of_add_eq_zero_left h
    rw [h'] at hx
    norm_num at hx
  have hden : 1 + (x c) ^ 2 ≠ 0 := by
    rw [quadratic_factor]
    exact mul_ne_zero hminus hplus
  exact analyticAt_const.mul
    ((analyticAt_const.add (((analyticAt_pi_iff.mp analyticAt_id) c).pow 2)).inv hden)

theorem ruleRational_ball_bound (c : Fin d) (x : ComplexSpace d) :
    ∀ y ∈ Metric.ball (realProjection x) (1 / 2 : ℝ),
      |(y c).im| < 1 / 2 ∧ ‖ruleRational c y‖ ≤ ‖(Real.pi : ℂ)⁻¹‖ * 4 := by
  intro y hy
  have hball : ‖y - realProjection x‖ < 1 / 2 := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hy
  have hcoord : ‖y c - realProjection x c‖ ≤ ‖y - realProjection x‖ :=
    norm_le_pi_norm (y - realProjection x) c
  have him : |(y c).im| < 1 / 2 := by
    have h := (Complex.abs_im_le_norm (y c - realProjection x c)).trans_lt
      (hcoord.trans_lt hball)
    simpa [realProjection_apply] using h
  refine ⟨him, ?_⟩
  have hminus : 1 / 2 ≤ ‖y c - Complex.I‖ := by
    have h := Complex.abs_im_le_norm (y c - Complex.I)
    simp only [Complex.sub_im, Complex.I_im] at h
    have h' := neg_le_abs ((y c).im - 1)
    have hi := (abs_lt.mp him).2
    linarith
  have hplus : 1 / 2 ≤ ‖y c + Complex.I‖ := by
    have h := Complex.abs_im_le_norm (y c + Complex.I)
    simp only [Complex.add_im, Complex.I_im] at h
    have h' := le_abs_self ((y c).im + 1)
    have hi := (abs_lt.mp him).1
    linarith
  have hden : 1 / 4 ≤ ‖1 + (y c) ^ 2‖ := by
    rw [quadratic_factor, norm_mul]
    nlinarith
  have hinv : (‖1 + (y c) ^ 2‖)⁻¹ ≤ 4 := by
    rw [← one_div]
    exact (div_le_iff₀ (by linarith : 0 < ‖1 + (y c) ^ 2‖)).2 (by linarith)
  simpa only [ruleRational, norm_mul, norm_inv] using
    mul_le_mul_of_nonneg_left hinv (norm_nonneg ((Real.pi : ℂ)⁻¹))

/-- All requested jets of the derivative of the coordinate rule have one global bound. -/
theorem ruleRational_jet_bound (c : Fin d) (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ wd : List (ComplexDerivativeSlot d), wd.length ≤ N →
      ∀ x : ComplexSpace d,
        ‖complexIndependentJet wd (fun y => ruleRational c (realProjection y)) x‖ ≤ B := by
  let R : ℝ := 1 / 2
  let δ : ℝ := R / (2 * ((N : ℝ) + 1))
  let M : ℝ := ‖(Real.pi : ℂ)⁻¹‖ * 4
  have hδ : 0 < δ := by dsimp [δ, R]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hU : IsOpen {y : ComplexSpace d | |(y c).im| < 1} :=
    isOpen_lt ((Complex.continuous_im.comp (continuous_apply c)).abs) continuous_const
  have hin : ∀ x : ComplexSpace d, realProjection x ∈ {y | |(y c).im| < 1} := by
    intro x
    simp [realProjection_apply]
  refine ⟨M * (1 + δ⁻¹) ^ N, mul_nonneg hM (by positivity), ?_⟩
  intro wd hwd x
  rw [jet_realProjection hU (ruleRational_analytic c) hin wd x]
  split_ifs with hreal
  · have hana : AnalyticOnNhd ℂ (ruleRational c) (Metric.ball (realProjection x) R) :=
      (ruleRational_analytic c).mono (fun y hy =>
        lt_trans (ruleRational_ball_bound c x y hy).1 (by norm_num))
    have hbnd : ∀ y ∈ Metric.ball (realProjection x) R, ‖ruleRational c y‖ ≤ M :=
      fun y hy => (ruleRational_ball_bound c x y hy).2
    have hy : realProjection x ∈ Metric.ball (realProjection x) (R - wd.length * δ) := by
      rw [Metric.mem_ball, dist_self]
      have hlen : (wd.length : ℝ) ≤ (N : ℝ) := by exact_mod_cast hwd
      have hNd : ((N : ℝ) + 1) * δ = R / 2 := by
        dsimp [δ]
        field_simp
      have hld : (wd.length : ℝ) * δ ≤ R / 2 := by
        rw [← hNd]
        exact mul_le_mul_of_nonneg_right (by linarith) hδ.le
      dsimp [R] at hld ⊢
      linarith
    have hbd := complexIndependentJet_bound_of_ball hana hbnd wd hδ hy
    calc _ ≤ M / δ ^ wd.length := hbd
      _ = M * (δ⁻¹) ^ wd.length := by rw [inv_pow, div_eq_mul_inv]
      _ ≤ M * (1 + δ⁻¹) ^ N := by
        apply mul_le_mul_of_nonneg_left _ hM
        exact (pow_le_pow_left₀ (by positivity) (by linarith) _).trans
          (pow_le_pow_right₀ (by linarith [show (0 : ℝ) ≤ δ⁻¹ by positivity]) hwd)
  · simp only [norm_zero]
    positivity

end Hilbert16.MixedLayers.MixedWeightedChart.SourceFactory
