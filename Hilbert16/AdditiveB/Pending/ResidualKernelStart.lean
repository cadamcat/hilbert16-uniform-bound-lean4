import Hilbert16.AdditiveA.LateralParts
import Hilbert16.AdditiveB.MajorantDefs
import Hilbert16.AdditiveB.Pending.ResidualIntegratingFactor
import Hilbert16.AdditiveB.Pending.ResidualLegIntegral
import Hilbert16.AdditiveB.Pending.ResidualLogSegment
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveExtendedPolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
/-! # The zero-data inverse at points of the decaying vertex ball outside the polygon -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.AdditiveA

private lemma integral_exp_decay_le (u : ℝ) :
    ∫ τ in (0 : ℝ)..1, u * Real.exp (u * (τ - 1)) ≤ 1 := by
  have hd : ∀ τ ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun τ => Real.exp (u * (τ - 1))) (u * Real.exp (u * (τ - 1))) τ := by
    intro τ _
    have hsub : HasDerivAt (fun τ => τ - 1) 1 τ :=
      (hasDerivAt_sub_const_iff 1).mpr (hasDerivAt_id' τ)
    have h1 : HasDerivAt (fun τ => u * (τ - 1)) u τ := by
      simpa using HasDerivAt.const_mul u hsub
    have hexp := HasDerivAt.exp h1
    rw [mul_comm] at hexp
    exact hexp
  have hint : IntervalIntegrable (fun τ => u * Real.exp (u * (τ - 1))) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    apply Continuous.continuousOn
    fun_prop
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  rw [hFTC]
  have h0 : 0 ≤ Real.exp (u * (0 - 1)) := (Real.exp_pos _).le
  simp only [sub_self, mul_zero, Real.exp_zero]
  linarith

private lemma leg_integral_ratio_bound (a : ℝ) (ha : 0 < a) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ρ * ∫ τ in (0 : ℝ)..1, Real.exp (a * ρ * (τ - 1)) ≤ 1 / a := by
  rcases eq_or_lt_of_le hρ with rfl | hρ_pos
  · simp only [mul_zero, zero_mul]
    exact div_nonneg zero_le_one ha.le
  · let u := a * ρ
    have hu : 0 < u := mul_pos ha hρ_pos
    have h1 := integral_exp_decay_le u
    have hint_eq : (∫ τ in (0 : ℝ)..1, u * Real.exp (u * (τ - 1))) =
        u * ∫ τ in (0 : ℝ)..1, Real.exp (u * (τ - 1)) :=
      intervalIntegral.integral_const_mul u (fun τ => Real.exp (u * (τ - 1)))
    rw [hint_eq] at h1
    have hcomm : u * (∫ τ in (0 : ℝ)..1, Real.exp (u * (τ - 1))) =
        a * (ρ * ∫ τ in (0 : ℝ)..1, Real.exp (a * ρ * (τ - 1))) := by
      dsimp [u]
      ring
    rw [hcomm] at h1
    rw [mul_comm a] at h1
    exact (le_div_iff₀ ha).mpr h1

private lemma leg_integral_const_bound (C : ℝ) (hC : 0 ≤ C) (ρ : ℝ) (hρ16 : ρ ≤ 1 / 16) :
    ρ * ∫ _τ in (0 : ℝ)..1, C ≤ C / 16 := by
  have hint : (∫ _τ in (0 : ℝ)..1, C) = C := by simp
  rw [hint]
  calc ρ * C ≤ (1 / 16) * C := mul_le_mul_of_nonneg_right hρ16 hC
    _ = C / 16 := by ring

private lemma continuousOn_exp_phi_mul_f (G : AdditiveLateralGeometry) (upper : Bool) (q R : ℝ)
    (hq : G.threshold < q) (hR : 4 * q < R) (Δ : ℤ) (κ : ℝ) (γ : ℂ) (f : ℂ → ℂ)
    (hf : ContinuousOn f (G.domain upper q R)) :
    ContinuousOn (fun w => Complex.exp ((Δ : ℂ) * (w + γ * G.logarithm upper q R w) +
      (κ : ℂ) * G.logarithm upper q R w) * f w) (G.domain upper q R) := by
  have hL_an := G.analytic upper q R hq hR
  have hL_cont : ContinuousOn (G.logarithm upper q R) (G.domain upper q R) := hL_an.continuousOn
  have hΦ : ContinuousOn (fun w => (Δ : ℂ) * (w + γ * G.logarithm upper q R w) +
      (κ : ℂ) * G.logarithm upper q R w) (G.domain upper q R) := by
    apply ContinuousOn.add
    · apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.add continuousOn_id
      apply ContinuousOn.mul continuousOn_const hL_cont
    · apply ContinuousOn.mul continuousOn_const hL_cont
  have hexp : ContinuousOn (fun w => Complex.exp ((Δ : ℂ) * (w + γ * G.logarithm upper q R w) +
      (κ : ℂ) * G.logarithm upper q R w)) (G.domain upper q R) :=
    Complex.continuous_exp.comp_continuousOn hΦ
  exact hexp.mul hf

private lemma residualLeftExcess_le (G : AdditiveLateralGeometry) (upper : Bool) (q R : ℝ) (w : ℂ) :
    residualLeftExcess G upper q R w ≤ ‖w - residualLeftVertex G R‖ := by
  unfold residualLeftExcess
  split_ifs
  · rfl
  · exact norm_nonneg _

private lemma residualRightExcess_le (G : AdditiveLateralGeometry) (upper : Bool) (q R : ℝ) (w : ℂ) :
    residualRightExcess G upper q R w ≤ ‖w - residualRightVertex G R‖ := by
  unfold residualRightExcess
  split_ifs
  · rfl
  · exact norm_nonneg _

private lemma norm_rightVertex_sub_leftVertex (G : AdditiveLateralGeometry) (R : ℝ) (hR : 0 ≤ R) :
    ‖residualRightVertex G R - residualLeftVertex G R‖ = 2 * G.factor * R := by
  unfold residualRightVertex residualLeftVertex
  have hsub : ((G.factor * R : ℝ) : ℂ) - (((-(G.factor * R) : ℝ) : ℂ)) =
      (((2 * G.factor * R : ℝ) : ℂ)) := by push_cast; ring
  rw [hsub]
  have hpos : 0 ≤ 2 * G.factor * R := by
    have hf : 0 ≤ G.factor := by linarith [G.factor_large]
    nlinarith
  exact Complex.norm_real (2 * G.factor * R) ▸ (Real.norm_of_nonneg hpos)

private lemma not_mem_rightBall_of_mem_leftBall (G : AdditiveLateralGeometry) (hG : StandardGeometry G)
    (q R : ℝ) (hq : G.threshold < q) (hR : 4 * q < R) {w : ℂ}
    (hw : w ∈ Metric.ball (residualLeftVertex G R) G.vertexRadius) :
    w ∉ Metric.ball (residualRightVertex G R) G.vertexRadius := by
  intro hwR
  rw [Metric.mem_ball, dist_eq_norm] at hw hwR
  rcases hG with ⟨hfactor, -, -, -, hvad, -⟩
  have hq1 : 1 < q := G.threshold_large.trans hq
  have hR0 : 0 ≤ R := by linarith
  have hdist : ‖residualRightVertex G R - residualLeftVertex G R‖ ≤
      ‖w - residualRightVertex G R‖ + ‖w - residualLeftVertex G R‖ := by
    have htri := norm_sub_le (residualRightVertex G R - w) (residualLeftVertex G R - w)
    have heq1 : (residualRightVertex G R - w) - (residualLeftVertex G R - w) =
        residualRightVertex G R - residualLeftVertex G R := by ring
    have heq2 : ‖residualRightVertex G R - w‖ = ‖w - residualRightVertex G R‖ := norm_sub_rev _ _
    have heq3 : ‖residualLeftVertex G R - w‖ = ‖w - residualLeftVertex G R‖ := norm_sub_rev _ _
    rw [heq1] at htri
    rw [heq2, heq3] at htri
    exact htri
  have hval := norm_rightVertex_sub_leftVertex G R hR0
  rw [hval, hfactor] at hdist
  rw [hvad] at hw hwR
  linarith

private lemma not_mem_leftBall_of_mem_rightBall (G : AdditiveLateralGeometry) (hG : StandardGeometry G)
    (q R : ℝ) (hq : G.threshold < q) (hR : 4 * q < R) {w : ℂ}
    (hw : w ∈ Metric.ball (residualRightVertex G R) G.vertexRadius) :
    w ∉ Metric.ball (residualLeftVertex G R) G.vertexRadius := by
  intro hwL
  exact not_mem_rightBall_of_mem_leftBall G hG q R hq hR hwL hw

private lemma residualRightExcess_eq_zero_of_mem_leftBall (G : AdditiveLateralGeometry)
    (hG : StandardGeometry G) (upper : Bool) (q R : ℝ) (hq : G.threshold < q) (hR : 4 * q < R)
    {w : ℂ} (hw : w ∈ Metric.ball (residualLeftVertex G R) G.vertexRadius) :
    residualRightExcess G upper q R w = 0 := by
  unfold residualRightExcess
  have hnot := not_mem_rightBall_of_mem_leftBall G hG q R hq hR hw
  split_ifs with h
  · exact False.elim (hnot h.1)
  · rfl

private lemma residualLeftExcess_eq_zero_of_mem_rightBall (G : AdditiveLateralGeometry)
    (hG : StandardGeometry G) (upper : Bool) (q R : ℝ) (hq : G.threshold < q) (hR : 4 * q < R)
    {w : ℂ} (hw : w ∈ Metric.ball (residualRightVertex G R) G.vertexRadius) :
    residualLeftExcess G upper q R w = 0 := by
  unfold residualLeftExcess
  have hnot := not_mem_leftBall_of_mem_rightBall G hG q R hq hR hw
  split_ifs with h
  · exact False.elim (hnot h.1)
  · rfl

private lemma norm_residualStartVertex (G : AdditiveLateralGeometry) (hG : StandardGeometry G)
    (R : ℝ) (hR : 0 ≤ R) (Δ : ℤ) :
    ‖residualStartVertex G R Δ‖ = 9 * R := by
  unfold residualStartVertex
  rcases hG with ⟨hfactor, -, -, -, -, -⟩
  split_ifs
  · unfold residualLeftVertex
    rw [hfactor]
    have hid : ((-((9 : ℝ) * R) : ℝ) : ℂ) = -(((9 * R : ℝ) : ℂ)) := by push_cast; rfl
    rw [hid, norm_neg]
    have hpos : 0 ≤ 9 * R := by linarith
    exact Complex.norm_real (9 * R) ▸ (Real.norm_of_nonneg hpos)
  · unfold residualRightVertex
    rw [hfactor]
    have hpos : 0 ≤ 9 * R := by linarith
    exact Complex.norm_real (9 * R) ▸ (Real.norm_of_nonneg hpos)

private lemma modulus_ge_35_q_of_mem_startBall (G : AdditiveLateralGeometry) (hG : StandardGeometry G)
    (q R : ℝ) (hq : G.threshold < q) (hR : 4 * q < R) (Δ : ℤ) {z : ℂ}
    (hz : z ∈ Metric.ball (residualStartVertex G R Δ) G.vertexRadius) :
    35 * q ≤ ‖z‖ := by
  have hvad := hG.2.2.2.2.1
  have hq1 : 1 < q := G.threshold_large.trans hq
  have hR0 : 0 ≤ R := by linarith
  have hdist : ‖z - residualStartVertex G R Δ‖ < 1 / 16 := by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    rw [hvad] at hz
    exact hz
  have hnv := norm_residualStartVertex G hG R hR0 Δ
  have htri : ‖residualStartVertex G R Δ‖ ≤ ‖z‖ + ‖residualStartVertex G R Δ - z‖ := by
    have h1 := norm_add_le (residualStartVertex G R Δ - z) z
    rw [sub_add_cancel] at h1
    linarith
  rw [norm_sub_rev] at htri
  rw [hnv] at htri
  linarith

private lemma startBall_subset_domain (G : AdditiveLateralGeometry) (upper : Bool) (q R : ℝ) (Δ : ℤ) :
    Metric.ball (residualStartVertex G R Δ) G.vertexRadius ⊆ G.domain upper q R := by
  unfold AdditiveLateralGeometry.domain additiveExtendedPolygon residualStartVertex residualLeftVertex residualRightVertex
  split_ifs
  · intro z hz
    have heq : ((-(G.factor * R) : ℝ) : ℂ) = (- ((G.factor * R : ℝ) : ℂ)) := by push_cast; rfl
    rw [heq] at hz
    exact Or.inl (Or.inr hz)
  · intro z hz
    exact Or.inr hz

private lemma log_increment_le (G : AdditiveLateralGeometry) (hG : StandardGeometry G)
    (upper : Bool) (q R : ℝ) (hq : G.threshold < q) (hR : 4 * q < R) (Δ : ℤ) {w : ℂ}
    (hw : w ∈ Metric.ball (residualStartVertex G R Δ) G.vertexRadius)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    let v := residualStartVertex G R Δ
    let ζ := v + (τ : ℂ) * (w - v)
    ‖G.logarithm upper q R w - G.logarithm upper q R ζ‖ ≤ (1 - τ) * ‖w - v‖ / (35 * q) := by
  intro v ζ
  let p := ζ
  let p' := w
  have hq_pos : 0 < 35 * q := by
    have : 1 < q := G.threshold_large.trans hq
    linarith
  have hsub_u : ∀ s ∈ Icc (0 : ℝ) 1, ∃ u ∈ Icc (0 : ℝ) 1,
      p + (s : ℂ) * (p' - p) = v + (u : ℂ) * (w - v) ∧ u ≤ 1 := by
    intro s hs
    refine ⟨τ + s * (1 - τ), ?_, ?_, ?_⟩
    · constructor
      · calc 0 ≤ τ := hτ.1
          _ ≤ τ + s * (1 - τ) := by nlinarith [hτ.1, hτ.2, hs.1, hs.2]
      · calc τ + s * (1 - τ) ≤ τ + 1 * (1 - τ) := by nlinarith [hs.2, hτ.2]
          _ = 1 := by ring
    · dsimp [p, p', ζ]
      push_cast
      ring
    · calc τ + s * (1 - τ) ≤ τ + 1 * (1 - τ) := by nlinarith [hs.2, hτ.2]
        _ = 1 := by ring
  have hmem_ball : ∀ s ∈ Icc (0 : ℝ) 1,
      p + (s : ℂ) * (p' - p) ∈ Metric.ball v G.vertexRadius := by
    intro s hs
    obtain ⟨u, hu, heq, -⟩ := hsub_u s hs
    rw [heq]
    rw [Metric.mem_ball, dist_eq_norm]
    have hdist : ‖v + (u : ℂ) * (w - v) - v‖ = u * ‖w - v‖ := by
      have : v + (u : ℂ) * (w - v) - v = (u : ℂ) * (w - v) := by ring
      rw [this, norm_mul]
      have : ‖(u : ℂ)‖ = u := by
        exact Complex.norm_real u ▸ (Real.norm_of_nonneg hu.1)
      rw [this]
    rw [hdist]
    calc u * ‖w - v‖ ≤ 1 * ‖w - v‖ := mul_le_mul_of_nonneg_right hu.2 (norm_nonneg _)
      _ = ‖w - v‖ := by ring
      _ < G.vertexRadius := by rw [Metric.mem_ball, dist_eq_norm] at hw; exact hw
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, p + (s : ℂ) * (p' - p) ∈ G.domain upper q R := by
    intro s hs
    exact startBall_subset_domain G upper q R Δ (hmem_ball s hs)
  have hfar : ∀ s ∈ Icc (0 : ℝ) 1, 35 * q ≤ ‖p + (s : ℂ) * (p' - p)‖ := by
    intro s hs
    exact modulus_ge_35_q_of_mem_startBall G hG q R hq hR Δ (hmem_ball s hs)
  have hlog := residual_log_segment G upper q R hq hR hq_pos hseg hfar
  have hdist_pp' : ‖p' - p‖ = (1 - τ) * ‖w - v‖ := by
    dsimp [p, p', ζ]
    have hid : w - (v + (τ : ℂ) * (w - v)) = (1 - (τ : ℂ)) * (w - v) := by ring
    rw [hid, norm_mul]
    have h1τ : 0 ≤ 1 - τ := by linarith [hτ.2]
    have : ‖1 - (τ : ℂ)‖ = 1 - τ := by
      have : (1 - (τ : ℂ)) = (((1 - τ : ℝ) : ℂ)) := by push_cast; rfl
      rw [this]
      exact Complex.norm_real (1 - τ) ▸ (Real.norm_of_nonneg h1τ)
    rw [this]
  rw [hdist_pp'] at hlog
  exact hlog.1

/- Proof sketch. Take `θ₀ := 70 * (1 + K) + 2`, `C₀ := 2`,
`J Δ κ _ _ := if |κ| ≤ K |Δ| then 2 / |Δ| else exp ((2 |Δ| + |κ|) / 16) / 16`. Let `v` be the start
vertex, `ρ := ‖w - v‖ < 1/16`, `λ := if 0 < Δ then lamL else lamR` (`λ ≥ 2 |Δ|`). Near `v` the
polygon is the open cone `|im (ζ - v)| < 3 · (distance of re ζ to re v, measured into the polygon)`
(the obstacle line holds automatically within `1/16` of a vertex since `o q < t (9R - 1)`), so
the segment `ζ τ = v + τ (w - v)` (in the ball, which lies in the domain) stays outside the
polygon for `τ ∈ (0,1]`; the far ball is disjoint. Hence the weight at `ζ τ` is
`exp (λ τ ρ)` (also at `τ = 0`: excess `0`) and at `w` it is `exp (λ ρ)`.
Kernel: `re (Φ ζ - Φ w) ≤ |Δ| (1-τ) ρ + |Δ| ‖γ‖ ‖L w - L ζ‖ + |κ| |log ‖w‖ - log ‖ζ‖|` with
`‖ζ‖ ≥ 9R - 1/16 ≥ 35 q` (`residual_log_segment`, `r = 35 q`), so the last two terms are at most
`(1-τ) ρ (|Δ| / 35 + |κ| / 35)`; in the ratio case (`θ₁ ≥ 70 (1 + K)`) at most `(1-τ) ρ |Δ| / 2`.
Ratio case: `‖exp (Φ ζ - Φ w)‖ exp (λ τ ρ) ≤ exp (λ ρ) exp (-(1-τ) ρ |Δ| / 2)`, and
`residual_leg_integral` gives `‖t w‖ ≤ M exp (λ ρ) ρ ∫₀¹ exp (-(1-τ) ρ |Δ| / 2) ≤ (2 / |Δ|) M exp (λ ρ)`.
General case: the same with the factor `exp ((2|Δ| + |κ|) ρ)`, `ρ ≤ 1/16` and `∫ ≤ 1`. -/
/-- At points of the decaying vertex ball outside the polygon the zero-data inverse of the
lateral transport operator is bounded in the vertex weight with rate at least `2 |Δ|`: by
`C₀ / |Δ|` when the power is at most `K |Δ|`, by a finite constant otherwise.
Source: `06-additive.tex:215–228,333–347`. -/
theorem residual_kernel_start (K : ℝ) (hK : 0 ≤ K) : ∃ C₀ θ₀ : ℝ, 0 < C₀ ∧ 1 < θ₀ ∧
    ∃ J : ℤ → ℝ → ℝ → ℝ → ℝ, ∀ (Δ : ℤ) (κ lamL lamR : ℝ), Δ ≠ 0 →
      2 * max (Δ : ℝ) 0 ≤ lamL → 2 * max (-(Δ : ℝ)) 0 ≤ lamR →
      0 ≤ J Δ κ lamL lamR ∧ (|κ| ≤ K * |(Δ : ℝ)| → J Δ κ lamL lamR ≤ C₀ / |(Δ : ℝ)|) ∧
      ∀ θ₁, θ₀ ≤ θ₁ → ∀ G : AdditiveLateralGeometry, StandardGeometry G → θ₁ ≤ G.threshold →
        ResidualKernelBoundOn G θ₁ Δ κ lamL lamR (J Δ κ lamL lamR)
          (fun upper q R => {w | w ∈ Metric.ball (residualStartVertex G R Δ) G.vertexRadius ∧
            w ∉ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper}) := by
  refine ⟨2, 70 * (1 + K) + 2, by norm_num, ?_, ?_⟩
  · linarith
  let J : ℤ → ℝ → ℝ → ℝ → ℝ := fun Δ κ _ _ =>
    if |κ| ≤ K * |(Δ : ℝ)| then 2 / |(Δ : ℝ)| else Real.exp ((2 * |(Δ : ℝ)| + |κ|) / 16) / 16
  refine ⟨J, ?_⟩
  intro Δ κ lamL lamR hΔ hlamL hlamR
  have hΔ_pos : 0 < |(Δ : ℝ)| := by
    have : (Δ : ℝ) ≠ 0 := by exact_mod_cast hΔ
    exact abs_pos.mpr this
  have hJ_nonneg : 0 ≤ J Δ κ lamL lamR := by
    dsimp [J]
    split_ifs
    · exact div_nonneg (by norm_num) hΔ_pos.le
    · exact div_nonneg (Real.exp_pos _).le (by norm_num)
  have hJ_ratio : |κ| ≤ K * |(Δ : ℝ)| → J Δ κ lamL lamR ≤ 2 / |(Δ : ℝ)| := by
    intro hcase
    dsimp [J]
    rw [if_pos hcase]
  refine ⟨hJ_nonneg, hJ_ratio, ?_⟩
  intro θ₁ hθ₁ G hG hGθ
  unfold ResidualKernelBoundOn
  intro upper q R hq hR γ hγ t f M hf_cont hf_bound ht_deriv ht_start w hw_dom hw_reg
  rcases hw_reg with ⟨hw_ball, hw_poly⟩
  let v := residualStartVertex G R Δ
  let ρ := ‖w - v‖
  have hρ_nonneg : 0 ≤ ρ := norm_nonneg _
  have hvad := hG.2.2.2.2.1
  have hρ_lt : ρ < 1 / 16 := by
    have : w ∈ Metric.ball v (1 / 16) := by
      rw [← hvad]
      exact hw_ball
    rw [Metric.mem_ball, dist_eq_norm] at this
    exact this
  have hρ_le16 : ρ ≤ 1 / 16 := hρ_lt.le
  have hM_nonneg : 0 ≤ M := by
    have hv_ball : v ∈ Metric.ball v G.vertexRadius := by
      rw [Metric.mem_ball, dist_self, hvad]
      norm_num
    have hv_dom := startBall_subset_domain G upper q R Δ hv_ball
    have hfb := hf_bound v hv_dom
    have hfn := norm_nonneg (f v)
    have hw_pos : 0 < residualWeight G upper q R lamL lamR v := Real.exp_pos _
    have : 0 ≤ M * residualWeight G upper q R lamL lamR v := hfn.trans hfb
    exact nonneg_of_mul_nonneg_left this hw_pos
  let lamRate := if 0 < Δ then lamL else lamR
  have h2Δ_le_lam : 2 * |(Δ : ℝ)| ≤ lamRate := by
    dsimp [lamRate]
    split_ifs with hpos
    · have hpos_real : 0 < (Δ : ℝ) := by exact_mod_cast hpos
      have : max (Δ : ℝ) 0 = (Δ : ℝ) := max_eq_left hpos_real.le
      have habs : |(Δ : ℝ)| = (Δ : ℝ) := abs_of_pos hpos_real
      linarith [hlamL]
    · have hΔ_neg : Δ < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hΔ
      have hneg_real : (Δ : ℝ) < 0 := by exact_mod_cast hΔ_neg
      have : max (-(Δ : ℝ)) 0 = -(Δ : ℝ) := max_eq_left (by linarith)
      have habs : |(Δ : ℝ)| = -(Δ : ℝ) := abs_of_neg hneg_real
      linarith [hlamR]
  have hlam_nonneg : 0 ≤ lamRate := by linarith [h2Δ_le_lam, hΔ_pos]
  have hweight_w : residualWeight G upper q R lamL lamR w = Real.exp (lamRate * ρ) := by
    unfold residualWeight lamRate
    split_ifs with hpos
    · have hv : v = residualLeftVertex G R := by
        dsimp [v, residualStartVertex]
        rw [if_pos hpos]
      have hw_left : w ∈ Metric.ball (residualLeftVertex G R) G.vertexRadius := by
        rw [← hv]; exact hw_ball
      unfold residualLeftExcess residualRightExcess
      have hnot := not_mem_rightBall_of_mem_leftBall G hG q R hq hR hw_left
      have hball : w ∈ Metric.ball (residualLeftVertex G R) G.vertexRadius ∧
          w ∉ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper := ⟨hw_left, hw_poly⟩
      rw [if_pos hball, if_neg (fun h => hnot h.1)]
      have heq : lamL * ‖w - residualLeftVertex G R‖ + lamR * 0 = lamL * ρ := by
        have : ‖w - residualLeftVertex G R‖ = ρ := by rw [← hv]
        rw [this]
        ring
      rw [heq]
    · have hv : v = residualRightVertex G R := by
        dsimp [v, residualStartVertex]
        rw [if_neg hpos]
      have hw_right : w ∈ Metric.ball (residualRightVertex G R) G.vertexRadius := by
        rw [← hv]; exact hw_ball
      unfold residualLeftExcess residualRightExcess
      have hnot := not_mem_leftBall_of_mem_rightBall G hG q R hq hR hw_right
      have hball : w ∈ Metric.ball (residualRightVertex G R) G.vertexRadius ∧
          w ∉ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper := ⟨hw_right, hw_poly⟩
      rw [if_pos hball, if_neg (fun h => hnot h.1)]
      have heq : lamL * 0 + lamR * ‖w - residualRightVertex G R‖ = lamR * ρ := by
        have : ‖w - residualRightVertex G R‖ = ρ := by rw [← hv]
        rw [this]
        ring
      rw [heq]
  have hζ_ball : ∀ τ ∈ Icc (0 : ℝ) 1, v + (τ : ℂ) * (w - v) ∈ Metric.ball v G.vertexRadius := by
    intro τ hτ
    rw [Metric.mem_ball, dist_eq_norm]
    have hid : v + (τ : ℂ) * (w - v) - v = (τ : ℂ) * (w - v) := by ring
    rw [hid, norm_mul]
    have : ‖(τ : ℂ)‖ = τ := Complex.norm_real τ ▸ (Real.norm_of_nonneg hτ.1)
    rw [this]
    calc τ * ‖w - v‖ ≤ 1 * ‖w - v‖ := mul_le_mul_of_nonneg_right hτ.2 (norm_nonneg _)
      _ = ‖w - v‖ := by ring
      _ < G.vertexRadius := by rw [Metric.mem_ball, dist_eq_norm] at hw_ball; exact hw_ball
  have hseg : ∀ τ ∈ Icc (0 : ℝ) 1, v + (τ : ℂ) * (w - v) ∈ G.domain upper q R := by
    intro τ hτ
    exact startBall_subset_domain G upper q R Δ (hζ_ball τ hτ)
  have hweight_ζ : ∀ τ ∈ Icc (0 : ℝ) 1,
      residualWeight G upper q R lamL lamR (v + (τ : ℂ) * (w - v)) ≤ Real.exp (lamRate * (τ * ρ)) := by
    intro τ hτ
    unfold residualWeight lamRate
    have hζ := hζ_ball τ hτ
    have hdist_ζ : ‖v + (τ : ℂ) * (w - v) - v‖ = τ * ρ := by
      have hid : v + (τ : ℂ) * (w - v) - v = (τ : ℂ) * (w - v) := by ring
      rw [hid, norm_mul]
      have : ‖(τ : ℂ)‖ = τ := Complex.norm_real τ ▸ (Real.norm_of_nonneg hτ.1)
      rw [this]
    split_ifs with hpos
    · have hv : v = residualLeftVertex G R := by
        dsimp [v, residualStartVertex]
        rw [if_pos hpos]
      have hζ_left : v + (τ : ℂ) * (w - v) ∈ Metric.ball (residualLeftVertex G R) G.vertexRadius := by
        rw [← hv]; exact hζ
      have h0 := residualRightExcess_eq_zero_of_mem_leftBall G hG upper q R hq hR hζ_left
      have hL := residualLeftExcess_le G upper q R (v + (τ : ℂ) * (w - v))
      have hdist_L : ‖v + (τ : ℂ) * (w - v) - residualLeftVertex G R‖ = τ * ρ := by
        rw [← hv]; exact hdist_ζ
      rw [hdist_L] at hL
      rw [h0]
      have hlamL_nonneg : 0 ≤ lamL := by
        have : 0 ≤ max (Δ : ℝ) 0 := le_max_right _ _
        linarith [hlamL]
      have h_exp : lamL * residualLeftExcess G upper q R (v + (τ : ℂ) * (w - v)) + lamR * 0 ≤ lamL * (τ * ρ) := by
        linarith [mul_le_mul_of_nonneg_left hL hlamL_nonneg]
      exact Real.exp_le_exp.mpr h_exp
    · have hv : v = residualRightVertex G R := by
        dsimp [v, residualStartVertex]
        rw [if_neg hpos]
      have hζ_right : v + (τ : ℂ) * (w - v) ∈ Metric.ball (residualRightVertex G R) G.vertexRadius := by
        rw [← hv]; exact hζ
      have h0 := residualLeftExcess_eq_zero_of_mem_rightBall G hG upper q R hq hR hζ_right
      have hR_le := residualRightExcess_le G upper q R (v + (τ : ℂ) * (w - v))
      have hdist_R : ‖v + (τ : ℂ) * (w - v) - residualRightVertex G R‖ = τ * ρ := by
        rw [← hv]; exact hdist_ζ
      rw [hdist_R] at hR_le
      rw [h0]
      have hlamR_nonneg : 0 ≤ lamR := by
        have : 0 ≤ max (-(Δ : ℝ)) 0 := le_max_right _ _
        linarith [hlamR]
      have h_exp : lamL * 0 + lamR * residualRightExcess G upper q R (v + (τ : ℂ) * (w - v)) ≤ lamR * (τ * ρ) := by
        linarith [mul_le_mul_of_nonneg_left hR_le hlamR_nonneg]
      exact Real.exp_le_exp.mpr h_exp
  let Φ : ℂ → ℂ := fun z => (Δ : ℂ) * (z + γ * G.logarithm upper q R z) + (κ : ℂ) * G.logarithm upper q R z
  let H : ℂ → ℂ := fun z => Complex.exp (Φ z) * t z
  have hH : ∀ z ∈ G.domain upper q R, HasDerivAt H (Complex.exp (Φ z) * f z) z := by
    intro z hz
    exact residual_integrating_factor G upper q R hq hR Δ κ γ t f ht_deriv z hz
  have hcont : ContinuousOn (fun z => Complex.exp (Φ z) * f z) (G.domain upper q R) :=
    continuousOn_exp_phi_mul_f G upper q R hq hR Δ κ γ f hf_cont
  have hHv : H v = 0 := by
    dsimp [H]
    rw [ht_start]
    simp
  have hHw_sub : Complex.exp (- Φ w) * (H w - H v) = t w := by
    rw [hHv, sub_zero]
    dsimp [H]
    rw [← mul_assoc, ← Complex.exp_add]
    have : - Φ w + Φ w = 0 := by ring
    rw [this, Complex.exp_zero, one_mul]
  have hq_pos : 0 < q := by
    have : 1 < q := G.threshold_large.trans hq
    linarith
  have hθ₁_pos : 0 < θ₁ := by
    linarith [hK, hθ₁]
  have hnorm_L_inc : ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖G.logarithm upper q R (v + (τ : ℂ) * (w - v)) - G.logarithm upper q R w‖ ≤
        (1 - τ) * ρ / (35 * q) := by
    intro τ hτ
    rw [norm_sub_rev]
    exact log_increment_le G hG upper q R hq hR Δ hw_ball hτ
  have hΦ_diff : ∀ τ ∈ Icc (0 : ℝ) 1,
      (Φ (v + (τ : ℂ) * (w - v)) - Φ w).re ≤
        (1 - τ) * ρ * (|(Δ : ℝ)| + (|(Δ : ℝ)| + |κ|) / (35 * θ₁)) := by
    intro τ hτ
    let ζ := v + (τ : ℂ) * (w - v)
    have hid : Φ ζ - Φ w = (Δ : ℂ) * (ζ - w) +
        (Δ : ℂ) * γ * (G.logarithm upper q R ζ - G.logarithm upper q R w) +
        (κ : ℂ) * (G.logarithm upper q R ζ - G.logarithm upper q R w) := by
      dsimp [Φ, ζ]
      ring
    rw [hid, Complex.add_re, Complex.add_re]
    have h1 : ((Δ : ℂ) * (ζ - w)).re ≤ |(Δ : ℝ)| * (1 - τ) * ρ := by
      have hζw : ‖ζ - w‖ = (1 - τ) * ρ := by
        have hid_zw : ζ - w = ((τ - 1 : ℝ) : ℂ) * (w - v) := by
          dsimp [ζ]
          push_cast
          ring
        rw [hid_zw, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h1τ : 0 ≤ 1 - τ := by linarith [hτ.2]
        have : |τ - 1| = 1 - τ := by
          rw [abs_sub_comm, abs_of_nonneg h1τ]
        rw [this]
      calc ((Δ : ℂ) * (ζ - w)).re ≤ ‖(Δ : ℂ) * (ζ - w)‖ := Complex.re_le_norm _
        _ = ‖(Δ : ℂ)‖ * ‖ζ - w‖ := norm_mul _ _
        _ = |(Δ : ℝ)| * ‖ζ - w‖ := by rw [Complex.norm_intCast]
        _ = |(Δ : ℝ)| * ((1 - τ) * ρ) := by rw [hζw]
        _ = |(Δ : ℝ)| * (1 - τ) * ρ := by ring
    have h2 : ((Δ : ℂ) * γ * (G.logarithm upper q R ζ - G.logarithm upper q R w)).re ≤
        |(Δ : ℝ)| * (1 - τ) * ρ / (35 * θ₁) := by
      have hL := hnorm_L_inc τ hτ
      have hγq : ‖γ‖ / q ≤ 1 / θ₁ := by
        rw [div_le_div_iff₀ hq_pos hθ₁_pos]
        calc ‖γ‖ * θ₁ = θ₁ * ‖γ‖ := mul_comm _ _
          _ ≤ q := hγ
          _ = 1 * q := by ring
      have hγ_div : ‖γ‖ / (35 * q) ≤ 1 / (35 * θ₁) := by
        calc ‖γ‖ / (35 * q) = (‖γ‖ / q) / 35 := by ring
          _ ≤ (1 / θ₁) / 35 := div_le_div_of_nonneg_right hγq (by norm_num)
          _ = 1 / (35 * θ₁) := by ring
      have hnonneg : 0 ≤ |(Δ : ℝ)| * (1 - τ) * ρ :=
        mul_nonneg (mul_nonneg (abs_nonneg _) (by linarith [hτ.2])) hρ_nonneg
      calc ((Δ : ℂ) * γ * (G.logarithm upper q R ζ - G.logarithm upper q R w)).re
        _ ≤ ‖(Δ : ℂ) * γ * (G.logarithm upper q R ζ - G.logarithm upper q R w)‖ := Complex.re_le_norm _
        _ = ‖(Δ : ℂ)‖ * ‖γ‖ * ‖G.logarithm upper q R ζ - G.logarithm upper q R w‖ := by
          rw [norm_mul, norm_mul]
        _ = |(Δ : ℝ)| * ‖γ‖ * ‖G.logarithm upper q R ζ - G.logarithm upper q R w‖ := by rw [Complex.norm_intCast]
        _ ≤ |(Δ : ℝ)| * ‖γ‖ * ((1 - τ) * ρ / (35 * q)) := by
          have hnonneg_Δγ : 0 ≤ |(Δ : ℝ)| * ‖γ‖ := mul_nonneg (abs_nonneg _) (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left hL hnonneg_Δγ
        _ = (|(Δ : ℝ)| * (1 - τ) * ρ) * (‖γ‖ / (35 * q)) := by ring
        _ ≤ (|(Δ : ℝ)| * (1 - τ) * ρ) * (1 / (35 * θ₁)) :=
          mul_le_mul_of_nonneg_left hγ_div hnonneg
        _ = |(Δ : ℝ)| * (1 - τ) * ρ / (35 * θ₁) := by ring
    have h3 : ((κ : ℂ) * (G.logarithm upper q R ζ - G.logarithm upper q R w)).re ≤
        |κ| * (1 - τ) * ρ / (35 * θ₁) := by
      have hL := hnorm_L_inc τ hτ
      have hq_ge : 35 * θ₁ ≤ 35 * q := by linarith [hGθ.trans hq.le]
      have hpos35 : 0 < 35 * θ₁ := by linarith
      have hinv : 1 / (35 * q) ≤ 1 / (35 * θ₁) := one_div_le_one_div_of_le hpos35 hq_ge
      have hnonneg : 0 ≤ |κ| * (1 - τ) * ρ :=
        mul_nonneg (mul_nonneg (abs_nonneg _) (by linarith [hτ.2])) hρ_nonneg
      calc ((κ : ℂ) * (G.logarithm upper q R ζ - G.logarithm upper q R w)).re
        _ ≤ ‖(κ : ℂ) * (G.logarithm upper q R ζ - G.logarithm upper q R w)‖ := Complex.re_le_norm _
        _ = ‖(κ : ℂ)‖ * ‖G.logarithm upper q R ζ - G.logarithm upper q R w‖ := norm_mul _ _
        _ = |κ| * ‖G.logarithm upper q R ζ - G.logarithm upper q R w‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs]
        _ ≤ |κ| * ((1 - τ) * ρ / (35 * q)) := mul_le_mul_of_nonneg_left hL (abs_nonneg _)
        _ = (|κ| * (1 - τ) * ρ) * (1 / (35 * q)) := by ring
        _ ≤ (|κ| * (1 - τ) * ρ) * (1 / (35 * θ₁)) :=
          mul_le_mul_of_nonneg_left hinv hnonneg
        _ = |κ| * (1 - τ) * ρ / (35 * θ₁) := by ring
    have heq : (1 - τ) * ρ * (|(Δ : ℝ)| + (|(Δ : ℝ)| + |κ|) / (35 * θ₁)) =
        |(Δ : ℝ)| * (1 - τ) * ρ +
        |(Δ : ℝ)| * (1 - τ) * ρ / (35 * θ₁) +
        |κ| * (1 - τ) * ρ / (35 * θ₁) := by ring
    rw [heq]
    linarith
  by_cases hcase : |κ| ≤ K * |(Δ : ℝ)|
  · have hθ₁_ge : 70 * (1 + K) ≤ 35 * θ₁ := by
      calc 70 * (1 + K) ≤ 35 * (70 * (1 + K) + 2) := by nlinarith [hK]
        _ ≤ 35 * θ₁ := by nlinarith [hθ₁]
    have hfrac : (|(Δ : ℝ)| + |κ|) / (35 * θ₁) ≤ (1 / 2) * |(Δ : ℝ)| := by
      have : |(Δ : ℝ)| + |κ| ≤ (1 + K) * |(Δ : ℝ)| := by linarith [hcase]
      have hpos35 : 0 < 35 * θ₁ := by linarith
      calc (|(Δ : ℝ)| + |κ|) / (35 * θ₁) ≤ ((1 + K) * |(Δ : ℝ)|) / (35 * θ₁) :=
          div_le_div_of_nonneg_right this hpos35.le
        _ = ((1 + K) / (35 * θ₁)) * |(Δ : ℝ)| := by ring
        _ ≤ (1 / 70) * |(Δ : ℝ)| := by
          have : (1 + K) / (35 * θ₁) ≤ 1 / 70 := by
            rw [div_le_iff₀ hpos35]
            linarith [hθ₁_ge]
          exact mul_le_mul_of_nonneg_right this hΔ_pos.le
        _ ≤ (1 / 2) * |(Δ : ℝ)| := by linarith [hΔ_pos]
    have hΦ_ratio : ∀ τ ∈ Icc (0 : ℝ) 1,
        (Φ (v + (τ : ℂ) * (w - v)) - Φ w).re ≤ (3 / 2) * |(Δ : ℝ)| * (1 - τ) * ρ := by
      intro τ hτ
      have h := hΦ_diff τ hτ
      have h1τ : 0 ≤ (1 - τ) * ρ := by
        have : 0 ≤ 1 - τ := by linarith [hτ.2]
        nlinarith
      calc (Φ (v + (τ : ℂ) * (w - v)) - Φ w).re
        _ ≤ (1 - τ) * ρ * (|(Δ : ℝ)| + (|(Δ : ℝ)| + |κ|) / (35 * θ₁)) := h
        _ ≤ (1 - τ) * ρ * (|(Δ : ℝ)| + (1 / 2) * |(Δ : ℝ)|) :=
          mul_le_mul_of_nonneg_left (by linarith) h1τ
        _ = (3 / 2) * |(Δ : ℝ)| * (1 - τ) * ρ := by ring
    let a := (1 / 2) * |(Δ : ℝ)|
    have ha_pos : 0 < a := by
      dsimp [a]
      linarith [hΔ_pos]
    let g : ℝ → ℝ := fun τ => M * Real.exp (lamRate * ρ) * Real.exp (a * ρ * (τ - 1))
    have hg_cont : ContinuousOn g (Icc 0 1) := by
      apply Continuous.continuousOn
      dsimp [g]
      fun_prop
    have hg : ∀ τ ∈ Icc (0 : ℝ) 1,
        ‖Complex.exp (Φ (v + (τ : ℂ) * (w - v)) - Φ w)‖ * ‖f (v + (τ : ℂ) * (w - v))‖ ≤ g τ := by
      intro τ hτ
      rw [Complex.norm_exp]
      have hfb := hf_bound (v + (τ : ℂ) * (w - v)) (hseg τ hτ)
      have hwζ := hweight_ζ τ hτ
      have hf_le : ‖f (v + (τ : ℂ) * (w - v))‖ ≤ M * Real.exp (lamRate * (τ * ρ)) :=
        hfb.trans (mul_le_mul_of_nonneg_left hwζ hM_nonneg)
      have hmul : Real.exp (Φ (v + (τ : ℂ) * (w - v)) - Φ w).re * ‖f (v + (τ : ℂ) * (w - v))‖ ≤
          Real.exp (Φ (v + (τ : ℂ) * (w - v)) - Φ w).re * (M * Real.exp (lamRate * (τ * ρ))) :=
        mul_le_mul_of_nonneg_left hf_le (Real.exp_pos _).le
      have h_exp_sum : (Φ (v + (τ : ℂ) * (w - v)) - Φ w).re + lamRate * (τ * ρ) ≤
          lamRate * ρ + a * ρ * (τ - 1) := by
        have hΦ := hΦ_ratio τ hτ
        have h1τ : 0 ≤ (1 - τ) * ρ := by
          have : 0 ≤ 1 - τ := by linarith [hτ.2]
          nlinarith
        have hlam_sub : 0 ≤ (1 - τ) * ρ * (lamRate - 2 * |(Δ : ℝ)|) := by
          have : 0 ≤ lamRate - 2 * |(Δ : ℝ)| := by linarith [h2Δ_le_lam]
          nlinarith
        have heq_ring : lamRate * ρ + a * ρ * (τ - 1) - ((3 / 2) * |(Δ : ℝ)| * (1 - τ) * ρ + lamRate * (τ * ρ)) =
            (1 - τ) * ρ * (lamRate - 2 * |(Δ : ℝ)|) := by
          dsimp [a]
          ring
        linarith
      calc Real.exp (Φ (v + (τ : ℂ) * (w - v)) - Φ w).re * ‖f (v + (τ : ℂ) * (w - v))‖
        _ ≤ Real.exp (Φ (v + (τ : ℂ) * (w - v)) - Φ w).re * (M * Real.exp (lamRate * (τ * ρ))) := hmul
        _ = M * Real.exp ((Φ (v + (τ : ℂ) * (w - v)) - Φ w).re + lamRate * (τ * ρ)) := by
          have : Real.exp (Φ (v + (τ : ℂ) * (w - v)) - Φ w).re * (M * Real.exp (lamRate * (τ * ρ))) =
              M * (Real.exp (Φ (v + (τ : ℂ) * (w - v)) - Φ w).re * Real.exp (lamRate * (τ * ρ))) := by ring
          rw [this, ← Real.exp_add]
        _ ≤ M * Real.exp (lamRate * ρ + a * ρ * (τ - 1)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h_exp_sum) hM_nonneg
        _ = g τ := by
          dsimp [g]
          rw [Real.exp_add]
          ring
    have hleg := residual_leg_integral hH hcont hseg (Φ w) hg_cont hg
    rw [hHw_sub] at hleg
    have hint_eval : (∫ τ in (0 : ℝ)..1, g τ) =
        M * Real.exp (lamRate * ρ) * ∫ τ in (0 : ℝ)..1, Real.exp (a * ρ * (τ - 1)) := by
      dsimp [g]
      exact intervalIntegral.integral_const_mul (M * Real.exp (lamRate * ρ)) _
    rw [hint_eval] at hleg
    have h_assoc : ‖w - v‖ * (M * Real.exp (lamRate * ρ) * ∫ τ in (0 : ℝ)..1, Real.exp (a * ρ * (τ - 1))) =
        M * Real.exp (lamRate * ρ) * (ρ * ∫ τ in (0 : ℝ)..1, Real.exp (a * ρ * (τ - 1))) := by
      dsimp [ρ]
      ring
    rw [h_assoc] at hleg
    have hratio := leg_integral_ratio_bound a ha_pos ρ hρ_nonneg
    have hMexp_nonneg : 0 ≤ M * Real.exp (lamRate * ρ) := mul_nonneg hM_nonneg (Real.exp_pos _).le
    have hleg_final : ‖t w‖ ≤ M * Real.exp (lamRate * ρ) * (1 / a) :=
      hleg.trans (mul_le_mul_of_nonneg_left hratio hMexp_nonneg)
    have ha_inv : (1 / a : ℝ) = 2 / |(Δ : ℝ)| := by
      dsimp [a]
      ring
    rw [ha_inv] at hleg_final
    have hJ_eq : J Δ κ lamL lamR = 2 / |(Δ : ℝ)| := by
      dsimp [J]
      rw [if_pos hcase]
    rw [← hJ_eq, ← hweight_w] at hleg_final
    calc ‖t w‖ ≤ M * residualWeight G upper q R lamL lamR w * J Δ κ lamL lamR := hleg_final
      _ = J Δ κ lamL lamR * M * residualWeight G upper q R lamL lamR w := by ring
  · let C := Real.exp ((2 * |(Δ : ℝ)| + |κ|) / 16)
    have hC_nonneg : 0 ≤ C := (Real.exp_pos _).le
    let g : ℝ → ℝ := fun _ => M * Real.exp (lamRate * ρ) * C
    have hg_cont : ContinuousOn g (Icc 0 1) := continuousOn_const
    have hΦ_gen : ∀ τ ∈ Icc (0 : ℝ) 1,
        (Φ (v + (τ : ℂ) * (w - v)) - Φ w).re ≤ (2 * |(Δ : ℝ)| + |κ|) / 16 := by
      intro τ hτ
      have h := hΦ_diff τ hτ
      have hpos35 : 0 < 35 * θ₁ := by linarith
      have hθ₁_ge1 : 1 ≤ 35 * θ₁ := by linarith
      have h1 : (|(Δ : ℝ)| + |κ|) / (35 * θ₁) ≤ |(Δ : ℝ)| + |κ| := by
        exact div_le_self (by linarith [hΔ_pos, abs_nonneg κ]) hθ₁_ge1
      have h2 : |(Δ : ℝ)| + (|(Δ : ℝ)| + |κ|) / (35 * θ₁) ≤ 2 * |(Δ : ℝ)| + |κ| := by linarith
      have h1τ : (1 - τ) * ρ ≤ 1 / 16 := by
        calc (1 - τ) * ρ ≤ 1 * ρ := mul_le_mul_of_nonneg_right (by linarith [hτ.1]) hρ_nonneg
          _ = ρ := by ring
          _ ≤ 1 / 16 := hρ_le16
      have hsum_nonneg : 0 ≤ |(Δ : ℝ)| + (|(Δ : ℝ)| + |κ|) / (35 * θ₁) := by
        have : 0 ≤ |(Δ : ℝ)| + |κ| := by linarith [hΔ_pos, abs_nonneg κ]
        have : 0 ≤ (|(Δ : ℝ)| + |κ|) / (35 * θ₁) := div_nonneg this hpos35.le
        linarith [hΔ_pos]
      calc (Φ (v + (τ : ℂ) * (w - v)) - Φ w).re
        _ ≤ (1 - τ) * ρ * (|(Δ : ℝ)| + (|(Δ : ℝ)| + |κ|) / (35 * θ₁)) := h
        _ ≤ (1 / 16) * (|(Δ : ℝ)| + (|(Δ : ℝ)| + |κ|) / (35 * θ₁)) :=
          mul_le_mul_of_nonneg_right h1τ hsum_nonneg
        _ ≤ (1 / 16) * (2 * |(Δ : ℝ)| + |κ|) :=
          mul_le_mul_of_nonneg_left h2 (by norm_num)
        _ = (2 * |(Δ : ℝ)| + |κ|) / 16 := by ring
    have hg : ∀ τ ∈ Icc (0 : ℝ) 1,
        ‖Complex.exp (Φ (v + (τ : ℂ) * (w - v)) - Φ w)‖ * ‖f (v + (τ : ℂ) * (w - v))‖ ≤ g τ := by
      intro τ hτ
      rw [Complex.norm_exp]
      have hfb := hf_bound (v + (τ : ℂ) * (w - v)) (hseg τ hτ)
      have hwζ := hweight_ζ τ hτ
      have hf_le : ‖f (v + (τ : ℂ) * (w - v))‖ ≤ M * Real.exp (lamRate * (τ * ρ)) :=
        hfb.trans (mul_le_mul_of_nonneg_left hwζ hM_nonneg)
      have hmul : Real.exp (Φ (v + (τ : ℂ) * (w - v)) - Φ w).re * ‖f (v + (τ : ℂ) * (w - v))‖ ≤
          Real.exp (Φ (v + (τ : ℂ) * (w - v)) - Φ w).re * (M * Real.exp (lamRate * (τ * ρ))) :=
        mul_le_mul_of_nonneg_left hf_le (Real.exp_pos _).le
      have hlam_decay : lamRate * (τ * ρ) ≤ lamRate * ρ := by
        have : τ * ρ ≤ 1 * ρ := mul_le_mul_of_nonneg_right hτ.2 hρ_nonneg
        rw [one_mul] at this
        exact mul_le_mul_of_nonneg_left this hlam_nonneg
      have hΦ := hΦ_gen τ hτ
      have h_exp_sum : (Φ (v + (τ : ℂ) * (w - v)) - Φ w).re + lamRate * (τ * ρ) ≤
          (2 * |(Δ : ℝ)| + |κ|) / 16 + lamRate * ρ := by linarith
      calc Real.exp (Φ (v + (τ : ℂ) * (w - v)) - Φ w).re * ‖f (v + (τ : ℂ) * (w - v))‖
        _ ≤ Real.exp (Φ (v + (τ : ℂ) * (w - v)) - Φ w).re * (M * Real.exp (lamRate * (τ * ρ))) := hmul
        _ = M * Real.exp ((Φ (v + (τ : ℂ) * (w - v)) - Φ w).re + lamRate * (τ * ρ)) := by
          have : Real.exp (Φ (v + (τ : ℂ) * (w - v)) - Φ w).re * (M * Real.exp (lamRate * (τ * ρ))) =
              M * (Real.exp (Φ (v + (τ : ℂ) * (w - v)) - Φ w).re * Real.exp (lamRate * (τ * ρ))) := by ring
          rw [this, ← Real.exp_add]
        _ ≤ M * Real.exp ((2 * |(Δ : ℝ)| + |κ|) / 16 + lamRate * ρ) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h_exp_sum) hM_nonneg
        _ = g τ := by
          dsimp [g, C]
          rw [Real.exp_add]
          ring
    have hleg := residual_leg_integral hH hcont hseg (Φ w) hg_cont hg
    rw [hHw_sub] at hleg
    have hint_eval : (∫ τ in (0 : ℝ)..1, g τ) = M * Real.exp (lamRate * ρ) * C := by
      dsimp [g]
      simp
    rw [hint_eval] at hleg
    have h_assoc : ‖w - v‖ * (M * Real.exp (lamRate * ρ) * C) =
        M * Real.exp (lamRate * ρ) * (ρ * C) := by
      dsimp [ρ]
      ring
    rw [h_assoc] at hleg
    have hρC : ρ * C ≤ C / 16 := by
      calc ρ * C ≤ (1 / 16) * C := mul_le_mul_of_nonneg_right hρ_le16 hC_nonneg
        _ = C / 16 := by ring
    have hMexp_nonneg : 0 ≤ M * Real.exp (lamRate * ρ) := mul_nonneg hM_nonneg (Real.exp_pos _).le
    have hleg_final : ‖t w‖ ≤ M * Real.exp (lamRate * ρ) * (C / 16) :=
      hleg.trans (mul_le_mul_of_nonneg_left hρC hMexp_nonneg)
    have hJ_eq : J Δ κ lamL lamR = C / 16 := by
      dsimp [J, C]
      rw [if_neg hcase]
    rw [← hJ_eq, ← hweight_w] at hleg_final
    calc ‖t w‖ ≤ M * residualWeight G upper q R lamL lamR w * J Δ κ lamL lamR := hleg_final
      _ = J Δ κ lamL lamR * M * residualWeight G upper q R lamL lamR w := by ring

end Hilbert16.AdditiveB
