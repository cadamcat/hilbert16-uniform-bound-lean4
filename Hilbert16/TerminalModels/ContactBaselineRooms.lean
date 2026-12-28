import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.TerminalModels.BoundedActionProfiles
import Hilbert16.TerminalModels.ContactFiniteRooms
/-! # Original larger analytic room admits all sufficiently close contact baselines -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Set Filter Metric
open scoped Topology

/-- All bounded original argument tuples move uniformly little when
returned to a sufficiently close contact baseline. The relative width is
fixed before the argument tuple, including every coefficient-zero stratum. -/
theorem contact_baseline_uniform_closeness {n : ℕ} (r : Fin n → ℝ)
    (M ε : ℝ) (hM : 0 < M) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧
      ∀ (x : ComplexSpace n) (s : ℝ), |s| < η → (∀ j, ‖x j‖ ≤ M) →
        dist (fun j => x j * ((1 + s) ^ (-r j) : ℝ)) x < ε := by
  have hden : 0 < M + 1 := by linarith only [hM]
  have hnear : ∀ᶠ s : ℝ in 𝓝 0, ∀ j : Fin n,
      |(1 + s) ^ (-r j) - 1| < ε / (M + 1) := by
    apply Filter.eventually_all.mpr
    intro j
    have hpow : AnalyticAt ℝ (fun s : ℝ => (1 + s) ^ (-r j)) 0 :=
      analyticAt_positive_rpow (fun s : ℝ => 1 + s) 0 (-r j)
        (analyticAt_const.add analyticAt_id) (by norm_num)
    have hc : ContinuousAt (fun s : ℝ => ‖(1 + s) ^ (-r j) - 1‖) 0 :=
      (hpow.sub (analyticAt_const (v := (1 : ℝ)))).continuousAt.norm
    have heps : ‖(1 + (0 : ℝ)) ^ (-r j) - 1‖ < ε / (M + 1) := by
      simpa using div_pos hε hden
    simpa only [Real.norm_eq_abs] using hc.eventually (gt_mem_nhds heps)
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨min η (1 / 2), lt_min hη (by norm_num), min_le_right _ _, ?_⟩
  intro x s hs hx
  have hs' : s ∈ ball (0 : ℝ) η := by
    simpa only [mem_ball, Real.dist_eq, sub_zero] using hs.trans_le (min_le_left _ _)
  have hfactor := hball hs'
  rw [dist_pi_lt_iff hε]
  intro j
  have hmul : dist (x j * ((1 + s) ^ (-r j) : ℝ)) (x j) =
      ‖x j‖ * |(1 + s) ^ (-r j) - 1| := by
    rw [dist_eq_norm]
    have hsub : x j * (((1 + s) ^ (-r j) : ℝ) : ℂ) - x j =
        x j * ((((1 + s) ^ (-r j) - 1 : ℝ) : ℂ)) := by push_cast; ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [hmul]
  calc
    _ ≤ M * |(1 + s) ^ (-r j) - 1| := mul_le_mul_of_nonneg_right (hx j) (abs_nonneg _)
    _ < M * (ε / (M + 1)) := mul_lt_mul_of_pos_left (hfactor j) hM
    _ < ε := by
      rw [← mul_div_assoc]
      apply (div_lt_iff₀ hden).mpr
      nlinarith only [hε]

/-- The ACTUAL old larger room contains one fixed compact set of all
sufficiently close contact baselines. No selected baseline admission is
assumed separately.
Source: 09-subdivision.tex:115–145,384–401. -/
theorem contact_baselines_in_original_room {n : ℕ} (r : Fin n → ℝ)
    (g : BoundedAnalyticField n) (center : ComplexSpace n) (radius : ℝ)
    (hradius : 0 < radius) (hlarger : ball center (2 * radius) ⊆ g.domain) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧
      IsCompact (closedBall center (3 * radius / 2)) ∧
      closedBall center (3 * radius / 2) ⊆ g.domain ∧
      ∀ (x : ComplexSpace n), x ∈ ball center radius → ∀ s : ℝ, |s| < η →
        (fun j => x j * ((1 + s) ^ (-r j) : ℝ)) ∈ closedBall center (3 * radius / 2) := by
  have hM : 0 < ‖center‖ + radius + 1 := by positivity
  obtain ⟨η, hη, hhalf, hclose⟩ :=
    contact_baseline_uniform_closeness r (‖center‖ + radius + 1) (radius / 2) hM (by positivity)
  refine ⟨η, hη, hhalf, isCompact_closedBall _ _, ?_, ?_⟩
  · intro x hx
    apply hlarger
    exact lt_of_le_of_lt (mem_closedBall.mp hx) (by linarith only [hradius])
  · intro x hx s hs
    have hxnorm : ‖x‖ < ‖center‖ + radius := by
      have h := norm_lt_of_mem_ball hx
      linarith only [h]
    have hcoord : ∀ j, ‖x j‖ ≤ ‖center‖ + radius + 1 := by
      intro j
      exact (norm_le_pi_norm x j).trans (by linarith only [hxnorm])
    have hxDist : dist x center < radius := mem_ball.mp hx
    have hdist := hclose x s hs hcoord
    have htotal := dist_triangle (fun j => x j * ((1 + s) ^ (-r j) : ℝ)) x center
    change dist (fun j => x j * ((1 + s) ^ (-r j) : ℝ)) center ≤ 3 * radius / 2
    exact le_of_lt (lt_of_le_of_lt htotal (by linarith only [hdist, hxDist]))

#print axioms contact_baseline_uniform_closeness
#print axioms contact_baselines_in_original_room

end Hilbert16.TerminalModels
