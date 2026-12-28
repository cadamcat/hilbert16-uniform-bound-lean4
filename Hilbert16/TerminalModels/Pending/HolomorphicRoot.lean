import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Hilbert16.Blueprint.Controls
/-! # A holomorphic simple root on a ball of explicit radius -/

noncomputable section

namespace Hilbert16.TerminalModels

open scoped Topology Classical
open Metric
open Hilbert16.Blueprint (ComplexSpace)

private lemma clm_eq_smulRight (L : ℂ →L[ℂ] ℂ) :
    L = ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (L 1) := by
  ext
  simp [ContinuousLinearMap.smulRight_apply]

private lemma clm_invertible (a : ℂ) (ha : a ≠ 0) :
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) a).IsInvertible := by
  let e : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 a ha)
  have he : (e : ℂ →L[ℂ] ℂ) = ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) a := by
    ext
    simp [e]
  exact ⟨e, he.symm⟩

private lemma fderiv_inr_eq {m : ℕ} (f : ComplexSpace m × ℂ → ℂ) (p : ComplexSpace m × ℂ)
    (hf : DifferentiableAt ℂ f p) :
    (fderiv ℂ f p ∘SL ContinuousLinearMap.inr ℂ (ComplexSpace m) ℂ) =
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (deriv (fun z => f (p.1, z)) p.2) := by
  have h_inr : HasFDerivAt (fun z : ℂ => (p.1, z)) (ContinuousLinearMap.inr ℂ (ComplexSpace m) ℂ) p.2 := by
    have : (fun z : ℂ => (p.1, z)) = (fun _ : ℂ => (p.1, (0 : ℂ))) + (ContinuousLinearMap.inr ℂ (ComplexSpace m) ℂ) := by
      ext <;> simp
    rw [this]
    have h1 : HasFDerivAt (fun _ : ℂ => (p.1, (0 : ℂ))) (0 : ℂ →L[ℂ] (ComplexSpace m × ℂ)) p.2 := hasFDerivAt_const _ _
    have h2 : HasFDerivAt (ContinuousLinearMap.inr ℂ (ComplexSpace m) ℂ) (ContinuousLinearMap.inr ℂ (ComplexSpace m) ℂ) p.2 :=
      (ContinuousLinearMap.inr ℂ (ComplexSpace m) ℂ).hasFDerivAt
    simpa using h1.add h2
  have h_comp : HasFDerivAt (fun z : ℂ => f (p.1, z))
      (fderiv ℂ f p ∘SL ContinuousLinearMap.inr ℂ (ComplexSpace m) ℂ) p.2 :=
    hf.hasFDerivAt.comp p.2 h_inr
  have h_deriv : deriv (fun z => f (p.1, z)) p.2 = (fderiv ℂ f p ∘SL ContinuousLinearMap.inr ℂ (ComplexSpace m) ℂ) 1 :=
    h_comp.hasDerivAt.deriv
  rw [h_deriv]
  exact clm_eq_smulRight _

private def newtonSeq (T : ℂ → ℂ) (z₀ : ℂ) : ℕ → ℂ
  | 0 => z₀
  | n + 1 => T (newtonSeq T z₀ n)

@[simp] private lemma newtonSeq_zero (T : ℂ → ℂ) (z₀ : ℂ) : newtonSeq T z₀ 0 = z₀ := rfl
@[simp] private lemma newtonSeq_succ (T : ℂ → ℂ) (z₀ : ℂ) (n : ℕ) :
    newtonSeq T z₀ (n + 1) = T (newtonSeq T z₀ n) := rfl

private lemma newtonSeq_mem {δ : ℝ} (hδ : 0 ≤ δ) {z₀ : ℂ} {T : ℂ → ℂ}
    (hT_ball : ∀ z ∈ closedBall z₀ δ, ‖T z - z₀‖ ≤ (3 / 4) * δ) :
    ∀ n : ℕ, newtonSeq T z₀ (n + 1) ∈ closedBall z₀ ((3 / 4) * δ) := by
  intro n
  induction n with
  | zero =>
    rw [newtonSeq_succ, newtonSeq_zero, mem_closedBall_iff_norm]
    apply hT_ball
    rw [mem_closedBall, dist_self]
    exact hδ
  | succ n ih =>
    rw [newtonSeq_succ, mem_closedBall_iff_norm]
    apply hT_ball
    have : (3 / 4) * δ ≤ δ := by linarith
    exact closedBall_subset_closedBall this ih

private lemma newtonSeq_dist {δ : ℝ} (hδ : 0 ≤ δ) {z₀ : ℂ} {T : ℂ → ℂ}
    (hT_ball : ∀ z ∈ closedBall z₀ δ, ‖T z - z₀‖ ≤ (3 / 4) * δ)
    (hT_lip : ∀ z ∈ closedBall z₀ δ, ∀ w ∈ closedBall z₀ δ, ‖T z - T w‖ ≤ (1 / 2) * ‖z - w‖) :
    ∀ n : ℕ, dist (newtonSeq T z₀ (n + 1)) (newtonSeq T z₀ n) ≤
      dist (newtonSeq T z₀ 1) (newtonSeq T z₀ 0) * (1 / 2) ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : newtonSeq T z₀ (n + 1) ∈ closedBall z₀ δ := by
      have : (3 / 4) * δ ≤ δ := by linarith
      exact closedBall_subset_closedBall this (newtonSeq_mem hδ hT_ball n)
    have h0 : newtonSeq T z₀ n ∈ closedBall z₀ δ := by
      cases n with
      | zero =>
        rw [newtonSeq_zero, mem_closedBall, dist_self]
        exact hδ
      | succ k =>
        have : (3 / 4) * δ ≤ δ := by linarith
        exact closedBall_subset_closedBall this (newtonSeq_mem hδ hT_ball k)
    have h_step := hT_lip (newtonSeq T z₀ (n + 1)) h1 (newtonSeq T z₀ n) h0
    rw [← dist_eq_norm, ← dist_eq_norm] at h_step
    rw [newtonSeq_succ, newtonSeq_succ]
    calc dist (T (newtonSeq T z₀ (n + 1))) (T (newtonSeq T z₀ n))
      _ ≤ (1 / 2) * dist (newtonSeq T z₀ (n + 1)) (newtonSeq T z₀ n) := h_step
      _ ≤ (1 / 2) * (dist (newtonSeq T z₀ 1) (newtonSeq T z₀ 0) * (1 / 2) ^ n) := by gcongr
      _ = dist (newtonSeq T z₀ 1) (newtonSeq T z₀ 0) * (1 / 2) ^ (n + 1) := by ring

private lemma contraction_fixed_point {δ : ℝ} (hδ : 0 < δ) {z₀ : ℂ} {T : ℂ → ℂ}
    (hT_ball : ∀ z ∈ closedBall z₀ δ, ‖T z - z₀‖ ≤ (3 / 4) * δ)
    (hT_lip : ∀ z ∈ closedBall z₀ δ, ∀ w ∈ closedBall z₀ δ, ‖T z - T w‖ ≤ (1 / 2) * ‖z - w‖) :
    ∃! z ∈ ball z₀ δ, T z = z := by
  have hcauchy : CauchySeq (newtonSeq T z₀) := by
    refine cauchySeq_of_le_geometric (1 / 2) (dist (newtonSeq T z₀ 1) (newtonSeq T z₀ 0))
      (by norm_num) (fun n => ?_)
    rw [dist_comm]
    exact newtonSeq_dist hδ.le hT_ball hT_lip n
  rcases cauchySeq_tendsto_of_complete hcauchy with ⟨z_star, htendsto⟩
  have hz_star_mem : z_star ∈ closedBall z₀ ((3 / 4) * δ) := by
    apply isClosed_closedBall.mem_of_tendsto htendsto
    filter_upwards [Filter.Ici_mem_atTop 1] with n hn
    rcases Nat.exists_eq_succ_of_ne_zero (ne_of_gt hn) with ⟨k, rfl⟩
    exact newtonSeq_mem hδ.le hT_ball k
  have hz_star_ball : z_star ∈ ball z₀ δ := by
    rw [mem_closedBall] at hz_star_mem
    rw [mem_ball]
    linarith
  have h_tendsto_T : Filter.Tendsto (fun n => newtonSeq T z₀ (n + 1)) Filter.atTop (𝓝 (T z_star)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have h_lim : Filter.Tendsto (fun n => (1 / 2 : ℝ) * dist (newtonSeq T z₀ n) z_star) Filter.atTop (𝓝 0) := by
      have : Filter.Tendsto (fun n => dist (newtonSeq T z₀ n) z_star) Filter.atTop (𝓝 0) := by
        rw [← tendsto_iff_dist_tendsto_zero]
        exact htendsto
      have hmul := Filter.Tendsto.const_mul (1 / 2 : ℝ) this
      have : (1 / 2 : ℝ) * 0 = 0 := by ring
      rwa [this] at hmul
    have h_le : ∀ᶠ n in Filter.atTop, dist (newtonSeq T z₀ (n + 1)) (T z_star) ≤ (1 / 2) * dist (newtonSeq T z₀ n) z_star := by
      filter_upwards [Filter.Ici_mem_atTop 1] with n hn
      rcases Nat.exists_eq_succ_of_ne_zero (ne_of_gt hn) with ⟨k, rfl⟩
      have h1 : newtonSeq T z₀ (k + 1) ∈ closedBall z₀ δ := by
        have : (3 / 4) * δ ≤ δ := by linarith
        exact closedBall_subset_closedBall this (newtonSeq_mem hδ.le hT_ball k)
      have h2 : z_star ∈ closedBall z₀ δ := by
        have : (3 / 4) * δ ≤ δ := by linarith
        exact closedBall_subset_closedBall this hz_star_mem
      have h_step := hT_lip (newtonSeq T z₀ (k + 1)) h1 z_star h2
      rw [← dist_eq_norm, ← dist_eq_norm] at h_step
      rw [newtonSeq_succ]
      exact h_step
    have h_nonneg : ∀ᶠ n in Filter.atTop, (0 : ℝ) ≤ dist (newtonSeq T z₀ (n + 1)) (T z_star) := by
      filter_upwards with n using dist_nonneg
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_lim h_nonneg h_le
  have h_tendsto_shift : Filter.Tendsto (fun n => newtonSeq T z₀ (n + 1)) Filter.atTop (𝓝 z_star) :=
    htendsto.comp (Filter.tendsto_add_atTop_nat 1)
  have h_fix : T z_star = z_star := tendsto_nhds_unique h_tendsto_T h_tendsto_shift
  refine ⟨z_star, ⟨hz_star_ball, h_fix⟩, fun w hw => ?_⟩
  rcases hw with ⟨hw_ball, hw_fix⟩
  have hw_closed : w ∈ closedBall z₀ δ := ball_subset_closedBall hw_ball
  have hz_closed : z_star ∈ closedBall z₀ δ := ball_subset_closedBall hz_star_ball
  have h_dist := hT_lip w hw_closed z_star hz_closed
  rw [hw_fix, h_fix] at h_dist
  have : ‖w - z_star‖ = 0 := by
    have : 0 ≤ ‖w - z_star‖ := norm_nonneg _
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp this)

private lemma cauchy_deriv_bound {f : ℂ → ℂ} {z₀ : ℂ} {r B : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (ball z₀ r)) (hB : ∀ z ∈ ball z₀ r, ‖f z‖ ≤ B) :
    ∀ z ∈ closedBall z₀ (r / 2), ‖deriv f z‖ ≤ 4 * B / r := by
  intro z hz
  have hr4 : 0 < r / 4 := by linarith
  have hsub : closure (ball z (r / 4)) ⊆ ball z₀ r := by
    rw [closure_ball _ hr4.ne']
    intro w hw
    rw [mem_closedBall] at hw hz
    rw [mem_ball]
    calc dist w z₀ ≤ dist w z + dist z z₀ := dist_triangle _ _ _
    _ ≤ r / 4 + r / 2 := add_le_add hw hz
    _ < r := by linarith
  have hdiff : DifferentiableOn ℂ f (ball z₀ r) := fun w hw => (hf w hw).differentiableAt.differentiableWithinAt
  have hd : DiffContOnCl ℂ f (ball z (r / 4)) := (hdiff.mono hsub).diffContOnCl
  have hC : ∀ w ∈ sphere z (r / 4), ‖f w‖ ≤ B := by
    intro w hw
    apply hB
    have : w ∈ closure (ball z (r / 4)) := by
      rw [closure_ball _ hr4.ne']
      exact sphere_subset_closedBall hw
    exact hsub this
  have h_bound := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr4 hd hC
  have hdiv : B / (r / 4) = 4 * B / r := by ring
  rwa [hdiv] at h_bound

private lemma cauchy_deriv2_bound {f : ℂ → ℂ} {z₀ : ℂ} {r B : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (ball z₀ r)) (hB : ∀ z ∈ ball z₀ r, ‖f z‖ ≤ B) :
    ∀ z ∈ closedBall z₀ (r / 4), ‖deriv (deriv f) z‖ ≤ 32 * B / r ^ 2 := by
  have hr2 : 0 < r / 2 := by linarith
  have hf' : AnalyticOnNhd ℂ (deriv f) (ball z₀ (r / 2)) := by
    intro w hw
    have hw' : w ∈ ball z₀ r := by
      rw [mem_ball] at hw ⊢; linarith
    exact (hf w hw').deriv
  have hB' : ∀ z ∈ ball z₀ (r / 2), ‖deriv f z‖ ≤ 4 * B / r := by
    intro z hz
    apply cauchy_deriv_bound hr hf hB
    exact ball_subset_closedBall hz
  have h := cauchy_deriv_bound hr2 hf' hB'
  intro z hz
  have hz' : z ∈ closedBall z₀ (r / 2 / 2) := by
    rw [mem_closedBall] at hz ⊢
    linarith
  have h_bound := h z hz'
  have heq : 4 * (4 * B / r) / (r / 2) = 32 * B / r ^ 2 := by
    have : r ≠ 0 := hr.ne'
    field_simp
    ring
  rwa [heq] at h_bound

private lemma deriv_sub_bound {f : ℂ → ℂ} {z₀ : ℂ} {r B : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (ball z₀ r)) (hB : ∀ z ∈ ball z₀ r, ‖f z‖ ≤ B) :
    ∀ z ∈ closedBall z₀ (r / 4), ∀ w ∈ closedBall z₀ (r / 4),
      ‖deriv f z - deriv f w‖ ≤ (32 * B / r ^ 2) * ‖z - w‖ := by
  intro z hz w hw
  have hdiff : ∀ u ∈ closedBall z₀ (r / 4), DifferentiableAt ℂ (deriv f) u := by
    intro u hu
    have hu' : u ∈ ball z₀ r := by
      rw [mem_closedBall] at hu
      rw [mem_ball]
      linarith
    exact (hf u hu').deriv.differentiableAt
  have hbound : ∀ u ∈ closedBall z₀ (r / 4), ‖deriv (deriv f) u‖ ≤ 32 * B / r ^ 2 :=
    cauchy_deriv2_bound hr hf hB
  exact (convex_closedBall z₀ (r / 4)).norm_image_sub_le_of_norm_deriv_le hdiff hbound hw hz

private lemma line_analytic {m : ℕ} (β₀ v : ComplexSpace m) (z : ℂ) (t₀ : ℂ) :
    AnalyticAt ℂ (fun t : ℂ => (β₀ + t • v, z)) t₀ := by
  have h1 : AnalyticAt ℂ (fun t : ℂ => β₀ + t • v) t₀ := by
    have h_const : AnalyticAt ℂ (fun _ : ℂ => β₀) t₀ := analyticAt_const
    have h_smul : AnalyticAt ℂ (fun t : ℂ => t • v) t₀ := by
      let L : ℂ →L[ℂ] (Fin m → ℂ) := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) v
      have : (fun t : ℂ => t • v) = (fun t => L t) := by
        ext t i
        simp [L]
      rw [this]
      exact L.analyticAt t₀
    exact h_const.add h_smul
  have h2 : AnalyticAt ℂ (fun _ : ℂ => z) t₀ := analyticAt_const
  exact h1.prod h2

private lemma g_bound {m : ℕ} {F : ComplexSpace m → ℂ → ℂ} {β₀ β : ComplexSpace m} {z₀ : ℂ} {r B : ℝ}
    (hr : 0 < r) (hF_an : AnalyticOnNhd ℂ (fun u : ComplexSpace m × ℂ => F u.1 u.2) (ball β₀ r ×ˢ ball z₀ r))
    (hF_bd : ∀ β ∈ ball β₀ r, ∀ z ∈ ball z₀ r, ‖F β z‖ ≤ B)
    (hβ : β ∈ ball β₀ (r / 2)) {z : ℂ} (hz : z ∈ ball z₀ r) :
    ‖F β z - F β₀ z‖ ≤ (4 * B / r) * ‖β - β₀‖ := by
  by_cases hv : β - β₀ = 0
  · have : β = β₀ := sub_eq_zero.mp hv
    subst this
    simp
  · have hnv : 0 < ‖β - β₀‖ := norm_pos_iff.mpr hv
    let R_t := r / ‖β - β₀‖
    have hRt_pos : 0 < R_t := div_pos hr hnv
    have hβ_dist : ‖β - β₀‖ < r / 2 := by
      rw [mem_ball, dist_eq_norm] at hβ
      exact hβ
    have h1_le : 1 ≤ R_t / 2 := by
      dsimp [R_t]
      rw [le_div_iff₀ (by norm_num)]
      rw [le_div_iff₀ hnv]
      linarith
    let g : ℂ → ℂ := fun t => F (β₀ + t • (β - β₀)) z
    have hg_an : AnalyticOnNhd ℂ g (ball 0 R_t) := by
      intro t ht
      rw [mem_ball_zero_iff] at ht
      have ht_ball : β₀ + t • (β - β₀) ∈ ball β₀ r := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
        calc ‖t‖ * ‖β - β₀‖ < R_t * ‖β - β₀‖ := by gcongr
        _ = r := div_mul_cancel₀ r (ne_of_gt hnv)
      have h_pair := line_analytic β₀ (β - β₀) z t
      have h_F_at := hF_an (β₀ + t • (β - β₀), z) ⟨ht_ball, hz⟩
      exact AnalyticAt.comp (g := fun u : ComplexSpace m × ℂ => F u.1 u.2)
        (f := fun t : ℂ => (β₀ + t • (β - β₀), z)) (x := t) h_F_at h_pair
    have hg_bd : ∀ t ∈ ball 0 R_t, ‖g t‖ ≤ B := by
      intro t ht
      rw [mem_ball_zero_iff] at ht
      have ht_ball : β₀ + t • (β - β₀) ∈ ball β₀ r := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
        calc ‖t‖ * ‖β - β₀‖ < R_t * ‖β - β₀‖ := by gcongr
        _ = r := div_mul_cancel₀ r (ne_of_gt hnv)
      exact hF_bd _ ht_ball z hz
    have h_deriv_bound := cauchy_deriv_bound hRt_pos hg_an hg_bd
    have h_mvt : ‖g 1 - g 0‖ ≤ (4 * B / R_t) * ‖(1 : ℂ) - 0‖ := by
      have h0_mem : (0 : ℂ) ∈ closedBall (0 : ℂ) (R_t / 2) := by
        rw [mem_closedBall_zero_iff, norm_zero]
        linarith
      have h1_mem : (1 : ℂ) ∈ closedBall (0 : ℂ) (R_t / 2) := by
        rw [mem_closedBall_zero_iff, norm_one]
        exact h1_le
      have hdiff : ∀ u ∈ closedBall (0 : ℂ) (R_t / 2), DifferentiableAt ℂ g u := by
        intro u hu
        have hu' : u ∈ ball 0 R_t := by
          rw [mem_closedBall_zero_iff] at hu
          rw [mem_ball_zero_iff]
          linarith
        exact (hg_an u hu').differentiableAt
      exact (convex_closedBall 0 (R_t / 2)).norm_image_sub_le_of_norm_deriv_le hdiff h_deriv_bound h0_mem h1_mem
    dsimp [g] at h_mvt
    rw [zero_smul, add_zero, one_smul, sub_zero, norm_one, mul_one] at h_mvt
    rw [add_sub_cancel] at h_mvt
    have heq : 4 * B / R_t = (4 * B / r) * ‖β - β₀‖ := by
      dsimp [R_t]
      rw [div_div_eq_mul_div]
      ring
    rwa [heq] at h_mvt

private lemma deriv_beta_sub_bound {m : ℕ} {F : ComplexSpace m → ℂ → ℂ} {β₀ β : ComplexSpace m} {z₀ : ℂ} {r B : ℝ}
    (hr : 0 < r) (hF_an : AnalyticOnNhd ℂ (fun u : ComplexSpace m × ℂ => F u.1 u.2) (ball β₀ r ×ˢ ball z₀ r))
    (hF_bd : ∀ β ∈ ball β₀ r, ∀ z ∈ ball z₀ r, ‖F β z‖ ≤ B)
    (hβ : β ∈ ball β₀ (r / 2)) :
    ‖deriv (F β) z₀ - deriv (F β₀) z₀‖ ≤ (16 * B / r ^ 2) * ‖β - β₀‖ := by
  have hr2 : 0 < r / 2 := by linarith
  have hF_an_z (b : ComplexSpace m) (hb : b ∈ ball β₀ r) : AnalyticOnNhd ℂ (F b) (ball z₀ r) := by
    intro z hz
    have : AnalyticAt ℂ (fun w : ℂ => (b, w)) z := (analyticAt_const (x := z)).prod analyticAt_id
    have h_at := hF_an (b, z) ⟨hb, hz⟩
    exact AnalyticAt.comp (g := fun u : ComplexSpace m × ℂ => F u.1 u.2) (f := fun w : ℂ => (b, w)) (x := z) h_at this
  have hβ_r : β ∈ ball β₀ r := by
    rw [mem_ball] at hβ ⊢; linarith
  have hβ₀_r : β₀ ∈ ball β₀ r := mem_ball_self hr
  let G : ℂ → ℂ := fun z => F β z - F β₀ z
  have hG_an : AnalyticOnNhd ℂ G (ball z₀ (r / 2)) := by
    intro z hz
    have hz' : z ∈ ball z₀ r := by rw [mem_ball] at hz ⊢; linarith
    exact (hF_an_z β hβ_r z hz').sub (hF_an_z β₀ hβ₀_r z hz')
  have hG_bd : ∀ z ∈ ball z₀ (r / 2), ‖G z‖ ≤ (4 * B / r) * ‖β - β₀‖ := by
    intro z hz
    have hz' : z ∈ ball z₀ r := by rw [mem_ball] at hz ⊢; linarith
    exact g_bound hr hF_an hF_bd hβ hz'
  have hr4 : 0 < (r / 2) / 2 := by linarith
  have hsub : closure (ball z₀ ((r / 2) / 2)) ⊆ ball z₀ (r / 2) := by
    rw [closure_ball _ hr4.ne']
    intro z hz
    rw [mem_closedBall] at hz
    rw [mem_ball]
    linarith
  have hdiff : DifferentiableOn ℂ G (ball z₀ (r / 2)) := fun z hz => (hG_an z hz).differentiableAt.differentiableWithinAt
  have hd : DiffContOnCl ℂ G (ball z₀ ((r / 2) / 2)) := (hdiff.mono hsub).diffContOnCl
  have hC : ∀ z ∈ sphere z₀ ((r / 2) / 2), ‖G z‖ ≤ (4 * B / r) * ‖β - β₀‖ := by
    intro z hz
    apply hG_bd
    rw [mem_sphere] at hz
    rw [mem_ball]
    linarith
  have h_cauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr4 hd hC
  have hG_deriv : deriv G z₀ = deriv (F β) z₀ - deriv (F β₀) z₀ := by
    have h1 : DifferentiableAt ℂ (F β) z₀ := (hF_an_z β hβ_r z₀ (mem_ball_self hr)).differentiableAt
    have h2 : DifferentiableAt ℂ (F β₀) z₀ := (hF_an_z β₀ hβ₀_r z₀ (mem_ball_self hr)).differentiableAt
    exact deriv_sub h1 h2
  rw [hG_deriv] at h_cauchy
  have heq : (4 * B / r * ‖β - β₀‖) / (r / 2 / 2) = (16 * B / r ^ 2) * ‖β - β₀‖ := by
    have : r ≠ 0 := hr.ne'
    field_simp
    ring
  rwa [heq] at h_cauchy

private def delta2 (B r c : ℝ) : ℝ := min (r / 8) (c * r ^ 2 / (128 * B))
private def delta1 (B r c : ℝ) : ℝ := min (r / 8) (c * delta2 B r c * r / (16 * B))

private lemma delta2_pos (B r c : ℝ) (hB : 0 < B) (hr : 0 < r) (hc : 0 < c) : 0 < delta2 B r c := by
  dsimp [delta2]
  refine lt_min (by linarith) ?_
  positivity

private lemma delta1_pos (B r c : ℝ) (hB : 0 < B) (hr : 0 < r) (hc : 0 < c) : 0 < delta1 B r c := by
  dsimp [delta1]
  refine lt_min (by linarith) ?_
  have : 0 < delta2 B r c := delta2_pos B r c hB hr hc
  positivity

private lemma delta2_lt (B r c : ℝ) (hr : 0 < r) : delta2 B r c < r := by
  dsimp [delta2]
  calc min (r / 8) (c * r ^ 2 / (128 * B)) ≤ r / 8 := min_le_left _ _
  _ < r := by linarith

private lemma delta1_lt (B r c : ℝ) (hr : 0 < r) : delta1 B r c < r := by
  dsimp [delta1]
  calc min (r / 8) (c * delta2 B r c * r / (16 * B)) ≤ r / 8 := min_le_left _ _
  _ < r := by linarith

private lemma exists_root_unique_on_ball {B r c : ℝ} (hB : 0 < B) (hr : 0 < r) (hc : 0 < c)
    {m : ℕ} {F : ComplexSpace m → ℂ → ℂ} {β₀ : ComplexSpace m} {z₀ : ℂ}
    (hF_an : AnalyticOnNhd ℂ (fun u : ComplexSpace m × ℂ => F u.1 u.2) (ball β₀ r ×ˢ ball z₀ r))
    (hF_bd : ∀ β ∈ ball β₀ r, ∀ z ∈ ball z₀ r, ‖F β z‖ ≤ B)
    (hF_zero : F β₀ z₀ = 0) (hF_deriv : c ≤ ‖deriv (F β₀) z₀‖)
    {β : ComplexSpace m} (hβ : β ∈ ball β₀ (delta1 B r c)) :
    ∃! z ∈ ball z₀ (delta2 B r c), F β z = 0 := by
  set δ₂ := delta2 B r c
  set δ₁ := delta1 B r c
  have hδ₂_pos : 0 < δ₂ := delta2_pos B r c hB hr hc
  have hδ₁_pos : 0 < δ₁ := delta1_pos B r c hB hr hc
  have hδ₂_le_r8 : δ₂ ≤ r / 8 := min_le_left _ _
  have hδ₁_le_r8 : δ₁ ≤ r / 8 := min_le_left _ _
  have hδ₂_le_bound : δ₂ ≤ c * r ^ 2 / (128 * B) := min_le_right _ _
  have hδ₁_le_bound : δ₁ ≤ c * δ₂ * r / (16 * B) := min_le_right _ _
  have hβ_dist : ‖β - β₀‖ < δ₁ := by
    rw [mem_ball, dist_eq_norm] at hβ
    exact hβ
  have hβ_half : β ∈ ball β₀ (r / 2) := by
    rw [mem_ball, dist_eq_norm]
    calc ‖β - β₀‖ < δ₁ := hβ_dist
    _ ≤ r / 8 := hδ₁_le_r8
    _ < r / 2 := by linarith
  have hβ_r : β ∈ ball β₀ r := by
    rw [mem_ball, dist_eq_norm]
    calc ‖β - β₀‖ < r / 2 := by rw [mem_ball, dist_eq_norm] at hβ_half; exact hβ_half
    _ < r := by linarith
  have hβ₀_r : β₀ ∈ ball β₀ r := mem_ball_self hr
  have hF_an_z (b : ComplexSpace m) (hb : b ∈ ball β₀ r) : AnalyticOnNhd ℂ (F b) (ball z₀ r) := by
    intro z hz
    have : AnalyticAt ℂ (fun w : ℂ => (b, w)) z := (analyticAt_const (x := z)).prod analyticAt_id
    have h_at := hF_an (b, z) ⟨hb, hz⟩
    exact AnalyticAt.comp (g := fun u : ComplexSpace m × ℂ => F u.1 u.2) (f := fun w : ℂ => (b, w)) (x := z) h_at this
  have hF_an_β : AnalyticOnNhd ℂ (F β) (ball z₀ r) := hF_an_z β hβ_r
  have hF_bd_β : ∀ z ∈ ball z₀ r, ‖F β z‖ ≤ B := hF_bd β hβ_r
  set a := deriv (F β₀) z₀
  have ha_norm : c ≤ ‖a‖ := hF_deriv
  have ha_ne : a ≠ 0 := by
    intro h
    rw [h, norm_zero] at ha_norm
    linarith
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha_ne
  let T : ℂ → ℂ := fun z => z - F β z / a
  have hT_iff : ∀ z : ℂ, T z = z ↔ F β z = 0 := by
    intro z
    dsimp [T]
    rw [sub_eq_self, div_eq_zero_iff]
    simp [ha_ne]
  have h_deriv_T : ∀ u ∈ closedBall z₀ δ₂, deriv T u = (a - deriv (F β) u) / a := by
    intro u hu
    have hu_r : u ∈ ball z₀ r := by
      rw [mem_closedBall] at hu
      rw [mem_ball]
      calc dist u z₀ ≤ δ₂ := hu
      _ ≤ r / 8 := hδ₂_le_r8
      _ < r := by linarith
    have h2 : DifferentiableAt ℂ (F β) u := (hF_an_β u hu_r).differentiableAt
    have h3 : DifferentiableAt ℂ (fun z => F β z / a) u := h2.div_const a
    have h4 : deriv T u = 1 - deriv (fun z => F β z / a) u := by
      have : T = id - (fun z => F β z / a) := rfl
      rw [this, deriv_sub differentiableAt_id h3, deriv_id]
    have h5 : 1 - deriv (fun z => F β z / a) u = (a - deriv (F β) u) / a := by
      rw [deriv_div_const]
      have : (1 : ℂ) = a / a := (div_self ha_ne).symm
      rw [this, sub_div]
    rw [h4, h5]
  have h_deriv_bound : ∀ u ∈ closedBall z₀ δ₂, ‖deriv (F β) u - a‖ ≤ (3 / 8) * c := by
    intro u hu
    have hu_r4 : u ∈ closedBall z₀ (r / 4) := by
      rw [mem_closedBall] at hu ⊢
      calc dist u z₀ ≤ δ₂ := hu
      _ ≤ r / 8 := hδ₂_le_r8
      _ ≤ r / 4 := by linarith
    have hz₀_r4 : z₀ ∈ closedBall z₀ (r / 4) := by
      rw [mem_closedBall, dist_self]
      linarith
    have h_u_z₀ := deriv_sub_bound hr hF_an_β hF_bd_β u hu_r4 z₀ hz₀_r4
    rw [mem_closedBall, dist_eq_norm] at hu
    have h_step1 : ‖deriv (F β) u - deriv (F β) z₀‖ ≤ (32 * B / r ^ 2) * δ₂ := by
      calc ‖deriv (F β) u - deriv (F β) z₀‖ ≤ (32 * B / r ^ 2) * ‖u - z₀‖ := h_u_z₀
      _ ≤ (32 * B / r ^ 2) * δ₂ := mul_le_mul_of_nonneg_left hu (by positivity)
    have h_step1_c : (32 * B / r ^ 2) * δ₂ ≤ c / 4 := by
      have h1 : (32 * B / r ^ 2) * δ₂ ≤ (32 * B / r ^ 2) * (c * r ^ 2 / (128 * B)) :=
        mul_le_mul_of_nonneg_left hδ₂_le_bound (by positivity)
      have h2 : (32 * B / r ^ 2) * (c * r ^ 2 / (128 * B)) = c / 4 := by
        have : r ≠ 0 := hr.ne'
        have : B ≠ 0 := hB.ne'
        field_simp
        ring
      exact h1.trans_eq h2
    have h_beta := deriv_beta_sub_bound hr hF_an hF_bd hβ_half
    have h_step2 : ‖deriv (F β) z₀ - a‖ ≤ (16 * B / r ^ 2) * δ₁ := by
      calc ‖deriv (F β) z₀ - a‖ ≤ (16 * B / r ^ 2) * ‖β - β₀‖ := h_beta
      _ ≤ (16 * B / r ^ 2) * δ₁ :=
        mul_le_mul_of_nonneg_left hβ_dist.le (by positivity)
    have h_step2_c : (16 * B / r ^ 2) * δ₁ ≤ c / 8 := by
      have h1 : (16 * B / r ^ 2) * δ₁ ≤ (16 * B / r ^ 2) * (c * δ₂ * r / (16 * B)) :=
        mul_le_mul_of_nonneg_left hδ₁_le_bound (by positivity)
      have h2 : (16 * B / r ^ 2) * (c * δ₂ * r / (16 * B)) = (c / r) * δ₂ := by
        have : r ≠ 0 := hr.ne'
        have : B ≠ 0 := hB.ne'
        field_simp
      have h3 : (c / r) * δ₂ ≤ (c / r) * (r / 8) :=
        mul_le_mul_of_nonneg_left hδ₂_le_r8 (by positivity)
      have h4 : (c / r) * (r / 8) = c / 8 := by
        have : r ≠ 0 := hr.ne'
        field_simp
      exact h1.trans (h2.le.trans (h3.trans_eq h4))
    have h_tri : ‖deriv (F β) u - a‖ ≤ (3 / 8) * c := by
      have heq : deriv (F β) u - a = (deriv (F β) u - deriv (F β) z₀) + (deriv (F β) z₀ - a) := by ring
      rw [heq]
      refine (norm_add_le _ _).trans ?_
      calc ‖deriv (F β) u - deriv (F β) z₀‖ + ‖deriv (F β) z₀ - a‖ ≤ c / 4 + c / 8 :=
        add_le_add (h_step1.trans h_step1_c) (h_step2.trans h_step2_c)
      _ = (3 / 8) * c := by ring
    exact h_tri
  have h_deriv_T_bound : ∀ u ∈ closedBall z₀ δ₂, ‖deriv T u‖ ≤ 1 / 2 := by
    intro u hu
    rw [h_deriv_T u hu, norm_div]
    have h1 : ‖a - deriv (F β) u‖ = ‖deriv (F β) u - a‖ := norm_sub_rev _ _
    rw [h1]
    have h2 := h_deriv_bound u hu
    calc ‖deriv (F β) u - a‖ / ‖a‖ ≤ ((3 / 8) * c) / ‖a‖ := div_le_div_of_nonneg_right h2 (by positivity)
    _ ≤ ((3 / 8) * c) / c := div_le_div_of_nonneg_left (by positivity) hc ha_norm
    _ = 3 / 8 := by
      have : c ≠ 0 := hc.ne'
      field_simp
    _ ≤ 1 / 2 := by linarith
  have hT_lip : ∀ z ∈ closedBall z₀ δ₂, ∀ w ∈ closedBall z₀ δ₂, ‖T z - T w‖ ≤ (1 / 2) * ‖z - w‖ := by
    intro z hz w hw
    have hdiff : ∀ u ∈ closedBall z₀ δ₂, DifferentiableAt ℂ T u := by
      intro u hu
      have hu_r : u ∈ ball z₀ r := by
        rw [mem_closedBall] at hu
        rw [mem_ball]
        calc dist u z₀ ≤ δ₂ := hu
        _ ≤ r / 8 := hδ₂_le_r8
        _ < r := by linarith
      have h1 : DifferentiableAt ℂ id u := differentiableAt_id
      have h2 : DifferentiableAt ℂ (F β) u := (hF_an_β u hu_r).differentiableAt
      exact h1.sub (h2.div_const a)
    exact (convex_closedBall z₀ δ₂).norm_image_sub_le_of_norm_deriv_le hdiff h_deriv_T_bound hw hz
  have hT_ball : ∀ z ∈ closedBall z₀ δ₂, ‖T z - z₀‖ ≤ (3 / 4) * δ₂ := by
    intro z hz
    have hz₀_closed : z₀ ∈ closedBall z₀ δ₂ := by
      rw [mem_closedBall, dist_self]
      exact hδ₂_pos.le
    have h1 := hT_lip z hz z₀ hz₀_closed
    have hz_norm : ‖z - z₀‖ ≤ δ₂ := by
      rw [mem_closedBall, dist_eq_norm] at hz
      exact hz
    have h2 : ‖T z - T z₀‖ ≤ (1 / 2) * δ₂ := by
      calc ‖T z - T z₀‖ ≤ (1 / 2) * ‖z - z₀‖ := h1
      _ ≤ (1 / 2) * δ₂ := mul_le_mul_of_nonneg_left hz_norm (by norm_num)
    have hT_z₀ : T z₀ - z₀ = - F β z₀ / a := by
      dsimp [T]
      ring
    have h_sub_zero : ‖F β z₀ - F β₀ z₀‖ = ‖F β z₀‖ := by
      rw [hF_zero, sub_zero]
    have hz₀_r : z₀ ∈ ball z₀ r := mem_ball_self hr
    have h_gb := g_bound hr hF_an hF_bd hβ_half hz₀_r
    rw [h_sub_zero] at h_gb
    have h3 : ‖T z₀ - z₀‖ ≤ (1 / 4) * δ₂ := by
      rw [hT_z₀, norm_div, norm_neg]
      have h_num : ‖F β z₀‖ ≤ (1 / 4) * c * δ₂ := by
        have h1 : ‖F β z₀‖ ≤ (4 * B / r) * δ₁ :=
          h_gb.trans (mul_le_mul_of_nonneg_left hβ_dist.le (by positivity))
        have h2 : (4 * B / r) * δ₁ ≤ (4 * B / r) * (c * δ₂ * r / (16 * B)) :=
          mul_le_mul_of_nonneg_left hδ₁_le_bound (by positivity)
        have h3 : (4 * B / r) * (c * δ₂ * r / (16 * B)) = (1 / 4) * c * δ₂ := by
          have : r ≠ 0 := hr.ne'
          have : B ≠ 0 := hB.ne'
          field_simp
          ring
        linarith
      calc ‖F β z₀‖ / ‖a‖ ≤ ((1 / 4) * c * δ₂) / ‖a‖ := div_le_div_of_nonneg_right h_num (by positivity)
      _ ≤ ((1 / 4) * c * δ₂) / c := div_le_div_of_nonneg_left (by positivity) hc ha_norm
      _ = (1 / 4) * δ₂ := by
        have : c ≠ 0 := hc.ne'
        field_simp
    have heq : T z - z₀ = (T z - T z₀) + (T z₀ - z₀) := by ring
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    calc ‖T z - T z₀‖ + ‖T z₀ - z₀‖ ≤ (1 / 2) * δ₂ + (1 / 4) * δ₂ := add_le_add h2 h3
    _ = (3 / 4) * δ₂ := by ring
  rcases contraction_fixed_point hδ₂_pos hT_ball hT_lip with ⟨z_star, ⟨hz_star_ball, hz_star_fix⟩, h_unique⟩
  rw [hT_iff] at hz_star_fix
  refine ⟨z_star, ⟨hz_star_ball, hz_star_fix⟩, fun w hw => ?_⟩
  rcases hw with ⟨hw_ball, hw_zero⟩
  rw [← hT_iff] at hw_zero
  exact h_unique w ⟨hw_ball, hw_zero⟩

/- Proof sketch. Take `δ₂ := c * r ^ 2 / (64 * B)` and `δ₁ := c * δ₂ * r / (16 * B)`
(both `< r / 4`, using `c ≤ ‖deriv (F β₀) z₀‖ ≤ 2 B / r`, Cauchy:
`norm_deriv_le_of_forall_mem_sphere_norm_le`). For `‖β - β₀‖ < r/2`, `|z - z₀| < r/2`:
Cauchy gives `‖∂_z F‖ ≤ 2B/r`, `‖∂_z² F‖ ≤ 8B/r²` (apply the one-variable estimate to
`z ↦ ∂_z F β z` on a circle of radius `r/4`), and on the complex line through `β₀, β`,
`‖F β z - F β₀ z‖ ≤ (2B/r) ‖β - β₀‖` and the same for `∂_z F` with `8B/r²`.
With `a := deriv (F β₀) z₀`, the Newton map `T β z := z - F β z / a` maps
`closedBall z₀ δ₂` into itself and is a `1/2`-contraction there for `β ∈ ball β₀ δ₁`;
let `R β` be its fixed point (`ContractingWith.efixedPoint` or Banach). Uniqueness in
`ball z₀ δ₂` follows from the contraction, and `‖deriv (F β) (R β)‖ ≥ c/2` from the
second-derivative bound. Analyticity: at each `β₁ ∈ ball β₀ δ₁` the implicit function
of `HasStrictFDerivAt.implicitFunction` (Mathlib, `ImplicitContDiff`, analytic since `F`
is `ContDiff ℂ ω` there) solves the equation near `β₁` with values near `R β₁`, hence equals
`R` near `β₁` by uniqueness; `ContDiffAt ℂ ω` gives `AnalyticAt`. -/
theorem exists_holomorphic_root (B r c : ℝ) (hB : 0 < B) (hr : 0 < r) (hc : 0 < c) :
    ∃ δ₁ δ₂ : ℝ, 0 < δ₁ ∧ 0 < δ₂ ∧ δ₁ < r ∧ δ₂ < r ∧
      ∀ {m : ℕ} (F : ComplexSpace m → ℂ → ℂ) (β₀ : ComplexSpace m) (z₀ : ℂ),
        AnalyticOnNhd ℂ (fun u : ComplexSpace m × ℂ => F u.1 u.2)
            (ball β₀ r ×ˢ ball z₀ r) →
          (∀ β ∈ ball β₀ r, ∀ z ∈ ball z₀ r, ‖F β z‖ ≤ B) →
          F β₀ z₀ = 0 → c ≤ ‖deriv (F β₀) z₀‖ →
          ∃ R : ComplexSpace m → ℂ, AnalyticOnNhd ℂ R (ball β₀ δ₁) ∧
            ∀ β ∈ ball β₀ δ₁, R β ∈ ball z₀ δ₂ ∧ F β (R β) = 0 ∧
              c / 2 ≤ ‖deriv (F β) (R β)‖ ∧
              ∀ z ∈ ball z₀ δ₂, F β z = 0 → z = R β := by
  use delta1 B r c, delta2 B r c
  refine ⟨delta1_pos B r c hB hr hc, delta2_pos B r c hB hr hc,
    delta1_lt B r c hr, delta2_lt B r c hr, ?_⟩
  intro m F β₀ z₀ hF_an hF_bd hF_zero hF_deriv
  set δ₁ := delta1 B r c
  set δ₂ := delta2 B r c
  have hδ₁_pos : 0 < δ₁ := delta1_pos B r c hB hr hc
  have hδ₂_pos : 0 < δ₂ := delta2_pos B r c hB hr hc
  have hδ₁_lt : δ₁ < r := delta1_lt B r c hr
  have hδ₂_lt : δ₂ < r := delta2_lt B r c hr
  let R : ComplexSpace m → ℂ := fun β =>
    if h : β ∈ ball β₀ δ₁ then (exists_root_unique_on_ball hB hr hc hF_an hF_bd hF_zero hF_deriv h).choose else z₀
  have hR_spec : ∀ β ∈ ball β₀ δ₁,
      R β ∈ ball z₀ δ₂ ∧ F β (R β) = 0 ∧ (∀ z ∈ ball z₀ δ₂, F β z = 0 → z = R β) := by
    intro β hβ
    have h_diff : R β = (exists_root_unique_on_ball hB hr hc hF_an hF_bd hF_zero hF_deriv hβ).choose := by
      dsimp [R]
      simp [hβ]
    rw [h_diff]
    set ex := exists_root_unique_on_ball hB hr hc hF_an hF_bd hF_zero hF_deriv hβ
    have hspec := ex.choose_spec
    refine ⟨hspec.1.1, hspec.1.2, fun z hz hz0 => ?_⟩
    exact hspec.2 z ⟨hz, hz0⟩
  have hR_deriv : ∀ β ∈ ball β₀ δ₁, c / 2 ≤ ‖deriv (F β) (R β)‖ := by
    intro β hβ
    set δ₂ := delta2 B r c
    have hδ₂_le_r8 : δ₂ ≤ r / 8 := min_le_left _ _
    have hδ₁_le_r8 : δ₁ ≤ r / 8 := min_le_left _ _
    have hδ₂_le_bound : δ₂ ≤ c * r ^ 2 / (128 * B) := min_le_right _ _
    have hδ₁_le_bound : δ₁ ≤ c * δ₂ * r / (16 * B) := min_le_right _ _
    have hβ_dist : ‖β - β₀‖ < δ₁ := by
      rw [mem_ball, dist_eq_norm] at hβ
      exact hβ
    have hβ_half : β ∈ ball β₀ (r / 2) := by
      rw [mem_ball, dist_eq_norm]
      calc ‖β - β₀‖ < δ₁ := hβ_dist
      _ ≤ r / 8 := hδ₁_le_r8
      _ < r / 2 := by linarith
    have hβ_r : β ∈ ball β₀ r := by
      rw [mem_ball, dist_eq_norm]
      calc ‖β - β₀‖ < r / 2 := by rw [mem_ball, dist_eq_norm] at hβ_half; exact hβ_half
      _ < r := by linarith
    have hF_an_z (b : ComplexSpace m) (hb : b ∈ ball β₀ r) : AnalyticOnNhd ℂ (F b) (ball z₀ r) := by
      intro z hz
      have : AnalyticAt ℂ (fun w : ℂ => (b, w)) z := (analyticAt_const (x := z)).prod analyticAt_id
      have h_at := hF_an (b, z) ⟨hb, hz⟩
      exact AnalyticAt.comp (g := fun u : ComplexSpace m × ℂ => F u.1 u.2) (f := fun w : ℂ => (b, w)) (x := z) h_at this
    have hF_an_β : AnalyticOnNhd ℂ (F β) (ball z₀ r) := hF_an_z β hβ_r
    have hF_bd_β : ∀ z ∈ ball z₀ r, ‖F β z‖ ≤ B := hF_bd β hβ_r
    set a := deriv (F β₀) z₀
    have ha_norm : c ≤ ‖a‖ := hF_deriv
    have hu_ball := (hR_spec β hβ).1
    have hu : R β ∈ closedBall z₀ δ₂ := ball_subset_closedBall hu_ball
    have hu_r4 : R β ∈ closedBall z₀ (r / 4) := by
      rw [mem_closedBall] at hu ⊢
      calc dist (R β) z₀ ≤ δ₂ := hu
      _ ≤ r / 8 := hδ₂_le_r8
      _ ≤ r / 4 := by linarith
    have hz₀_r4 : z₀ ∈ closedBall z₀ (r / 4) := by
      rw [mem_closedBall, dist_self]
      linarith
    have h_u_z₀ := deriv_sub_bound hr hF_an_β hF_bd_β (R β) hu_r4 z₀ hz₀_r4
    rw [mem_closedBall, dist_eq_norm] at hu
    have h_step1 : ‖deriv (F β) (R β) - deriv (F β) z₀‖ ≤ (32 * B / r ^ 2) * δ₂ := by
      calc ‖deriv (F β) (R β) - deriv (F β) z₀‖ ≤ (32 * B / r ^ 2) * ‖R β - z₀‖ := h_u_z₀
      _ ≤ (32 * B / r ^ 2) * δ₂ := mul_le_mul_of_nonneg_left hu (by positivity)
    have h_step1_c : (32 * B / r ^ 2) * δ₂ ≤ c / 4 := by
      have h1 : (32 * B / r ^ 2) * δ₂ ≤ (32 * B / r ^ 2) * (c * r ^ 2 / (128 * B)) :=
        mul_le_mul_of_nonneg_left hδ₂_le_bound (by positivity)
      have h2 : (32 * B / r ^ 2) * (c * r ^ 2 / (128 * B)) = c / 4 := by
        have : r ≠ 0 := hr.ne'
        have : B ≠ 0 := hB.ne'
        field_simp
        ring
      exact h1.trans_eq h2
    have h_beta := deriv_beta_sub_bound hr hF_an hF_bd hβ_half
    have h_step2 : ‖deriv (F β) z₀ - a‖ ≤ (16 * B / r ^ 2) * δ₁ := by
      calc ‖deriv (F β) z₀ - a‖ ≤ (16 * B / r ^ 2) * ‖β - β₀‖ := h_beta
      _ ≤ (16 * B / r ^ 2) * δ₁ :=
        mul_le_mul_of_nonneg_left hβ_dist.le (by positivity)
    have h_step2_c : (16 * B / r ^ 2) * δ₁ ≤ c / 8 := by
      have h1 : (16 * B / r ^ 2) * δ₁ ≤ (16 * B / r ^ 2) * (c * δ₂ * r / (16 * B)) :=
        mul_le_mul_of_nonneg_left hδ₁_le_bound (by positivity)
      have h2 : (16 * B / r ^ 2) * (c * δ₂ * r / (16 * B)) = (c / r) * δ₂ := by
        have : r ≠ 0 := hr.ne'
        have : B ≠ 0 := hB.ne'
        field_simp
      have h3 : (c / r) * δ₂ ≤ (c / r) * (r / 8) :=
        mul_le_mul_of_nonneg_left hδ₂_le_r8 (by positivity)
      have h4 : (c / r) * (r / 8) = c / 8 := by
        have : r ≠ 0 := hr.ne'
        field_simp
      exact h1.trans (h2.le.trans (h3.trans_eq h4))
    have h_tri : ‖deriv (F β) (R β) - a‖ ≤ (3 / 8) * c := by
      have heq : deriv (F β) (R β) - a = (deriv (F β) (R β) - deriv (F β) z₀) + (deriv (F β) z₀ - a) := by ring
      rw [heq]
      refine (norm_add_le _ _).trans ?_
      calc ‖deriv (F β) (R β) - deriv (F β) z₀‖ + ‖deriv (F β) z₀ - a‖ ≤ c / 4 + c / 8 :=
        add_le_add (h_step1.trans h_step1_c) (h_step2.trans h_step2_c)
      _ = (3 / 8) * c := by ring
    have h_sub_le : ‖a‖ - ‖deriv (F β) (R β) - a‖ ≤ ‖deriv (F β) (R β)‖ := by
      have := norm_sub_norm_le a (deriv (F β) (R β))
      rw [norm_sub_rev a] at this
      linarith
    calc c / 2 ≤ (5 / 8) * c := by linarith
    _ = c - (3 / 8) * c := by ring
    _ ≤ ‖a‖ - ‖deriv (F β) (R β) - a‖ := by linarith
    _ ≤ ‖deriv (F β) (R β)‖ := h_sub_le
  have hR_an : AnalyticOnNhd ℂ R (ball β₀ δ₁) := by
    intro β₁ hβ₁
    set z₁ := R β₁
    have hz₁_ball : z₁ ∈ ball z₀ δ₂ := (hR_spec β₁ hβ₁).1
    have hz₁_zero : F β₁ z₁ = 0 := (hR_spec β₁ hβ₁).2.1
    have hz₁_deriv_norm : c / 2 ≤ ‖deriv (F β₁) z₁‖ := hR_deriv β₁ hβ₁
    have hz₁_deriv_ne : deriv (F β₁) z₁ ≠ 0 := by
      intro h
      rw [h, norm_zero] at hz₁_deriv_norm
      linarith
    have hβ₁_r : β₁ ∈ ball β₀ r := by
      rw [mem_ball] at hβ₁ ⊢
      calc dist β₁ β₀ < δ₁ := hβ₁
      _ < r := hδ₁_lt
    have hz₁_r : z₁ ∈ ball z₀ r := by
      rw [mem_ball] at hz₁_ball ⊢
      calc dist z₁ z₀ < δ₂ := hz₁_ball
      _ < r := hδ₂_lt
    set f : ComplexSpace m × ℂ → ℂ := fun u => F u.1 u.2
    have hf_an : AnalyticAt ℂ f (β₁, z₁) := hF_an (β₁, z₁) ⟨hβ₁_r, hz₁_r⟩
    have hf_diff : DifferentiableAt ℂ f (β₁, z₁) := hf_an.differentiableAt
    have hf_inr : (fderiv ℂ f (β₁, z₁) ∘SL ContinuousLinearMap.inr ℂ (ComplexSpace m) ℂ) =
        ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (deriv (F β₁) z₁) :=
      fderiv_inr_eq f (β₁, z₁) hf_diff
    have h_inv : (fderiv ℂ f (β₁, z₁) ∘SL ContinuousLinearMap.inr ℂ (ComplexSpace m) ℂ).IsInvertible := by
      rw [hf_inr]
      exact clm_invertible (deriv (F β₁) z₁) hz₁_deriv_ne
    have hf_contDiff : ContDiffAt ℂ ⊤ f (β₁, z₁) := hf_an.contDiffAt
    have h_top_ne : (⊤ : WithTop ℕ∞) ≠ 0 := by decide
    set ψ := ContDiffAt.implicitFunction hf_contDiff h_top_ne h_inv
    have hψ_contDiff : ContDiffAt ℂ ⊤ ψ β₁ :=
      ContDiffAt.contDiffAt_implicitFunction hf_contDiff h_top_ne h_inv
    have hψ_an : AnalyticAt ℂ ψ β₁ := hψ_contDiff.analyticAt
    have hψ_self : ψ β₁ = z₁ :=
      ContDiffAt.implicitFunction_apply_self hf_contDiff h_top_ne h_inv
    have h_ev_zero : ∀ᶠ β in 𝓝 β₁, F β (ψ β) = 0 := by
      have h := ContDiffAt.eventually_apply_implicitFunction hf_contDiff h_top_ne h_inv
      dsimp [f] at h
      rw [hz₁_zero] at h
      exact h
    have h_ev_ball : ∀ᶠ β in 𝓝 β₁, ψ β ∈ ball z₀ δ₂ := by
      have h_cont : ContinuousAt ψ β₁ := hψ_an.continuousAt
      rw [ContinuousAt] at h_cont
      have h_open : IsOpen (ball z₀ δ₂) := isOpen_ball
      have hz₁_mem : z₁ ∈ ball z₀ δ₂ := hz₁_ball
      rw [← hψ_self] at hz₁_mem
      exact h_cont (h_open.mem_nhds hz₁_mem)
    have h_ev_domain : ∀ᶠ β in 𝓝 β₁, β ∈ ball β₀ δ₁ :=
      (isOpen_ball (x := β₀) (ε := δ₁)).mem_nhds hβ₁
    have h_eq : ∀ᶠ β in 𝓝 β₁, R β = ψ β := by
      filter_upwards [h_ev_zero, h_ev_ball, h_ev_domain] with β hzero hball hdom
      have h_uniq := (hR_spec β hdom).2.2 (ψ β) hball hzero
      exact h_uniq.symm
    exact AnalyticAt.congr hψ_an (h_eq.mono fun β h => h.symm)
  refine ⟨R, hR_an, fun β hβ => ?_⟩
  refine ⟨(hR_spec β hβ).1, (hR_spec β hβ).2.1, hR_deriv β hβ, (hR_spec β hβ).2.2⟩

end Hilbert16.TerminalModels
