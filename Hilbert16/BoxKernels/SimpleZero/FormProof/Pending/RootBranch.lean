import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
/-!
# Uniform linearization step: `exists_root_branch`
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.AdditivePrimitives Set Metric

/-
Proof sketch:
`polyC (ω₀, 0, ζ₀) ρ` is the sup-norm ball of radius `ρ` around `mkArgC ω₀ 0 ζ₀`, so the
Cauchy bounds `complex_jet_one_le`/`complex_jet_two_le` (UniformCauchyBounds.lean, with `2R = ρ`) bound
first and second coordinate derivatives of `E.value` on the ball of radius `3ρ/4` by `4M₀/ρ` and
`64M₀/ρ²`. Let `a = stateDeriv E.value (centre)`, `|a| ≥ m`. Choose `ρu` with `(64M₀/ρ²)(D+1)·2ρu ≤ m/4`
(so `|g_z(w, ζ) - a| ≤ |a|/2` for `w ∈ baseBoxC ρa`, `|ζ - ζ₀| ≤ ρu`, `ρa ≤ ρu`), `Lr = 8 D M₀/(ρ m)`, `ρa`
small with `Lr ρa ≤ min (ρ/8) (ρu/2)`. For fixed `w` the Newton map `T_w(ζ) = ζ - g(w, ζ)/a` is a
`1/2`-contraction of the closed disc `|ζ - ζ₀| ≤ ρu` into itself (`|T_w ζ₀ - ζ₀| ≤ |g(w,ζ₀)|/m ≤ Lr·dist/2`).
Root = limit of the iterates `T_w^n(ζ₀)`: each iterate is analytic in `w` on `baseBoxC ρa`, convergence is
uniform (geometric), so the limit is complex differentiable (`TendstoLocallyUniformlyOn.differentiableOn`)
hence analytic (`analyticOnNhd_of_differentiableOn_complexSpace`, AdditivePrimitives/Holomorphy.lean).
Uniqueness: two zeros in the disc are fixed points of the contraction. `|root - ζ₀| ≤ 2|T_w ζ₀ - ζ₀|`.
Margin: `|g_z(root) - a| ≤ |a|/2`. Reality and symmetry: the conjugate of a zero of `g(w, ·)` in the disc is a zero of `g(conj w, ·)` in the disc (`E.value ∘ conjC = star ∘ E.value`), so `root (conjC w) = star (root w)`; real points are fixed by `conjC`.
The coefficient `b(w) = stateDeriv E.value (setStateC w (root w))` is `coordDeriv (Fin.last _) E.value`
at `setStateC w (root w)` (analytic: `analyticOnNhd_coordDeriv` composed with an analytic map); it reads
`(ω, X)` because `root` does and `setStateC` overwrites the state; real on real points as the derivative
of a real function along the real line.
-/
open Filter
open scoped Topology Classical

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
    ∀ z ∈ closedBall z₀ (r / 2), ‖deriv f z‖ ≤ 8 * B / r := by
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
  have hz' : z ∈ ball z₀ r := by
    rw [mem_closedBall] at hz
    rw [mem_ball]
    linarith
  have hdiff : DifferentiableOn ℂ f (ball z (r / 4)) := by
    intro w hw
    exact (hf w (hsub (subset_closure hw))).differentiableWithinAt
  have hmaps : MapsTo f (ball z (r / 4)) (closedBall (f z) (2 * B)) := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm]
    calc ‖f w - f z‖ ≤ ‖f w‖ + ‖f z‖ := norm_sub_le _ _
      _ ≤ B + B := add_le_add (hB w (hsub (subset_closure hw))) (hB z hz')
      _ = 2 * B := by ring
  have h_bound := Complex.norm_deriv_le_div_of_mapsTo_ball hdiff hmaps hr4
  have hdiv : 2 * B / (r / 4) = 8 * B / r := by ring
  rw [hdiv] at h_bound
  exact h_bound

private lemma cauchy_deriv2_bound {f : ℂ → ℂ} {z₀ : ℂ} {r B : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (ball z₀ r)) (hB : ∀ z ∈ ball z₀ r, ‖f z‖ ≤ B) :
    ∀ z ∈ closedBall z₀ (r / 4), ‖deriv (deriv f) z‖ ≤ 128 * B / r ^ 2 := by
  have hr2 : 0 < r / 2 := by linarith
  have hf' : AnalyticOnNhd ℂ (deriv f) (ball z₀ (r / 2)) := by
    intro w hw
    have hw' : w ∈ ball z₀ r := by
      rw [mem_ball] at hw ⊢; linarith
    exact (hf w hw').deriv
  have hB' : ∀ z ∈ ball z₀ (r / 2), ‖deriv f z‖ ≤ 8 * B / r := by
    intro z hz
    apply cauchy_deriv_bound hr hf hB
    exact ball_subset_closedBall hz
  have h := cauchy_deriv_bound hr2 hf' hB'
  intro z hz
  have hz' : z ∈ closedBall z₀ (r / 2 / 2) := by
    rw [mem_closedBall] at hz ⊢
    linarith
  have h_bound := h z hz'
  have heq : 8 * (8 * B / r) / (r / 2) = 128 * B / r ^ 2 := by
    have : r ≠ 0 := hr.ne'
    field_simp
    ring
  rwa [heq] at h_bound

private lemma deriv_sub_bound {f : ℂ → ℂ} {z₀ : ℂ} {r B : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (ball z₀ r)) (hB : ∀ z ∈ ball z₀ r, ‖f z‖ ≤ B) :
    ∀ z ∈ closedBall z₀ (r / 4), ∀ w ∈ closedBall z₀ (r / 4),
      ‖deriv f z - deriv f w‖ ≤ (128 * B / r ^ 2) * ‖z - w‖ := by
  intro z hz w hw
  have hdiff : ∀ u ∈ closedBall z₀ (r / 4), DifferentiableAt ℂ (deriv f) u := by
    intro u hu
    have hu' : u ∈ ball z₀ r := by
      rw [mem_closedBall] at hu
      rw [mem_ball]
      linarith
    exact (hf u hu').deriv.differentiableAt
  have hbound : ∀ u ∈ closedBall z₀ (r / 4), ‖deriv (deriv f) u‖ ≤ 128 * B / r ^ 2 :=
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
    ‖F β z - F β₀ z‖ ≤ (8 * B / r) * ‖β - β₀‖ := by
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
    have h_mvt : ‖g 1 - g 0‖ ≤ (8 * B / R_t) * ‖(1 : ℂ) - 0‖ := by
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
    have heq : 8 * B / R_t = (8 * B / r) * ‖β - β₀‖ := by
      dsimp [R_t]
      rw [div_div_eq_mul_div]
      ring
    rwa [heq] at h_mvt

private lemma deriv_beta_sub_bound {m : ℕ} {F : ComplexSpace m → ℂ → ℂ} {β₀ β : ComplexSpace m} {z₀ : ℂ} {r B : ℝ}
    (hr : 0 < r) (hF_an : AnalyticOnNhd ℂ (fun u : ComplexSpace m × ℂ => F u.1 u.2) (ball β₀ r ×ˢ ball z₀ r))
    (hF_bd : ∀ β ∈ ball β₀ r, ∀ z ∈ ball z₀ r, ‖F β z‖ ≤ B)
    (hβ : β ∈ ball β₀ (r / 2)) :
    ‖deriv (F β) z₀ - deriv (F β₀) z₀‖ ≤ (128 * B / r ^ 2) * ‖β - β₀‖ := by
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
  have hG_bd : ∀ z ∈ ball z₀ (r / 2), ‖G z‖ ≤ (8 * B / r) * ‖β - β₀‖ := by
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
  have h_cauchy := cauchy_deriv_bound hr2 hG_an hG_bd z₀ (by
    rw [mem_closedBall, dist_self]
    positivity)
  have hG_deriv : deriv G z₀ = deriv (F β) z₀ - deriv (F β₀) z₀ := by
    have h1 : DifferentiableAt ℂ (F β) z₀ := (hF_an_z β hβ_r z₀ (mem_ball_self hr)).differentiableAt
    have h2 : DifferentiableAt ℂ (F β₀) z₀ := (hF_an_z β₀ hβ₀_r z₀ (mem_ball_self hr)).differentiableAt
    exact deriv_sub h1 h2
  rw [hG_deriv] at h_cauchy
  have heq : 8 * (8 * B / r * ‖β - β₀‖) / (r / 2) =
      (128 * B / r ^ 2) * ‖β - β₀‖ := by
    have : r ≠ 0 := hr.ne'
    field_simp
    ring
  rwa [heq] at h_cauchy

private def delta2 (B r c : ℝ) : ℝ := min (r / 8) (c * r ^ 2 / (512 * B))
private def delta1 (B r c : ℝ) : ℝ := min (r / 8) (c * delta2 B r c * r / (128 * B))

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
  calc min (r / 8) (c * r ^ 2 / (512 * B)) ≤ r / 8 := min_le_left _ _
  _ < r := by linarith

private lemma delta1_lt (B r c : ℝ) (hr : 0 < r) : delta1 B r c < r := by
  dsimp [delta1]
  calc min (r / 8) (c * delta2 B r c * r / (128 * B)) ≤ r / 8 := min_le_left _ _
  _ < r := by linarith

private lemma exists_root_unique_on_ball {B r c : ℝ} (hB : 0 < B) (hr : 0 < r) (hc : 0 < c)
    {m : ℕ} {F : ComplexSpace m → ℂ → ℂ} {β₀ : ComplexSpace m} {z₀ : ℂ}
    (hF_an : AnalyticOnNhd ℂ (fun u : ComplexSpace m × ℂ => F u.1 u.2) (ball β₀ r ×ˢ ball z₀ r))
    (hF_bd : ∀ β ∈ ball β₀ r, ∀ z ∈ ball z₀ r, ‖F β z‖ ≤ B)
    (hF_zero : F β₀ z₀ = 0) (hF_deriv : c ≤ ‖deriv (F β₀) z₀‖)
    {β : ComplexSpace m} (hβ : β ∈ ball β₀ (delta1 B r c)) :
    (∃! z, z ∈ ball z₀ (delta2 B r c) ∧ F β z = 0) ∧
      ∀ z, z ∈ ball z₀ (delta2 B r c) → F β z = 0 →
        c / 2 ≤ ‖deriv (F β) z‖ ∧
          ‖z - z₀‖ ≤ (16 * B / (r * c)) * ‖β - β₀‖ := by
  set δ₂ := delta2 B r c
  set δ₁ := delta1 B r c
  have hδ₂_pos : 0 < δ₂ := delta2_pos B r c hB hr hc
  have hδ₁_pos : 0 < δ₁ := delta1_pos B r c hB hr hc
  have hδ₂_le_r8 : δ₂ ≤ r / 8 := min_le_left _ _
  have hδ₁_le_r8 : δ₁ ≤ r / 8 := min_le_left _ _
  have hδ₂_le_bound : δ₂ ≤ c * r ^ 2 / (512 * B) := min_le_right _ _
  have hδ₁_le_bound : δ₁ ≤ c * δ₂ * r / (128 * B) := min_le_right _ _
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
    have h_step1 : ‖deriv (F β) u - deriv (F β) z₀‖ ≤ (128 * B / r ^ 2) * δ₂ := by
      calc ‖deriv (F β) u - deriv (F β) z₀‖ ≤ (128 * B / r ^ 2) * ‖u - z₀‖ := h_u_z₀
      _ ≤ (128 * B / r ^ 2) * δ₂ := mul_le_mul_of_nonneg_left hu (by positivity)
    have h_step1_c : (128 * B / r ^ 2) * δ₂ ≤ c / 4 := by
      have h1 : (128 * B / r ^ 2) * δ₂ ≤ (128 * B / r ^ 2) * (c * r ^ 2 / (512 * B)) :=
        mul_le_mul_of_nonneg_left hδ₂_le_bound (by positivity)
      have h2 : (128 * B / r ^ 2) * (c * r ^ 2 / (512 * B)) = c / 4 := by
        have : r ≠ 0 := hr.ne'
        have : B ≠ 0 := hB.ne'
        field_simp
        ring
      exact h1.trans_eq h2
    have h_beta := deriv_beta_sub_bound hr hF_an hF_bd hβ_half
    have h_step2 : ‖deriv (F β) z₀ - a‖ ≤ (128 * B / r ^ 2) * δ₁ := by
      calc ‖deriv (F β) z₀ - a‖ ≤ (128 * B / r ^ 2) * ‖β - β₀‖ := h_beta
      _ ≤ (128 * B / r ^ 2) * δ₁ :=
        mul_le_mul_of_nonneg_left hβ_dist.le (by positivity)
    have h_step2_c : (128 * B / r ^ 2) * δ₁ ≤ c / 8 := by
      have h1 : (128 * B / r ^ 2) * δ₁ ≤ (128 * B / r ^ 2) * (c * δ₂ * r / (128 * B)) :=
        mul_le_mul_of_nonneg_left hδ₁_le_bound (by positivity)
      have h2 : (128 * B / r ^ 2) * (c * δ₂ * r / (128 * B)) = (c / r) * δ₂ := by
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
        have h1 : ‖F β z₀‖ ≤ (8 * B / r) * δ₁ :=
          h_gb.trans (mul_le_mul_of_nonneg_left hβ_dist.le (by positivity))
        have h2 : (8 * B / r) * δ₁ ≤ (8 * B / r) * (c * δ₂ * r / (128 * B)) :=
          mul_le_mul_of_nonneg_left hδ₁_le_bound (by positivity)
        have h3 : (8 * B / r) * (c * δ₂ * r / (128 * B)) = (1 / 16) * c * δ₂ := by
          have : r ≠ 0 := hr.ne'
          have : B ≠ 0 := hB.ne'
          field_simp
          ring
        calc ‖F β z₀‖ ≤ (8 * B / r) * δ₁ := h1
          _ ≤ (8 * B / r) * (c * δ₂ * r / (128 * B)) := h2
          _ = (1 / 16) * c * δ₂ := h3
          _ ≤ (1 / 4) * c * δ₂ := by nlinarith [hδ₂_pos, hc]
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
  have hfix_star : T z_star = z_star := hz_star_fix
  have hzero_star : F β z_star = 0 := (hT_iff z_star).1 hfix_star
  have hz₀_closed : z₀ ∈ closedBall z₀ δ₂ := by
    rw [mem_closedBall, dist_self]
    exact hδ₂_pos.le
  have hzstar_closed : z_star ∈ closedBall z₀ δ₂ := ball_subset_closedBall hz_star_ball
  have hroot_near : ‖z_star - z₀‖ ≤ (16 * B / (r * c)) * ‖β - β₀‖ := by
    have hcontract := hT_lip z_star hzstar_closed z₀ hz₀_closed
    have heq : z_star - z₀ = (T z_star - T z₀) + (T z₀ - z₀) := by
      rw [hfix_star]
      ring
    have hshift : ‖T z₀ - z₀‖ = ‖F β z₀‖ / ‖a‖ := by
      rw [show T z₀ - z₀ = - F β z₀ / a by dsimp [T]; ring, norm_div, norm_neg]
    have hz₀_r : z₀ ∈ ball z₀ r := mem_ball_self hr
    have hgb := g_bound hr hF_an hF_bd hβ_half hz₀_r
    rw [show ‖F β z₀ - F β₀ z₀‖ = ‖F β z₀‖ by rw [hF_zero, sub_zero]] at hgb
    have hquot : ‖F β z₀‖ / ‖a‖ ≤ (8 * B / r * ‖β - β₀‖) / c := by
      calc ‖F β z₀‖ / ‖a‖ ≤ (8 * B / r * ‖β - β₀‖) / ‖a‖ :=
            div_le_div_of_nonneg_right hgb (by positivity)
        _ ≤ (8 * B / r * ‖β - β₀‖) / c :=
            div_le_div_of_nonneg_left (by positivity) hc ha_norm
    have hshift_bound : ‖T z₀ - z₀‖ ≤ (8 * B / r * ‖β - β₀‖) / c := by
      rw [hshift]
      exact hquot
    have hmain : ‖z_star - z₀‖ ≤ (1 / 2) * ‖z_star - z₀‖ +
        (8 * B / r * ‖β - β₀‖) / c := by
      calc ‖z_star - z₀‖ = ‖(T z_star - T z₀) + (T z₀ - z₀)‖ := by rw [heq]
        _ ≤ ‖T z_star - T z₀‖ + ‖T z₀ - z₀‖ := norm_add_le _ _
        _ ≤ (1 / 2) * ‖z_star - z₀‖ + (8 * B / r * ‖β - β₀‖) / c :=
          add_le_add hcontract hshift_bound
    have hconst : 2 * ((8 * B / r * ‖β - β₀‖) / c) =
        (16 * B / (r * c)) * ‖β - β₀‖ := by
      have hr0 : r ≠ 0 := ne_of_gt hr
      have hc0 : c ≠ 0 := ne_of_gt hc
      field_simp
      ring
    nlinarith [hmain, hconst]
  have hroot_deriv : c / 2 ≤ ‖deriv (F β) z_star‖ := by
    have hclose := h_deriv_bound z_star hzstar_closed
    have hsuble : ‖a‖ - ‖deriv (F β) z_star - a‖ ≤ ‖deriv (F β) z_star‖ := by
      have h := norm_sub_norm_le a (deriv (F β) z_star)
      rw [norm_sub_rev a] at h
      linarith
    calc c / 2 ≤ (5 / 8) * c := by linarith
      _ = c - (3 / 8) * c := by ring
      _ ≤ ‖a‖ - ‖deriv (F β) z_star - a‖ := by linarith
      _ ≤ ‖deriv (F β) z_star‖ := hsuble
  have huniq : ∀ w, w ∈ ball z₀ δ₂ ∧ F β w = 0 → w = z_star := by
    intro w hw
    have hfix : T w = w := (hT_iff w).2 hw.2
    exact h_unique w ⟨hw.1, hfix⟩
  refine ⟨⟨z_star, ⟨hz_star_ball, hzero_star⟩, huniq⟩, ?_⟩
  intro w hw hzero
  have heq := huniq w ⟨hw, hzero⟩
  rw [heq]
  exact ⟨hroot_deriv, hroot_near⟩

/- The parameter and state radii below make the Newton map a contraction. The
fixed point remains inside the uniqueness disc, and the Cauchy estimates keep
the state derivative away from zero throughout that disc. -/


private def rbZeroState {𝕜 : Type*} [Zero 𝕜] {n : ℕ} (j : Fin n) (x : Fin n → 𝕜) : Fin n → 𝕜 :=
  Function.update x j 0

universe u v w
variable {𝕜 : Type u} [RCLike 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜] {n : ℕ}
variable {E : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {F : Type w} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
private def rbStateCoordinateLinear (j : Fin n) (L : (Fin n → 𝕜) →L[𝕜] 𝕜) :
    (Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜) :=
  ContinuousLinearMap.pi fun i => if i = j then L else ContinuousLinearMap.proj i

@[simp] private theorem rbStateCoordinateLinear_apply (j : Fin n)
    (L : (Fin n → 𝕜) →L[𝕜] 𝕜) (x : Fin n → 𝕜) :
    rbStateCoordinateLinear j L x = Function.update x j (L x) := by
  classical
  ext i
  by_cases hi : i = j
  · subst i; simp [rbStateCoordinateLinear]
  · simp [rbStateCoordinateLinear, hi]

private def rbZeroStateLinear (j : Fin n) : (Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜) :=
  rbStateCoordinateLinear j 0

@[simp] private theorem rbZeroStateLinear_apply (j : Fin n) (x : Fin n → 𝕜) :
    rbZeroStateLinear j x = rbZeroState j x := by
  simp [rbZeroStateLinear, rbZeroState]

private theorem rbStateDecomposition (j : Fin n) (x : Fin n → 𝕜) :
    x = rbZeroState j x + x j • Pi.single j 1 := by
  classical
  ext i
  by_cases hi : i = j
  · subst i; simp [rbZeroState]
  · simp [rbZeroState, hi]

private def rbStateCoordinateInverseForm (j : Fin n) (L : (Fin n → 𝕜) →L[𝕜] 𝕜) :
    (Fin n → 𝕜) →L[𝕜] 𝕜 :=
  (L (Pi.single j 1))⁻¹ • (ContinuousLinearMap.proj j - L.comp (rbZeroStateLinear j))

private theorem rbStateCoordinate_inverse_left (j : Fin n) (L : (Fin n → 𝕜) →L[𝕜] 𝕜)
    (hL : L (Pi.single j 1) ≠ 0) :
    Function.LeftInverse (rbStateCoordinateLinear j (rbStateCoordinateInverseForm j L))
      (rbStateCoordinateLinear j L) := by
  classical
  intro x
  have hzero : rbZeroState j (Function.update x j (L x)) = rbZeroState j x := by
    ext i
    by_cases hi : i = j
    · subst i; simp [rbZeroState]
    · simp [rbZeroState, hi]
  have hdecomp : L x = L (rbZeroState j x) + x j * L (Pi.single j 1) := by
    conv_lhs => rw [rbStateDecomposition j x]
    simp [map_add, map_smul, smul_eq_mul]
  simp only [rbStateCoordinateLinear_apply]
  have hstate : rbStateCoordinateInverseForm j L (Function.update x j (L x)) = x j := by
    simp only [rbStateCoordinateInverseForm, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.comp_apply, rbZeroStateLinear_apply, hzero,
      Function.update_self, smul_eq_mul]
    rw [hdecomp]
    field_simp [hL]
    ring
  rw [hstate]
  simp

private theorem rbStateCoordinate_inverse_right (j : Fin n) (L : (Fin n → 𝕜) →L[𝕜] 𝕜)
    (hL : L (Pi.single j 1) ≠ 0) :
    Function.RightInverse (rbStateCoordinateLinear j (rbStateCoordinateInverseForm j L))
      (rbStateCoordinateLinear j L) := by
  classical
  intro y
  have hupdate : Function.update y j (rbStateCoordinateInverseForm j L y) =
      rbZeroState j y + rbStateCoordinateInverseForm j L y • Pi.single j 1 := by
    ext i
    by_cases hi : i = j
    · subst i; simp [rbZeroState]
    · simp [rbZeroState, hi]
  simp only [rbStateCoordinateLinear_apply]
  have hstate : L (Function.update y j (rbStateCoordinateInverseForm j L y)) = y j := by
    rw [hupdate, map_add, map_smul]
    simp only [rbStateCoordinateInverseForm, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.comp_apply, rbZeroStateLinear_apply, smul_eq_mul]
    field_simp [hL]
    ring
  rw [hstate]
  simp

/-- Replacing the state derivative by a scalar form with nonzero state
coefficient is a continuous linear equivalence; all other arguments are
preserved exactly. -/
private def rbStateCoordinateEquiv (j : Fin n) (L : (Fin n → 𝕜) →L[𝕜] 𝕜)
    (hL : L (Pi.single j 1) ≠ 0) : (Fin n → 𝕜) ≃L[𝕜] (Fin n → 𝕜) :=
  ContinuousLinearEquiv.equivOfInverse (rbStateCoordinateLinear j L)
    (rbStateCoordinateLinear j (rbStateCoordinateInverseForm j L))
    (rbStateCoordinate_inverse_left j L hL) (rbStateCoordinate_inverse_right j L hL)


private theorem rbAnalyticInverseAt (f : E → F) (c : E) (hf : AnalyticAt 𝕜 f c)
    (i : E ≃L[𝕜] F) (hi : fderiv 𝕜 f c = i.toContinuousLinearMap) :
    ∃ g : F → E, AnalyticAt 𝕜 g (f c) ∧ g (f c) = c ∧
      (∀ᶠ x in 𝓝 c, g (f x) = x) ∧ (∀ᶠ y in 𝓝 (f c), f (g y) = y) := by
  have hd : HasStrictFDerivAt f i.toContinuousLinearMap c := by
    rw [← hi]
    exact hf.hasStrictFDerivAt
  let R := hd.toOpenPartialHomeomorph f
  have hc : c ∈ R.source := hd.mem_toOpenPartialHomeomorph_source
  obtain ⟨p, hp⟩ := hf
  have hcoeff : p 1 = (continuousMultilinearCurryFin1 𝕜 E F).symm i.toContinuousLinearMap := by
    apply (continuousMultilinearCurryFin1 𝕜 E F).injective
    rw [(continuousMultilinearCurryFin1 𝕜 E F).apply_symm_apply]
    exact hp.fderiv_eq.symm.trans hi
  have hg : AnalyticAt 𝕜 R.symm (f c) :=
    (R.hasFPowerSeriesAt_symm hc hp hcoeff).analyticAt
  refine ⟨R.symm, hg, ?_, ?_, ?_⟩
  · exact R.left_inv hc
  · exact R.eventually_left_inverse hc
  · exact R.eventually_right_inverse' hc


private def rbReplaceState (j : Fin n) (f : (Fin n → 𝕜) → 𝕜) (x : Fin n → 𝕜) : Fin n → 𝕜 :=
  Function.update x j (f x)

private theorem rbReplaceStateDecomposition (j : Fin n) (f : (Fin n → 𝕜) → 𝕜) (x : Fin n → 𝕜) :
    rbReplaceState j f x = rbZeroStateLinear j x + f x • Pi.single j 1 := by
  classical
  ext i
  by_cases hi : i = j
  · subst i; simp [rbReplaceState, rbZeroState]
  · simp [rbReplaceState, rbZeroState, hi]

private theorem rbAnalyticAtReplaceState (j : Fin n) (f : (Fin n → 𝕜) → 𝕜)
    (c : Fin n → 𝕜) (hf : AnalyticAt 𝕜 f c) : AnalyticAt 𝕜 (rbReplaceState j f) c := by
  have heq : rbReplaceState j f = fun x => rbZeroStateLinear j x + f x • Pi.single j 1 :=
    funext (rbReplaceStateDecomposition j f)
  rw [heq]
  exact (rbZeroStateLinear j).analyticAt c |>.add (hf.smul analyticAt_const)

private theorem rbFderivReplaceState (j : Fin n) (f : (Fin n → 𝕜) → 𝕜)
    (c : Fin n → 𝕜) (hf : DifferentiableAt 𝕜 f c) :
    fderiv 𝕜 (rbReplaceState j f) c = rbStateCoordinateLinear j (fderiv 𝕜 f c) := by
  have heq : rbReplaceState j f = fun x => rbZeroStateLinear j x + f x • Pi.single j 1 :=
    funext (rbReplaceStateDecomposition j f)
  rw [heq]
  have hd : HasFDerivAt
      (fun x : Fin n → 𝕜 => rbZeroStateLinear j x + f x • Pi.single j 1)
      (rbZeroStateLinear j + (fderiv 𝕜 f c).smulRight (Pi.single j 1)) c :=
    (rbZeroStateLinear (𝕜 := 𝕜) j).hasFDerivAt.add
      (hf.hasFDerivAt.smul_const (Pi.single j 1 : Fin n → 𝕜))
  rw [hd.fderiv]
  classical
  ext x i
  by_cases hi : i = j
  · subst i; simp [rbStateCoordinateLinear, rbZeroState]
  · simp [rbStateCoordinateLinear, rbZeroState, hi]

/-- A nonzero actual state derivative gives a joint analytic inverse for
replacing that state. Both inverse identities and exact preservation of all
other arguments hold on open neighborhoods.
Source: 10-terminal.tex:199–218. -/
private theorem rbAnalyticStateCoordinateInverse (f : (Fin n → 𝕜) → 𝕜)
    (j : Fin n) (c : Fin n → 𝕜) (hf : AnalyticAt 𝕜 f c)
    (hstate : fderiv 𝕜 f c (Pi.single j 1) ≠ 0) :
    ∃ G : (Fin n → 𝕜) → (Fin n → 𝕜),
      AnalyticAt 𝕜 G (rbReplaceState j f c) ∧ G (rbReplaceState j f c) = c ∧
      (∀ᶠ x in 𝓝 c, G (rbReplaceState j f x) = x) ∧
      (∀ᶠ y in 𝓝 (rbReplaceState j f c),
        rbReplaceState j f (G y) = y ∧ ∀ i, i ≠ j → G y i = y i) := by
  let i := rbStateCoordinateEquiv j (fderiv 𝕜 f c) hstate
  have hd : fderiv 𝕜 (rbReplaceState j f) c = i.toContinuousLinearMap := by
    rw [rbFderivReplaceState j f c hf.differentiableAt]
    rfl
  obtain ⟨G, hG, hGc, hleft, hright⟩ :=
    rbAnalyticInverseAt (rbReplaceState j f) c (rbAnalyticAtReplaceState j f c hf) i hd
  refine ⟨G, hG, hGc, hleft, ?_⟩
  filter_upwards [hright] with y hy
  refine ⟨hy, ?_⟩
  intro k hk
  have hcoord := congrFun hy k
  simpa [rbReplaceState, Function.update_of_ne hk] using hcoord


private theorem rbAnalyticMovingRoot (f : (Fin n → 𝕜) → 𝕜)
    (j : Fin n) (c : Fin n → 𝕜) (hf : AnalyticAt 𝕜 f c) (hfc : f c = 0)
    (hstate : fderiv 𝕜 f c (Pi.single j 1) ≠ 0) :
    ∃ root : (Fin n → 𝕜) → 𝕜, AnalyticAt 𝕜 root c ∧ root c = c j ∧
      (∀ x, root (rbZeroState j x) = root x) ∧
      ∀ᶠ x in 𝓝 c,
        f (Function.update x j (root x)) = 0 ∧
        fderiv 𝕜 f (Function.update x j (root x)) (Pi.single j 1) ≠ 0 ∧
        (f x = 0 ↔ x j = root x) := by
  obtain ⟨G, hG, hGc, hleft, hright⟩ := rbAnalyticStateCoordinateInverse f j c hf hstate
  have hb : rbReplaceState j f c = rbZeroStateLinear j c := by
    simp [rbReplaceState, rbZeroState, hfc]
  rw [hb] at hG hGc hright
  let graph := fun x => G (rbZeroStateLinear j x)
  let root := fun x => graph x j
  have hlin : AnalyticAt 𝕜 (rbZeroStateLinear (𝕜 := 𝕜) j) c :=
    (rbZeroStateLinear (𝕜 := 𝕜) j).analyticAt c
  have hgraph : AnalyticAt 𝕜 graph c := hG.comp hlin
  have hroot : AnalyticAt 𝕜 root c :=
    ((ContinuousLinearMap.proj j : (Fin n → 𝕜) →L[𝕜] 𝕜).analyticAt _).comp hgraph
  have hgraphc : graph c = c := hGc
  have ht : Tendsto graph (𝓝 c) (𝓝 c) := by
    simpa only [hgraphc] using hgraph.continuousAt.tendsto
  have hdu : ContinuousAt (fun x => fderiv 𝕜 f x (Pi.single j 1)) c :=
    hf.fderiv.continuousAt.clm_apply continuousAt_const
  have hregular : ∀ᶠ x in 𝓝 c, fderiv 𝕜 f (graph x) (Pi.single j 1) ≠ 0 :=
    ht.eventually (hdu.eventually_ne hstate)
  have hzero_tendsto := (rbZeroStateLinear (𝕜 := 𝕜) j).continuous.continuousAt.tendsto (x := c)
  have hgraphid : ∀ᶠ x in 𝓝 c,
      graph x = Function.update x j (root x) ∧ f (graph x) = 0 := by
    filter_upwards [hzero_tendsto.eventually hright] with x hx
    have hfield := congrFun hx.1 j
    refine ⟨?_, ?_⟩
    · classical
      ext i
      by_cases hi : i = j
      · subst i; simp [root]
      · simpa [graph, rbZeroState, hi] using hx.2 i hi
    · simpa [rbReplaceState, rbZeroState, graph] using hfield
  refine ⟨root, hroot, congrFun hgraphc j, ?_, ?_⟩
  · intro x
    have hidem : rbZeroStateLinear j (rbZeroState j x) = rbZeroStateLinear j x := by
      simp [rbZeroState]
    simp only [root, graph, hidem]
  · filter_upwards [hgraphid, hregular, hleft] with x hx hreg hleftx
    refine ⟨hx.1 ▸ hx.2, hx.1 ▸ hreg, ?_⟩
    constructor
    · intro hfx
      have hmap : rbReplaceState j f x = rbZeroStateLinear j x := by
        simp [rbReplaceState, rbZeroState, hfx]
      rw [hmap] at hleftx
      exact (congrFun hleftx j).symm
    · intro hxroot
      have heq : Function.update x j (root x) = x := by
        rw [← hxroot, Function.update_eq_self]
      simpa only [hx.1, heq] using hx.2



/-- Appending a last coordinate, as a continuous linear map. -/
def rbAppendCLM (m : ℕ) : (ComplexSpace m × ℂ) →L[ℂ] ComplexSpace (m + 1) :=
  ContinuousLinearMap.pi fun i =>
    Fin.addCases
      (motive := fun _ => (ComplexSpace m × ℂ) →L[ℂ] ℂ)
      (fun j => (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℂ _ _))
      (fun _ => ContinuousLinearMap.snd ℂ _ _) i

theorem rbAppendCLM_apply (m : ℕ) (u : ComplexSpace m × ℂ) :
    rbAppendCLM m u = Fin.append u.1 (fun _ : Fin 1 => u.2) := by
  funext i
  refine Fin.addCases (motive := fun i =>
    rbAppendCLM m u i = Fin.append u.1 (fun _ : Fin 1 => u.2) i) ?_ ?_ i
  · intro j
    simp [rbAppendCLM]
  · intro j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    simp [rbAppendCLM]

private theorem rb_fderiv_state {n : ℕ} (f : ComplexSpace n → ℂ)
    (x : ComplexSpace n) (j : Fin n) (hf : DifferentiableAt ℂ f x) :
    deriv (fun z => f (Function.update x j z)) (x j) =
      fderiv ℂ f x (Pi.single j (1 : ℂ)) := by
  let e : ComplexSpace n := Pi.single j (1 : ℂ)
  have hshift : HasDerivAt (fun z : ℂ => z - x j) 1 (x j) :=
    (hasDerivAt_id (x j)).sub_const (x j)
  have hline : HasDerivAt (fun z : ℂ => x + (z - x j) • e) e (x j) := by
    simpa [e] using (hshift.smul_const e).add_const x
  have heq : (fun z : ℂ => x + (z - x j) • e) = fun z => Function.update x j z := by
    funext z
    ext i
    by_cases hi : i = j
    · subst i; simp [e]
    · simp [e, hi]
  have hline_at : x + (x j - x j) • e = x := by simp
  have houter : HasFDerivAt f (fderiv ℂ f x) (x + (x j - x j) • e) := by
    rw [hline_at]
    exact hf.hasFDerivAt
  have heqfun : (fun z : ℂ => f (Function.update x j z)) =
      f ∘ (fun z : ℂ => x + (z - x j) • e) := by
    funext z
    change f (Function.update x j z) = f (x + (z - x j) • e)
    exact congrArg f (congrFun heq z).symm
  have hcomp := HasFDerivAt.comp (x := x j) houter hline.hasFDerivAt
  rw [heqfun]
  rw [hcomp.hasDerivAt.deriv]
  simp [e]

theorem rbAppendCLM_update (m : ℕ) (β : ComplexSpace m) (z₀ z : ℂ) :
    Function.update (rbAppendCLM m (β, z₀)) (Fin.last m) z = rbAppendCLM m (β, z) := by
  rw [rbAppendCLM_apply, rbAppendCLM_apply]
  ext i
  refine Fin.addCases (motive := fun i =>
    Function.update (Fin.append β (fun _ : Fin 1 => z₀)) (Fin.last m) z i =
      Fin.append β (fun _ : Fin 1 => z) i) ?_ ?_ i
  · intro j
    have hne : Fin.castAdd 1 j ≠ Fin.last m := Fin.castSucc_ne_last j
    simp only [Function.update_of_ne hne, Fin.append_left]
  · intro j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    change Function.update (Fin.append β (fun _ : Fin 1 => z₀)) (Fin.last m) z (Fin.last m) =
      Fin.append β (fun _ : Fin 1 => z) (Fin.last m)
    simp [Fin.append_right_eq_snoc, Fin.snoc_last]

/-- A quantitative analytic implicit function theorem for one scalar equation:
on a polydisc where `f` is analytic and bounded by `B`, with a zero at `(β₀, z₀)`
and `|∂_z f| ≥ c` there, the root is analytic, unique and Lipschitz on balls of
radii depending only on `B`, `r`, `c`. -/
theorem exists_uniform_analytic_root (B r c : ℝ) (hB : 0 < B)
    (hr : 0 < r) (hc : 0 < c) :
    ∃ δ₁ δ₂ Lr : ℝ, 0 < δ₁ ∧ δ₁ ≤ r / 8 ∧ 0 < δ₂ ∧ δ₂ ≤ r / 8 ∧ 0 < Lr ∧
      ∀ {m : ℕ} (f : ComplexSpace (m + 1) → ℂ) (β₀ : ComplexSpace m) (z₀ : ℂ),
        (∀ β ∈ ball β₀ r, ∀ z ∈ ball z₀ r,
          AnalyticAt ℂ f (rbAppendCLM m (β, z))) →
        (∀ β ∈ ball β₀ r, ∀ z ∈ ball z₀ r,
          ‖f (rbAppendCLM m (β, z))‖ ≤ B) →
        f (rbAppendCLM m (β₀, z₀)) = 0 →
        c ≤ ‖deriv (fun z => f (rbAppendCLM m (β₀, z))) z₀‖ →
        ∃ R : ComplexSpace m → ℂ,
          AnalyticOnNhd ℂ R (ball β₀ δ₁) ∧
          ∀ β ∈ ball β₀ δ₁,
            R β ∈ ball z₀ δ₂ ∧
            f (rbAppendCLM m (β, R β)) = 0 ∧
            c / 2 ≤ ‖deriv (fun z => f (rbAppendCLM m (β, z))) (R β)‖ ∧
            (∀ z ∈ ball z₀ δ₂, f (rbAppendCLM m (β, z)) = 0 → z = R β) ∧
            ‖R β - z₀‖ ≤ Lr * ‖β - β₀‖ := by
  refine ⟨delta1 B r c, delta2 B r c, 16 * B / (r * c),
    delta1_pos B r c hB hr hc, min_le_left _ _, delta2_pos B r c hB hr hc,
    min_le_left _ _, ?_, ?_⟩
  · positivity
  · intro m f β₀ z₀ hFan hFbd hFzero hFderiv
    let F : ComplexSpace m → ℂ → ℂ := fun β z => f (rbAppendCLM m (β, z))
    have hF_an : AnalyticOnNhd ℂ (fun u : ComplexSpace m × ℂ => F u.1 u.2)
        (ball β₀ r ×ˢ ball z₀ r) := by
      intro u hu
      change AnalyticAt ℂ (fun u : ComplexSpace m × ℂ => f (rbAppendCLM m u)) u
      exact (hFan u.1 hu.1 u.2 hu.2).comp ((rbAppendCLM m).analyticAt u)
    have hF_bd : ∀ β ∈ ball β₀ r, ∀ z ∈ ball z₀ r, ‖F β z‖ ≤ B := hFbd
    have hF_zero : F β₀ z₀ = 0 := hFzero
    have hF_deriv : c ≤ ‖deriv (F β₀) z₀‖ := hFderiv
    let R : ComplexSpace m → ℂ := fun β =>
      if hβ : β ∈ ball β₀ (delta1 B r c) then
        ((exists_root_unique_on_ball hB hr hc hF_an hF_bd hF_zero hF_deriv hβ).1).choose
      else z₀
    have hR_spec : ∀ β, β ∈ ball β₀ (delta1 B r c) →
        R β ∈ ball z₀ (delta2 B r c) ∧ F β (R β) = 0 ∧
        c / 2 ≤ ‖deriv (F β) (R β)‖ ∧
        (∀ z ∈ ball z₀ (delta2 B r c), F β z = 0 → z = R β) ∧
        ‖R β - z₀‖ ≤ (16 * B / (r * c)) * ‖β - β₀‖ := by
      intro β hβ
      let ex := (exists_root_unique_on_ball hB hr hc hF_an hF_bd hF_zero hF_deriv hβ).1
      have hR_eq : R β = ex.choose := by
        dsimp [R, ex]
        simp [hβ]
      have hs := ex.choose_spec
      change (ex.choose ∈ ball z₀ (delta2 B r c) ∧ F β ex.choose = 0) ∧
        (∀ z, z ∈ ball z₀ (delta2 B r c) ∧ F β z = 0 → z = ex.choose) at hs
      have hbounds :=
        (exists_root_unique_on_ball hB hr hc hF_an hF_bd hF_zero hF_deriv hβ).2
          ex.choose hs.1.1 hs.1.2
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hR_eq]; exact hs.1.1
      · rw [hR_eq]; exact hs.1.2
      · rw [hR_eq]; exact hbounds.1
      · intro z hz hzero
        have hu := hs.2 z ⟨hz, hzero⟩
        exact hu.trans hR_eq.symm
      · rw [hR_eq]; exact hbounds.2
    have hR_an : AnalyticOnNhd ℂ R (ball β₀ (delta1 B r c)) := by
      intro β₁ hβ₁
      have hβ₁_r : β₁ ∈ ball β₀ r := by
        rw [mem_ball] at hβ₁ ⊢
        exact hβ₁.trans (delta1_lt B r c hr)
      set z₁ := R β₁
      have hz₁_data := hR_spec β₁ hβ₁
      have hz₁_ball : z₁ ∈ ball z₀ (delta2 B r c) := hz₁_data.1
      have hz₁_zero : F β₁ z₁ = 0 := hz₁_data.2.1
      have hz₁_deriv : c / 2 ≤ ‖deriv (F β₁) z₁‖ := hz₁_data.2.2.1
      have hz₁_r : z₁ ∈ ball z₀ r := by
        rw [mem_ball] at hz₁_ball ⊢
        exact hz₁_ball.trans (delta2_lt B r c hr)
      set u := rbAppendCLM m (β₁, z₁)
      have hlast : u (Fin.last m) = z₁ := by
        change rbAppendCLM m (β₁, z₁) (Fin.last m) = z₁
        rw [rbAppendCLM_apply]
        simp [Fin.append_right_eq_snoc, Fin.snoc_last]
      have hF_at : AnalyticAt ℂ f u := hFan β₁ hβ₁_r z₁ hz₁_r
      have hslice : (fun z => f (Function.update u (Fin.last m) z)) = F β₁ := by
        funext z
        rw [rbAppendCLM_update]
      have hstate_eq :
          fderiv ℂ f u (Pi.single (Fin.last m) (1 : ℂ)) = deriv (F β₁) z₁ := by
        have h := rb_fderiv_state f u (Fin.last m) hF_at.differentiableAt
        rw [hlast, hslice] at h
        exact h.symm
      have hstate_ne : fderiv ℂ f u (Pi.single (Fin.last m) (1 : ℂ)) ≠ 0 := by
        intro hzero'
        have : deriv (F β₁) z₁ = 0 := by rw [← hstate_eq, hzero']
        rw [this, norm_zero] at hz₁_deriv
        linarith
      obtain ⟨rootLoc, hrootLocAn, hrootLocAt, _, hrootLocEv⟩ :=
        rbAnalyticMovingRoot f (Fin.last m) u hF_at hz₁_zero hstate_ne
      have hrootLocAt' : rootLoc u = z₁ := by simpa [hlast] using hrootLocAt
      let lift : ComplexSpace m → ComplexSpace (m + 1) := fun β => rbAppendCLM m (β, z₁)
      have hliftAn : AnalyticAt ℂ lift β₁ := by
        have h := (rbAppendCLM m).analyticAt (β₁, z₁)
        have hcomp : AnalyticAt ℂ (fun β : ComplexSpace m => rbAppendCLM m (β, z₁)) β₁ :=
          AnalyticAt.comp₂ (h := fun p : ComplexSpace m × ℂ => rbAppendCLM m p)
            (f := fun β : ComplexSpace m => β) (g := fun _ => z₁) (x := β₁)
            h analyticAt_id analyticAt_const
        simpa [lift] using hcomp
      have hliftAt : lift β₁ = u := by rfl
      have hpsiAn : AnalyticAt ℂ (fun β => rootLoc (lift β)) β₁ :=
        AnalyticAt.comp (g := rootLoc) (f := lift) (x := β₁) hrootLocAn hliftAn
      have hpsiAt : rootLoc (lift β₁) = z₁ := by rw [hliftAt]; exact hrootLocAt'
      have hliftTendsto : Tendsto lift (𝓝 β₁) (𝓝 u) := by
        rw [← hliftAt]
        exact hliftAn.continuousAt.tendsto
      have hlocalZero : ∀ᶠ x in 𝓝 u,
          f (Function.update x (Fin.last m) (rootLoc x)) = 0 := hrootLocEv.mono fun x hx => hx.1
      have hpsiZero : ∀ᶠ β in 𝓝 β₁, F β (rootLoc (lift β)) = 0 := by
        filter_upwards [hliftTendsto.eventually hlocalZero] with β hβ
        simpa [F, lift, rbAppendCLM_update] using hβ
      have hpsiBall : ∀ᶠ β in 𝓝 β₁, rootLoc (lift β) ∈ ball z₀ (delta2 B r c) := by
        have hball : IsOpen (ball z₀ (delta2 B r c)) := isOpen_ball
        have hnear : z₁ ∈ ball z₀ (delta2 B r c) := hz₁_ball
        rw [← hrootLocAt'] at hnear
        exact hpsiAn.continuousAt (hball.mem_nhds hnear)
      have hdom : ∀ᶠ β in 𝓝 β₁, β ∈ ball β₀ (delta1 B r c) :=
        (isOpen_ball.mem_nhds hβ₁)
      have heq : R =ᶠ[𝓝 β₁] (fun β => rootLoc (lift β)) := by
        filter_upwards [hpsiZero, hpsiBall, hdom] with β hz hball hβ
        have hu := (hR_spec β hβ).2.2.2.1 (rootLoc (lift β)) hball hz
        exact hu.symm
      exact hpsiAn.congr (heq.mono fun β hb => hb.symm)
    refine ⟨R, hR_an, fun β hβ => ?_⟩
    have hspec := hR_spec β hβ
    exact ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2⟩

private def rbBaseParamCLM (k r : ℕ) :
    ComplexSpace (k + r + 1) →L[ℂ] ComplexSpace (k + r) :=
  ContinuousLinearMap.pi fun i =>
    Fin.addCases
      (motive := fun _ => ComplexSpace (k + r + 1) →L[ℂ] ℂ)
      (fun j => ContinuousLinearMap.proj (Fin.castAdd 1 (Fin.castAdd r j)))
      (fun j => ContinuousLinearMap.proj (Fin.castAdd 1 (Fin.natAdd k j))) i

private theorem rbBaseParamCLM_apply {k r : ℕ} (w : ComplexSpace (k + r + 1)) :
    rbBaseParamCLM k r w = Fin.append (argOrdC w) (argProfC w) := by
  funext i
  refine Fin.addCases (motive := fun i =>
    rbBaseParamCLM k r w i = Fin.append (argOrdC w) (argProfC w) i) ?_ ?_ i
  · intro j
    simp [rbBaseParamCLM, argOrdC, Fin.append_left]
  · intro j
    simp [rbBaseParamCLM, argProfC, Fin.append_right]

private theorem rb_norm_append_le {n p : ℕ} (a : ComplexSpace n) (b : ComplexSpace p) :
    ‖Fin.append a b‖ ≤ max ‖a‖ ‖b‖ := by
  refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))).2 fun i => ?_
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left]
    exact (norm_le_pi_norm a j).trans (le_max_left _ _)
  · simp only [Fin.append_right]
    exact (norm_le_pi_norm b j).trans (le_max_right _ _)

private theorem rb_append_sub_append {n p : ℕ} (a a' : ComplexSpace n) (b b' : ComplexSpace p) :
    Fin.append a b - Fin.append a' b' = Fin.append (a - a') (b - b') := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [Fin.append_left, Fin.append_right]

private theorem rb_param_ball_blocks {k r : ℕ} (ω₀ : Space k) {ρ : ℝ} (hρ : 0 < ρ)
    {β : ComplexSpace (k + r)}
    (hβ : β ∈ ball (Fin.append (complexify ω₀) (0 : ComplexSpace r)) ρ) :
    ‖(fun i : Fin k => β (Fin.castAdd r i)) - complexify ω₀‖ < ρ ∧
      ‖(fun j : Fin r => β (Fin.natAdd k j))‖ < ρ := by
  have hnorm : ‖β - Fin.append (complexify ω₀) (0 : ComplexSpace r)‖ < ρ := by
    rw [mem_ball, dist_eq_norm] at hβ
    exact hβ
  have hcoord : ∀ i : Fin (k + r), ‖(β - Fin.append (complexify ω₀) (0 : ComplexSpace r)) i‖ < ρ :=
    (pi_norm_lt_iff hρ).mp hnorm
  constructor
  · apply (pi_norm_lt_iff hρ).2
    intro i
    have hi := hcoord (Fin.castAdd r i)
    simpa [Pi.sub_apply, Fin.append_left] using hi
  · apply (pi_norm_lt_iff hρ).2
    intro j
    have hj := hcoord (Fin.natAdd k j)
    simpa [Pi.sub_apply, Fin.append_right] using hj

private theorem rb_baseParam_ball_of_baseBox {k r : ℕ} {ω₀ : Space k} {ρ : ℝ}
    (hρ : 0 < ρ) (w : ComplexSpace (k + r + 1)) (hw : w ∈ baseBoxC (r := r) (complexify ω₀) ρ) :
    rbBaseParamCLM k r w ∈ ball (Fin.append (complexify ω₀) (0 : ComplexSpace r)) ρ := by
  rw [mem_ball, dist_eq_norm]
  rw [rbBaseParamCLM_apply, rb_append_sub_append]
  calc ‖Fin.append (argOrdC w - complexify ω₀) (argProfC w - 0)‖
      = ‖Fin.append (argOrdC w - complexify ω₀) (argProfC w)‖ := by rw [sub_zero]
    _ ≤ max ‖argOrdC w - complexify ω₀‖ ‖argProfC w‖ := rb_norm_append_le _ _
    _ < ρ := max_lt_iff.mpr ⟨hw.1, hw.2⟩

private theorem rb_packed_mem_poly {k r : ℕ} {ω₀ : Space k} {ζ₀ : ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) {β : ComplexSpace (k + r)} {ζ : ℂ}
    (hβ : β ∈ ball (Fin.append (complexify ω₀) (0 : ComplexSpace r)) ρ)
    (hζ : ζ ∈ ball ζ₀ ρ) :
    rbAppendCLM (k + r) (β, ζ) ∈ polyC (complexify ω₀) ζ₀ ρ := by
  have hζ' : ‖ζ - ζ₀‖ < ρ := by
    rw [Metric.mem_ball, dist_eq_norm] at hζ
    exact hζ
  obtain ⟨hOrd, hProf⟩ := rb_param_ball_blocks ω₀ hρ hβ
  refine ⟨?_, ?_, ?_⟩
  · have heq : argOrdC (rbAppendCLM (k + r) (β, ζ)) =
        fun i : Fin k => β (Fin.castAdd r i) := by
      funext i
      simp [argOrdC, rbAppendCLM_apply, Fin.append_left]
    rw [heq]
    exact hOrd
  · have heq : argProfC (rbAppendCLM (k + r) (β, ζ)) =
        fun j : Fin r => β (Fin.natAdd k j) := by
      funext j
      simp [argProfC, rbAppendCLM_apply, Fin.append_left, Fin.append_right]
    rw [heq]
    exact hProf
  · have hlast : rbAppendCLM (k + r) (β, ζ) (Fin.last (k + r)) = ζ := by
      simp [rbAppendCLM_apply, Fin.append_right_eq_snoc, Fin.snoc_last]
    rw [hlast]
    exact hζ'

private theorem rb_param_blocks_eq {k r : ℕ} (w : ComplexSpace (k + r + 1)) :
    (fun i : Fin k => (rbBaseParamCLM k r w) (Fin.castAdd r i)) = argOrdC w ∧
      (fun j : Fin r => (rbBaseParamCLM k r w) (Fin.natAdd k j)) = argProfC w := by
  rw [rbBaseParamCLM_apply]
  constructor <;> funext i <;> simp [argOrdC, argProfC, Fin.append_left, Fin.append_right]

private theorem rbBaseParam_dropLast {k r : ℕ} (w : ComplexSpace (k + r + 1)) :
    rbBaseParamCLM k r w = fun i => w i.castSucc := by
  rw [rbBaseParamCLM_apply]
  funext i
  refine Fin.addCases (motive := fun i =>
    Fin.append (argOrdC w) (argProfC w) i = w i.castSucc) ?_ ?_ i
  · intro j
    simp only [Fin.append_left, argOrdC]
    exact congrArg w (show Fin.castAdd 1 (Fin.castAdd r j) = Fin.castSucc (Fin.castAdd r j) by
      apply Fin.ext
      rfl)
  · intro j
    simp only [Fin.append_right, argProfC]
    exact congrArg w (show Fin.castAdd 1 (Fin.natAdd k j) = Fin.castSucc (Fin.natAdd k j) by
      apply Fin.ext
      rfl)

private theorem rb_baseParam_state (k r : ℕ) (w : ComplexSpace (k + r + 1)) (z : ℂ) :
    rbAppendCLM (k + r) (rbBaseParamCLM k r w, z) = setStateC w z := by
  have hdrop := rbBaseParam_dropLast w
  rw [rbAppendCLM_apply]
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [setStateC, Fin.append_right_eq_snoc, Fin.snoc_last]
  · change (Fin.append (rbBaseParamCLM k r w) (fun _ : Fin 1 => z)) (Fin.castAdd 1 j) =
      Function.update w (Fin.last (k + r)) z (Fin.castAdd 1 j)
    rw [Fin.append_left, hdrop]
    have hidx : Fin.castAdd 1 j = Fin.castSucc j := by
      apply Fin.ext
      rfl
    rw [hidx, Function.update_of_ne (Fin.castSucc_ne_last j)]

private theorem rb_stateDeriv_pack {k r : ℕ} (E : BoundedAnalyticField (k + r + 1))
    (w : ComplexSpace (k + r + 1)) (z : ℂ) :
    stateDeriv E.value (setStateC w z) =
      deriv (fun t => E.value (rbAppendCLM (k + r) (rbBaseParamCLM k r w, t))) z := by
  unfold stateDeriv
  have hlast : (setStateC w z) (Fin.last (k + r)) = z := by simp [setStateC]
  have hslice : (fun t => E.value (setStateC (setStateC w z) t)) =
      fun t => E.value (rbAppendCLM (k + r) (rbBaseParamCLM k r w, t)) := by
    funext t
    have hupdate : setStateC (setStateC w z) t = setStateC w t := by
      ext i
      by_cases hi : i = Fin.last (k + r)
      · subst i; simp [setStateC]
      · simp [setStateC, hi]
    rw [hupdate, ← rb_baseParam_state]
  rw [hlast, hslice]

/-! Parameter vectors split into ordinary and profile blocks; the state is their single trailing coordinate. -/

private theorem rb_norm_conjC {n : ℕ} (w : ComplexSpace n) : ‖conjC w‖ = ‖w‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg w)).2
    intro i
    calc ‖conjC w i‖ = ‖w i‖ := by simp [conjC, Complex.norm_conj]
      _ ≤ ‖w‖ := norm_le_pi_norm w i
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (conjC w))).2
    intro i
    calc ‖w i‖ = ‖conjC w i‖ := by simp [conjC, Complex.norm_conj]
      _ ≤ ‖conjC w‖ := norm_le_pi_norm (conjC w) i

private theorem rb_conj_update {n : ℕ} (w : ComplexSpace n) (j : Fin n) (z : ℂ) :
    conjC (Function.update w j z) = Function.update (conjC w) j (star z) := by
  ext i
  by_cases hi : i = j
  · subst i
    simp [conjC]
  · simp [conjC, hi]

private theorem rb_stateLine_analyticAt {n : ℕ} (w : ComplexSpace n)
    (j : Fin n) (z : ℂ) :
    AnalyticAt ℂ (fun t : ℂ => Function.update w j t) z := by
  let e : ComplexSpace n := Pi.single j (1 : ℂ)
  have hscalar : AnalyticAt ℂ (fun t : ℂ => t - w j) z :=
    analyticAt_id.sub analyticAt_const
  have hline : AnalyticAt ℂ (fun t : ℂ => w + (t - w j) • e) z :=
    analyticAt_const.add (hscalar.smul analyticAt_const)
  have heq : (fun t : ℂ => w + (t - w j) • e) = fun t => Function.update w j t := by
    funext t
    ext i
    by_cases hi : i = j
    · subst i
      simp [e]
    · simp [e, hi]
  exact hline.congr (Filter.Eventually.of_forall fun t => congrFun heq t)

private theorem rb_hasDerivAt_star_conj {f : ℂ → ℂ} {x f' : ℂ}
    (hf : HasDerivAt f f' x) :
    HasDerivAt (fun z => star (f (star z))) (star f') (star x) := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have hf' : HasFDerivAt f (ContinuousLinearMap.toSpanSingleton ℂ f')
      ((starL ℂ).toContinuousLinearMap (star x)) := by
    simpa using hf.hasFDerivAt
  have hF := hf'.comp_semilinear
    (starL ℂ).toContinuousLinearMap (starL ℂ).toContinuousLinearMap
  convert! hF using 1
  ext z
  simp

/-- Step 1: the moving root. On the base box of radius `ρa ≤ ρ/8` the root
is within `Lr · max(‖ω - ω₀‖, ‖X‖) ≤ ρ/8` of `ζ₀`, unique within `ρu`,
and keeps half the margin; the transverse coefficient is bounded by `Kb`.
Source: 10-terminal.tex:196–206 (implicit function theorem with Cauchy bounds). -/
theorem exists_root_branch (D : ℕ) (M₀ ρ m : ℝ) (hM₀ : 0 < M₀) (hρ : 0 < ρ) (hm : 0 < m) :
    ∃ ρa ρu Lr Kb : ℝ, 0 < ρa ∧ ρa ≤ ρ / 8 ∧ 0 < ρu ∧ 0 < Lr ∧ Lr * ρa ≤ ρ / 8 ∧ 0 < Kb ∧
      ∀ (k r : ℕ), k + r + 1 ≤ D → ∀ (E : BoundedAnalyticField (k + r + 1)), E.bound ≤ M₀ →
      ∀ (ω₀ : Space k) (ζ₀ : ℝ), polyC (complexify ω₀) (ζ₀ : ℂ) ρ ⊆ E.domain →
        (∀ w ∈ polyC (complexify ω₀) (ζ₀ : ℂ) ρ, E.value (conjC w) = star (E.value w)) →
        E.value (mkArgC (complexify ω₀) 0 ζ₀) = 0 →
        m ≤ ‖stateDeriv E.value (mkArgC (complexify ω₀) 0 ζ₀)‖ →
        ∃ root : ComplexSpace (k + r + 1) → ℂ,
          (∀ w w', argOrdC w = argOrdC w' → argProfC w = argProfC w' → root w = root w') ∧
          AnalyticOnNhd ℂ root (baseBoxC (complexify ω₀) ρa) ∧
          (∀ w ∈ baseBoxC (complexify ω₀) ρa, E.value (setStateC w (root w)) = 0) ∧
          (∀ w ∈ baseBoxC (complexify ω₀) ρa, ‖root w - ζ₀‖ ≤
            Lr * max ‖argOrdC w - complexify ω₀‖ ‖argProfC w‖) ∧
          (∀ w ∈ baseBoxC (complexify ω₀) ρa, ∀ ζ : ℂ, ‖ζ - ζ₀‖ < ρu →
            E.value (setStateC w ζ) = 0 → ζ = root w) ∧
          (∀ w ∈ baseBoxC (complexify ω₀) ρa,
            m / 2 ≤ ‖stateDeriv E.value (setStateC w (root w))‖ ∧
              ‖stateDeriv E.value (setStateC w (root w))‖ ≤ Kb) ∧
          (∀ x : Space (k + r + 1), complexify x ∈ baseBoxC (complexify ω₀) ρa →
            (root (complexify x)).im = 0) ∧
          (∀ w w', argOrdC w = argOrdC w' → argProfC w = argProfC w' →
            stateDeriv E.value (setStateC w (root w)) = stateDeriv E.value (setStateC w' (root w'))) ∧
          AnalyticOnNhd ℂ (fun w => stateDeriv E.value (setStateC w (root w)))
            (baseBoxC (complexify ω₀) ρa) ∧
          (∀ x : Space (k + r + 1), complexify x ∈ baseBoxC (complexify ω₀) ρa →
            (stateDeriv E.value (setStateC (complexify x) (root (complexify x)))).im = 0) ∧
          (∀ w ∈ baseBoxC (complexify ω₀) ρa, conjC w ∈ baseBoxC (complexify ω₀) ρa ∧
            stateDeriv E.value (setStateC (conjC w) (root (conjC w))) =
              star (stateDeriv E.value (setStateC w (root w)))) := by
  classical
  obtain ⟨ρb, ρu, Lr, hρb, hρb8, hρu, hρu8, hLr, hrootGen⟩ :=
    exists_uniform_analytic_root M₀ ρ m hM₀ hρ hm
  let ρa : ℝ := min ρb (min (ρ / (8 * Lr)) (ρu / (2 * Lr)))
  let Kb : ℝ := 8 * M₀ / ρ
  have hρa : 0 < ρa := by
    dsimp [ρa]
    exact lt_min hρb (by positivity)
  have hρa_b : ρa ≤ ρb := min_le_left _ _
  have hρa_rad : ρa ≤ ρ / (8 * Lr) := (min_le_right _ _).trans (min_le_left _ _)
  have hρa_uni : ρa ≤ ρu / (2 * Lr) := (min_le_right _ _).trans (min_le_right _ _)
  have hρa_8 : ρa ≤ ρ / 8 := by
    calc ρa ≤ ρb := hρa_b
      _ ≤ ρ / 8 := hρb8
  have hLrρa : Lr * ρa ≤ ρ / 8 := by
    have hLr0 : 0 ≤ Lr := hLr.le
    calc Lr * ρa ≤ Lr * (ρ / (8 * Lr)) := mul_le_mul_of_nonneg_left hρa_rad hLr0
      _ = ρ / 8 := by field_simp [ne_of_gt hLr] <;> ring
  have hLrρu : Lr * ρa ≤ ρu / 2 := by
    calc Lr * ρa ≤ Lr * (ρu / (2 * Lr)) := mul_le_mul_of_nonneg_left hρa_uni hLr.le
      _ = ρu / 2 := by field_simp [ne_of_gt hLr] <;> ring
  have hKb : 0 < Kb := by dsimp [Kb]; positivity
  refine ⟨ρa, ρu, Lr, Kb, hρa, hρa_8, hρu, hLr, hLrρa, hKb, ?_⟩
  intro k r hk E hE ω₀ ζ₀ hpoly hconj hzero hmargin
  let β₀ : ComplexSpace (k + r) := Fin.append (complexify ω₀) (0 : ComplexSpace r)
  let β : ComplexSpace (k + r + 1) → ComplexSpace (k + r) := rbBaseParamCLM k r
  have hFan : ∀ (b : ComplexSpace (k + r)), b ∈ ball β₀ ρ →
      ∀ (z : ℂ), z ∈ ball (ζ₀ : ℂ) ρ →
      AnalyticAt ℂ E.value (rbAppendCLM (k + r) (b, z)) := by
    intro b hb z hz
    exact E.analytic _ (hpoly (rb_packed_mem_poly hρ hb hz))
  have hFbd : ∀ (b : ComplexSpace (k + r)), b ∈ ball β₀ ρ →
      ∀ (z : ℂ), z ∈ ball (ζ₀ : ℂ) ρ →
      ‖E.value (rbAppendCLM (k + r) (b, z))‖ ≤ M₀ := by
    intro b hb z hz
    calc ‖E.value (rbAppendCLM (k + r) (b, z))‖ ≤ E.bound :=
          E.bounded _ (hpoly (rb_packed_mem_poly hρ hb hz))
      _ ≤ M₀ := hE
  have hcenter : mkArgC (complexify ω₀) 0 ζ₀ =
      rbAppendCLM (k + r) (β₀, ζ₀) := by
    simp [β₀, rbAppendCLM_apply, mkArgC, Fin.append_left, Fin.append_right]
  have hFzero : E.value (rbAppendCLM (k + r) (β₀, ζ₀)) = 0 := by
    rw [← hcenter]
    exact hzero
  have hparamCenter : β (mkArgC (complexify ω₀) (0 : ComplexSpace r) ζ₀) = β₀ := by
    change rbBaseParamCLM k r (mkArgC (complexify ω₀) (0 : ComplexSpace r) ζ₀) = β₀
    have hOrd : argOrdC (mkArgC (complexify ω₀) (0 : ComplexSpace r) ζ₀) = complexify ω₀ := by
      funext i
      simp only [argOrdC, mkArgC]
      rw [Fin.append_left, Fin.append_left]
    have hProf : argProfC (mkArgC (complexify ω₀) (0 : ComplexSpace r) ζ₀) = 0 := by
      funext j
      simp only [argProfC, mkArgC]
      rw [Fin.append_left, Fin.append_right]
    rw [rbBaseParamCLM_apply, hOrd, hProf]
  have hstateCenter : stateDeriv E.value (mkArgC (complexify ω₀) (0 : ComplexSpace r) ζ₀) =
      deriv (fun z => E.value (rbAppendCLM (k + r) (β₀, z))) ζ₀ := by
    have h := rb_stateDeriv_pack E (mkArgC (complexify ω₀) (0 : ComplexSpace r) ζ₀) ζ₀
    have hset : setStateC (mkArgC (complexify ω₀) (0 : ComplexSpace r) ζ₀) ζ₀ =
        mkArgC (complexify ω₀) (0 : ComplexSpace r) ζ₀ := by
      ext i
      by_cases hi : i = Fin.last (k + r)
      · subst i
        simp [setStateC, mkArgC, Fin.append_right_eq_snoc, Fin.snoc_last]
      · simp [setStateC, hi]
    have hparam : rbBaseParamCLM k r (mkArgC (complexify ω₀) (0 : ComplexSpace r) ζ₀) = β₀ := by
      change β (mkArgC (complexify ω₀) (0 : ComplexSpace r) ζ₀) = β₀
      exact hparamCenter
    rw [hset, hparam] at h
    simpa [stateDeriv] using h
  have hFmargin : m ≤ ‖deriv (fun z => E.value (rbAppendCLM (k + r) (β₀, z))) ζ₀‖ := by
    rw [← hstateCenter]
    exact hmargin
  obtain ⟨R, hRan, hRspec⟩ :=
    hrootGen E.value β₀ (ζ₀ : ℂ) hFan hFbd hFzero hFmargin
  let root : ComplexSpace (k + r + 1) → ℂ := fun w =>
    if hw : β w ∈ ball β₀ ρa then R (β w) else ζ₀
  have hβbase : ∀ w, w ∈ baseBoxC (complexify ω₀) ρa → β w ∈ ball β₀ ρa :=
    fun w hw => rb_baseParam_ball_of_baseBox hρa w hw
  have hβbig : ∀ w, w ∈ baseBoxC (complexify ω₀) ρa → β w ∈ ball β₀ ρb := by
    intro w hw
    exact Metric.ball_subset_ball hρa_b (hβbase w hw)
  have hβρ : ∀ w, w ∈ baseBoxC (complexify ω₀) ρa → β w ∈ ball β₀ ρ := by
    intro w hw
    exact Metric.ball_subset_ball (hρb8.trans (by linarith)) (hβbig w hw)
  have hrootVal : ∀ w, w ∈ baseBoxC (complexify ω₀) ρa → root w = R (β w) := by
    intro w hw
    dsimp [root]
    rw [if_pos (hβbase w hw)]
  have hread : ∀ w w', argOrdC w = argOrdC w' → argProfC w = argProfC w' → root w = root w' := by
    intro w w' hOrd hProf
    have hβ : β w = β w' := by
      change rbBaseParamCLM k r w = rbBaseParamCLM k r w'
      rw [rbBaseParamCLM_apply, rbBaseParamCLM_apply, hOrd, hProf]
    dsimp [root]
    rw [hβ]
  have han : AnalyticOnNhd ℂ root (baseBoxC (complexify ω₀) ρa) := by
    intro w hw
    have hbw := hβbase w hw
    have hparamAt : AnalyticAt ℂ (fun v => β v) w := (rbBaseParamCLM k r).analyticAt w
    have hcomp : AnalyticAt ℂ (fun v => R (β v)) w :=
      AnalyticAt.comp (g := R) (f := fun v => β v) (x := w)
        (hRan (β w) (hβbig w hw)) hparamAt
    have hEv : ∀ᶠ v in 𝓝 w, β v ∈ ball β₀ ρa :=
      hparamAt.continuousAt (isOpen_ball.mem_nhds (hβbase w hw))
    have hEq : (fun v => R (β v)) =ᶠ[𝓝 w] root := by
      filter_upwards [hEv] with v hv
      dsimp [root]
      exact (if_pos hv).symm
    exact hcomp.congr hEq
  have hpack : ∀ (w : ComplexSpace (k + r + 1)) (z : ℂ),
      rbAppendCLM (k + r) (β w, z) = setStateC w z :=
    fun w z => rb_baseParam_state k r w z
  have hrootData : ∀ w, w ∈ baseBoxC (complexify ω₀) ρa →
      E.value (setStateC w (root w)) = 0 ∧
      ‖root w - ζ₀‖ ≤ Lr * max ‖argOrdC w - complexify ω₀‖ ‖argProfC w‖ ∧
      (∀ ζ : ℂ, ‖ζ - ζ₀‖ < ρu → E.value (setStateC w ζ) = 0 → ζ = root w) ∧
      m / 2 ≤ ‖stateDeriv E.value (setStateC w (root w))‖ ∧
      ‖stateDeriv E.value (setStateC w (root w))‖ ≤ Kb := by
    intro w hw
    have hbw := hβbig w hw
    have hspec := hRspec (β w) hbw
    have hroot := hrootVal w hw
    have hparamNorm : ‖β w - β₀‖ ≤ max ‖argOrdC w - complexify ω₀‖ ‖argProfC w‖ := by
      have hdiff : β w - β₀ =
          Fin.append (argOrdC w - complexify ω₀) (argProfC w) := by
        change rbBaseParamCLM k r w - Fin.append (complexify ω₀) (0 : ComplexSpace r) = _
        rw [rbBaseParamCLM_apply, rb_append_sub_append]
        simp
      rw [hdiff]
      exact rb_norm_append_le _ _
    have hrootPack : setStateC w (root w) = rbAppendCLM (k + r) (β w, R (β w)) := by
      calc setStateC w (root w) = rbAppendCLM (k + r) (β w, root w) := (hpack w (root w)).symm
        _ = rbAppendCLM (k + r) (β w, R (β w)) := by rw [hroot]
    have hrootEq : E.value (setStateC w (root w)) = 0 := by
      rw [hrootPack]
      exact hspec.2.1
    have hnear : ‖root w - ζ₀‖ ≤ Lr * max ‖argOrdC w - complexify ω₀‖ ‖argProfC w‖ := by
      rw [hroot]
      exact (hspec.2.2.2.2).trans
        (mul_le_mul_of_nonneg_left hparamNorm (le_of_lt hLr))
    have hUnique : ∀ ζ : ℂ, ‖ζ - ζ₀‖ < ρu →
        E.value (setStateC w ζ) = 0 → ζ = root w := by
      intro ζ hζ hzeroζ
      have hζball : ζ ∈ ball (ζ₀ : ℂ) ρu := by
        rw [Metric.mem_ball, dist_eq_norm]
        exact hζ
      have hzeroF : E.value (rbAppendCLM (k + r) (β w, ζ)) = 0 := by
        rw [hpack]
        exact hzeroζ
      have hu := (hspec.2.2.2.1 ζ hζball hzeroF)
      rw [hroot]
      exact hu
    have hstateEq := rb_stateDeriv_pack E w (root w)
    have hlower : m / 2 ≤ ‖stateDeriv E.value (setStateC w (root w))‖ := by
      rw [hstateEq, hroot]
      exact hspec.2.2.1
    have hSliceAn : AnalyticOnNhd ℂ
        (fun z => E.value (rbAppendCLM (k + r) (β w, z))) (ball (ζ₀ : ℂ) ρ) := by
      intro z hz
      have hpair : AnalyticAt ℂ (fun z : ℂ => rbAppendCLM (k + r) (β w, z)) z :=
        AnalyticAt.comp₂ ((rbAppendCLM (k + r)).analyticAt (β w, z))
          analyticAt_const analyticAt_id
      exact AnalyticAt.comp (g := E.value)
        (f := fun z : ℂ => rbAppendCLM (k + r) (β w, z)) (x := z)
        (hFan (β w) (hβρ w hw) z hz) hpair
    have hSliceBd : ∀ z ∈ ball (ζ₀ : ℂ) ρ,
        ‖E.value (rbAppendCLM (k + r) (β w, z))‖ ≤ E.bound := by
      intro z hz
      exact E.bounded _ (hpoly (rb_packed_mem_poly hρ (hβρ w hw) hz))
    have hrootClosed : root w ∈ closedBall (ζ₀ : ℂ) (ρ / 2) := by
      have hRnorm : ‖R (β w) - ζ₀‖ < ρu := by
        have hb : R (β w) ∈ ball (ζ₀ : ℂ) ρu := hspec.1
        rw [Metric.mem_ball, dist_eq_norm] at hb
        exact hb
      have hlt : ‖root w - ζ₀‖ < ρ / 2 := by
        calc ‖root w - ζ₀‖ = ‖R (β w) - ζ₀‖ := by rw [hroot]
          _ < ρu := hRnorm
          _ ≤ ρ / 8 := hρu8
          _ ≤ ρ / 2 := by linarith
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hlt.le
    have hupper0 := cauchy_deriv_bound hρ hSliceAn hSliceBd (root w) hrootClosed
    have hupper : ‖stateDeriv E.value (setStateC w (root w))‖ ≤ Kb := by
      rw [hroot] at hupper0
      rw [hstateEq, hroot]
      calc ‖deriv (fun z => E.value (rbAppendCLM (k + r) (β w, z))) (R (β w))‖
          ≤ 8 * E.bound / ρ := hupper0
        _ ≤ 8 * M₀ / ρ := by gcongr
        _ = Kb := rfl
    exact ⟨hrootEq, hnear, hUnique, hlower, hupper⟩
  have hconjBase : ∀ (w : ComplexSpace (k + r + 1)),
      w ∈ baseBoxC (complexify ω₀) ρa →
      conjC w ∈ baseBoxC (complexify ω₀) ρa := by
    intro w hw
    have hOrd : argOrdC (conjC w) - complexify ω₀ =
        conjC (argOrdC w - complexify ω₀) := by
      ext i
      simp [argOrdC, conjC, complexify]
    have hProf : argProfC (conjC w) = conjC (argProfC w) := by
      ext j
      simp [argProfC, conjC]
    refine ⟨?_, ?_⟩
    · rw [hOrd, rb_norm_conjC]
      exact hw.1
    · rw [hProf, rb_norm_conjC]
      exact hw.2
  have hrootNear8 : ∀ (w : ComplexSpace (k + r + 1)),
      w ∈ baseBoxC (complexify ω₀) ρa →
      ‖root w - ζ₀‖ ≤ ρ / 8 := by
    intro w hw
    have hm : max ‖argOrdC w - complexify ω₀‖ ‖argProfC w‖ ≤ ρa := max_le hw.1.le hw.2.le
    calc ‖root w - ζ₀‖ ≤ Lr * max ‖argOrdC w - complexify ω₀‖ ‖argProfC w‖ :=
          (hrootData w hw).2.1
      _ ≤ Lr * ρa := mul_le_mul_of_nonneg_left hm hLr.le
      _ ≤ ρ / 8 := hLrρa
  have hrootConj : ∀ (w : ComplexSpace (k + r + 1)),
      w ∈ baseBoxC (complexify ω₀) ρa →
      root (conjC w) = star (root w) := by
    intro w hw
    have hwbar := hconjBase w hw
    have hzball : root w ∈ ball (ζ₀ : ℂ) ρ := by
      rw [Metric.mem_ball, dist_eq_norm]
      calc ‖root w - ζ₀‖ ≤ ρ / 8 := hrootNear8 w hw
        _ < ρ := by linarith
    have hpolyw : setStateC w (root w) ∈ polyC (complexify ω₀) ζ₀ ρ := by
      rw [← hpack w (root w)]
      exact rb_packed_mem_poly hρ (hβρ w hw) hzball
    have hconjEq : conjC (setStateC w (root w)) =
        setStateC (conjC w) (star (root w)) := by
      simpa [setStateC] using rb_conj_update w (Fin.last (k + r)) (root w)
    have hzeroBar : E.value (setStateC (conjC w) (star (root w))) = 0 := by
      rw [← hconjEq]
      rw [hconj _ hpolyw, (hrootData w hw).1]
      simp
    have hrootUniq := (hrootData (conjC w) hwbar).2.2.1
    have hstarBall : star (root w) ∈ ball (ζ₀ : ℂ) ρu := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hstarDiff : star (root w) - (ζ₀ : ℂ) = star (root w - (ζ₀ : ℂ)) := by simp
      calc ‖star (root w) - (ζ₀ : ℂ)‖ = ‖root w - ζ₀‖ := by
            rw [hstarDiff]
            rw [norm_star]
        _ ≤ Lr * max ‖argOrdC w - complexify ω₀‖ ‖argProfC w‖ :=
            (hrootData w hw).2.1
        _ < Lr * ρa := mul_lt_mul_of_pos_left (max_lt_iff.mpr ⟨hw.1, hw.2⟩) hLr
        _ ≤ ρu / 2 := hLrρu
        _ < ρu := by linarith
    have hstarNorm : ‖star (root w) - (ζ₀ : ℂ)‖ < ρu := by
      rw [Metric.mem_ball, dist_eq_norm] at hstarBall
      exact hstarBall
    have hsame := hrootUniq (star (root w)) hstarNorm hzeroBar
    exact hsame.symm
  have hstateDerivConj : ∀ (w : ComplexSpace (k + r + 1)),
      w ∈ baseBoxC (complexify ω₀) ρa →
      stateDeriv E.value (setStateC (conjC w) (root (conjC w))) =
        star (stateDeriv E.value (setStateC w (root w))) := by
    intro w hw
    let z := root w
    let fSlice : ℂ → ℂ := fun t => E.value (setStateC w t)
    let gSlice : ℂ → ℂ := fun t => E.value (setStateC (conjC w) t)
    have hwbar := hconjBase w hw
    have hzbar : root (conjC w) = star z := hrootConj w hw
    have hβbarρ : β (conjC w) ∈ ball β₀ ρ := hβρ (conjC w) hwbar
    have hzρ : z ∈ ball (ζ₀ : ℂ) ρ := by
      rw [Metric.mem_ball, dist_eq_norm]
      calc ‖z - ζ₀‖ ≤ ρ / 8 := hrootNear8 w hw
        _ < ρ := by linarith
    have hzbarρ : star z ∈ ball (ζ₀ : ℂ) ρ := by
      rw [← hzbar, Metric.mem_ball, dist_eq_norm]
      calc ‖root (conjC w) - ζ₀‖ ≤ ρ / 8 := hrootNear8 (conjC w) hwbar
        _ < ρ := by linarith
    have hpolyPoint : setStateC w z ∈ polyC (complexify ω₀) ζ₀ ρ := by
      rw [← hpack w z]
      exact rb_packed_mem_poly hρ (hβρ w hw) hzρ
    have hpolyBar : setStateC (conjC w) (star z) ∈ polyC (complexify ω₀) ζ₀ ρ := by
      rw [← hpack (conjC w) (star z)]
      exact rb_packed_mem_poly hρ hβbarρ hzbarρ
    have hfieldDom : setStateC w z ∈ E.domain := hpoly hpolyPoint
    have hbarFieldDom : setStateC (conjC w) (star z) ∈ E.domain := hpoly hpolyBar
    have hfieldAt : AnalyticAt ℂ E.value (setStateC w z) := E.analytic _ hfieldDom
    have hbarFieldAt : AnalyticAt ℂ E.value (setStateC (conjC w) (star z)) :=
      E.analytic _ hbarFieldDom
    have hlineAt : AnalyticAt ℂ (fun t : ℂ => setStateC w t) z := by
      simpa [setStateC] using rb_stateLine_analyticAt w (Fin.last (k + r)) z
    have hbarLineAt : AnalyticAt ℂ (fun t : ℂ => setStateC (conjC w) t) (star z) := by
      simpa [setStateC] using rb_stateLine_analyticAt (conjC w) (Fin.last (k + r)) (star z)
    have hfAt : AnalyticAt ℂ fSlice z := by
      simpa [fSlice, Function.comp_def] using (AnalyticAt.comp (g := E.value)
        (f := fun t : ℂ => setStateC w t) (x := z) hfieldAt hlineAt)
    have hgAt : AnalyticAt ℂ gSlice (star z) := by
      simpa [gSlice, Function.comp_def] using (AnalyticAt.comp (g := E.value)
        (f := fun t : ℂ => setStateC (conjC w) t) (x := star z) hbarFieldAt hbarLineAt)
    have hReflection : gSlice =ᶠ[𝓝 (star z)] (fun t => star (fSlice (star t))) := by
      have hball : ball (star z) (ρ / 2) ∈ 𝓝 (star z) :=
        isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity))
      filter_upwards [hball] with t ht
      have htNorm : ‖t - star z‖ < ρ / 2 := by
        rw [Metric.mem_ball, dist_eq_norm] at ht
        exact ht
      have hstarDist : ‖star t - z‖ = ‖t - star z‖ := by
        have heq : star t - z = star (t - star z) := by simp
        rw [heq, norm_star]
      have hstateRoom : ‖star t - ζ₀‖ < ρ := by
        have heq : star t - (ζ₀ : ℂ) = (star t - z) + (z - ζ₀) := by abel
        rw [heq]
        calc ‖(star t - z) + (z - ζ₀)‖ ≤ ‖star t - z‖ + ‖z - ζ₀‖ := norm_add_le _ _
          _ < ρ / 2 + ρ / 8 := add_lt_add_of_lt_of_le (by rw [hstarDist]; exact htNorm)
            (hrootNear8 w hw)
          _ < ρ := by linarith
      have hstateMem : star t ∈ ball (ζ₀ : ℂ) ρ := by
        rw [Metric.mem_ball, dist_eq_norm]
        exact hstateRoom
      have hpPack := rb_packed_mem_poly hρ (hβρ w hw) hstateMem
      have hpState : setStateC w (star t) ∈ polyC (complexify ω₀) ζ₀ ρ := by
        rw [← hpack w (star t)]
        exact hpPack
      have hs := hconj (setStateC w (star t)) hpState
      have hcp : conjC (setStateC w (star t)) = setStateC (conjC w) t := by
        calc conjC (setStateC w (star t)) = setStateC (conjC w) (star (star t)) :=
              rb_conj_update w (Fin.last (k + r)) (star t)
          _ = setStateC (conjC w) t := by simp
      rw [hcp] at hs
      simpa [fSlice, gSlice] using hs
    have hReflectionDeriv :
        deriv (fun t => star (fSlice (star t))) (star z) = star (deriv fSlice z) := by
      have hfDeriv : HasDerivAt fSlice (deriv fSlice z) z := hfAt.differentiableAt.hasDerivAt
      exact (rb_hasDerivAt_star_conj hfDeriv).deriv
    have hstateF : stateDeriv E.value (setStateC w z) = deriv fSlice z := by
      simp [stateDeriv, fSlice, setStateC]
    have hstateBar : stateDeriv E.value (setStateC (conjC w) (star z)) =
        deriv gSlice (star z) := by
      simp [stateDeriv, gSlice, setStateC]
    rw [hzbar]
    calc stateDeriv E.value (setStateC (conjC w) (star z))
        = deriv gSlice (star z) := hstateBar
      _ = deriv (fun t => star (fSlice (star t))) (star z) := hReflection.deriv_eq
      _ = star (deriv fSlice z) := hReflectionDeriv
      _ = star (stateDeriv E.value (setStateC w z)) := by rw [hstateF]
  refine ⟨root, hread, han, ?rootEq, ?near, ?unique, ?margins,
    ?rootReal, ?stateRead, ?derivAnalytic, ?derivReal, ?conjSymm⟩
  · intro w hw
    exact (hrootData w hw).1
  · intro w hw
    exact (hrootData w hw).2.1
  · intro w hw ζ hζ hzeroζ
    exact (hrootData w hw).2.2.1 ζ hζ hzeroζ
  · intro w hw
    exact ⟨(hrootData w hw).2.2.2.1, (hrootData w hw).2.2.2.2⟩
  · intro x hx
    have hcx : conjC (complexify x) = complexify x := by
      ext i
      simp [conjC, complexify]
    have hfix := hrootConj (complexify x) hx
    rw [hcx] at hfix
    have him : (root (complexify x)).im = -(root (complexify x)).im := by
      simpa using congrArg Complex.im hfix
    linarith
  · intro w w' hOrd hProf
    have hβeq : β w = β w' := by
      change rbBaseParamCLM k r w = rbBaseParamCLM k r w'
      rw [rbBaseParamCLM_apply, rbBaseParamCLM_apply, hOrd, hProf]
    have hrootEq : root w = root w' := hread w w' hOrd hProf
    have hargEq : setStateC w (root w) = setStateC w' (root w') := by
      calc setStateC w (root w) = rbAppendCLM (k + r) (β w, root w) :=
            (hpack w (root w)).symm
        _ = rbAppendCLM (k + r) (β w', root w') := by rw [hβeq, hrootEq]
        _ = setStateC w' (root w') := hpack w' (root w')
    rw [hargEq]
  · intro w hw
    let p : ComplexSpace (k + r + 1) := setStateC w (root w)
    let j : Fin (k + r + 1) := Fin.last (k + r)
    have hrootBall : root w ∈ ball (ζ₀ : ℂ) ρ := by
      rw [Metric.mem_ball, dist_eq_norm]
      calc ‖root w - ζ₀‖ ≤ ρ / 8 := hrootNear8 w hw
        _ < ρ := by linarith
    have hpolyP : p ∈ polyC (complexify ω₀) ζ₀ ρ := by
      change setStateC w (root w) ∈ polyC (complexify ω₀) ζ₀ ρ
      rw [← hpack w (root w)]
      exact rb_packed_mem_poly hρ (hβρ w hw) hrootBall
    have hPdom : p ∈ E.domain := hpoly hpolyP
    have hArgEq : (fun v => setStateC v (root v)) = rbReplaceState j root := by
      funext v
      rfl
    have hArgAt : AnalyticAt ℂ (fun v => setStateC v (root v)) w := by
      rw [hArgEq]
      exact rbAnalyticAtReplaceState j root w (han w hw)
    let e : ComplexSpace (k + r + 1) := Pi.single j (1 : ℂ)
    let ev : (ComplexSpace (k + r + 1) →L[ℂ] ℂ) →L[ℂ] ℂ :=
      ContinuousLinearMap.apply ℂ ℂ e
    let J : ComplexSpace (k + r + 1) → ℂ := fun y => ev (fderiv ℂ E.value y)
    have hFderivAt : AnalyticAt ℂ (fderiv ℂ E.value) p :=
      (E.analytic p hPdom).fderiv
    have hEvalAt : AnalyticAt ℂ (fun L : ComplexSpace (k + r + 1) →L[ℂ] ℂ => ev L)
        (fderiv ℂ E.value p) := ev.analyticAt _
    have hJAt : AnalyticAt ℂ J p := by
      simpa [J, Function.comp_def] using hEvalAt.comp hFderivAt
    have hcomp : AnalyticAt ℂ (fun v => J (setStateC v (root v))) w :=
      AnalyticAt.comp (g := J) (f := fun v => setStateC v (root v)) (x := w) hJAt hArgAt
    have hdomEv : ∀ᶠ v in 𝓝 w, setStateC v (root v) ∈ E.domain :=
      hArgAt.continuousAt (E.domain_open.mem_nhds hPdom)
    have hEq : (fun v => J (setStateC v (root v))) =ᶠ[𝓝 w]
        (fun v => stateDeriv E.value (setStateC v (root v))) := by
      filter_upwards [hdomEv] with v hv
      have hdiff : DifferentiableAt ℂ E.value (setStateC v (root v)) :=
        (E.analytic _ hv).differentiableAt
      have hstate := rb_fderiv_state E.value (setStateC v (root v)) j hdiff
      simpa [J, ev, stateDeriv, setStateC, j] using hstate.symm
    exact hcomp.congr hEq
  · intro x hx
    have hcx : conjC (complexify x) = complexify x := by
      ext i
      simp [conjC, complexify]
    have hsymm := hstateDerivConj (complexify x) hx
    rw [hcx] at hsymm
    have him : (stateDeriv E.value
        (setStateC (complexify x) (root (complexify x)))).im =
          - (stateDeriv E.value
            (setStateC (complexify x) (root (complexify x)))).im := by
      simpa using congrArg Complex.im hsymm
    linarith
  · intro w hw
    exact ⟨hconjBase w hw, hstateDerivConj w hw⟩


end Hilbert16.BoxKernels
