import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Hilbert16.AdditiveA.ChargeCoreFraction
import Hilbert16.Blueprint.Controls
/-! # Coefficients of the formal inverse of a Gevrey perturbation of the identity -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint
open scoped BigOperators

private theorem inverseCoeff_analyticAt_iteratedDeriv {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℂ P] [CompleteSpace P] (Ω : Set (ℂ × P)) (hΩ : IsOpen Ω) (k : ℕ) :
    ∀ (H : ℂ × P → ℂ), AnalyticOnNhd ℂ H Ω → ∀ p₀ : P, ((0 : ℂ), p₀) ∈ Ω →
      AnalyticAt ℂ (fun p : P => iteratedDeriv k (fun s : ℂ => H (s, p)) 0) p₀ := by
  induction k with
  | zero =>
    intro H hH p₀ hp₀
    have h1 : AnalyticAt ℂ (fun p : P => ((0 : ℂ), p)) p₀ :=
      analyticAt_const.prod analyticAt_id
    have key : (fun p : P => iteratedDeriv 0 (fun s : ℂ => H (s, p)) 0) =
        fun p : P => H ((0 : ℂ), p) := by
      funext p
      simp
    rw [key]
    exact (hH _ hp₀).comp h1
  | succ k ih =>
    intro H hH p₀ hp₀
    have hDa : AnalyticOnNhd ℂ (fun q : ℂ × P => fderiv ℂ H q (1, 0)) Ω :=
      (ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : P))).comp_analyticOnNhd hH.fderiv
    have hopen : ∀ᶠ p in nhds p₀, ((0 : ℂ), p) ∈ Ω :=
      (hΩ.preimage (continuous_const.prodMk continuous_id)).mem_nhds hp₀
    have hev : (fun p : P => iteratedDeriv k (fun s : ℂ => fderiv ℂ H (s, p) (1, 0)) 0) =ᶠ[nhds p₀]
        (fun p : P => iteratedDeriv (k + 1) (fun s : ℂ => H (s, p)) 0) := by
      filter_upwards [hopen] with p hp
      have hd : deriv (fun s : ℂ => H (s, p)) =ᶠ[nhds (0 : ℂ)]
          (fun s : ℂ => fderiv ℂ H (s, p) (1, 0)) := by
        have hs : ∀ᶠ s in nhds (0 : ℂ), (s, p) ∈ Ω :=
          (hΩ.preimage (continuous_id.prodMk continuous_const)).mem_nhds hp
        filter_upwards [hs] with s hs
        have hH' : HasFDerivAt H (fderiv ℂ H (s, p)) (s, p) :=
          (hH (s, p) hs).differentiableAt.hasFDerivAt
        have hl : HasDerivAt (fun s : ℂ => ((s, p) : ℂ × P)) ((1 : ℂ), (0 : P)) s :=
          (hasDerivAt_id s).prodMk (hasDerivAt_const s p)
        exact (hH'.comp_hasDerivAt s hl).deriv
      rw [iteratedDeriv_succ']
      exact (hd.iteratedDeriv k).self_of_nhds.symm
    exact (ih _ hDa p₀ hp₀).congr hev

private theorem inverseCoeff_norm_deriv_le_half {F : ℂ → ℂ} {ρ B : ℝ} (hρ : 0 < ρ)
    (hd : DifferentiableOn ℂ F (Metric.ball 0 ρ)) (hB : ∀ w ∈ Metric.ball (0 : ℂ) ρ, ‖F w‖ ≤ B)
    {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) (ρ / 2)) :
    ‖deriv F u‖ ≤ 2 * B / ρ := by
  have hu' : ‖u‖ < ρ / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hu
  have hsub : Metric.closedBall u (ρ / 2) ⊆ Metric.ball 0 ρ := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    rw [Metric.mem_ball, dist_zero_right]
    have : ‖w‖ ≤ ‖u‖ + ‖w - u‖ := by
      have := norm_add_le (w - u) u
      simpa [sub_add_cancel, add_comm] using this
    linarith
  have hDC : DiffContOnCl ℂ F (Metric.ball u (ρ / 2)) := by
    refine ⟨?_, ?_⟩
    · exact hd.mono (fun w hw => hsub (Metric.ball_subset_closedBall hw))
    · exact (hd.mono (fun w hw => hsub (Metric.closure_ball_subset_closedBall hw))).continuousOn
  have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity : (0 : ℝ) < ρ / 2) hDC
    (fun z hz => hB z (hsub (Metric.sphere_subset_closedBall hz)))
  calc ‖deriv F u‖ ≤ B / (ρ / 2) := this
    _ = 2 * B / ρ := by field_simp

private theorem inverseCoeff_norm_sub_le_half {F : ℂ → ℂ} {ρ B : ℝ} (hρ : 0 < ρ)
    (hd : DifferentiableOn ℂ F (Metric.ball 0 ρ)) (hB : ∀ w ∈ Metric.ball (0 : ℂ) ρ, ‖F w‖ ≤ B)
    {a b : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) (ρ / 2)) (hb : b ∈ Metric.ball (0 : ℂ) (ρ / 2)) :
    ‖F a - F b‖ ≤ 2 * B / ρ * ‖a - b‖ := by
  have hdiff : ∀ u ∈ Metric.ball (0 : ℂ) (ρ / 2), DifferentiableAt ℂ F u := fun u hu =>
    hd.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by linarith) hu))
  exact Convex.norm_image_sub_le_of_norm_deriv_le hdiff
    (fun u hu => inverseCoeff_norm_deriv_le_half hρ hd hB hu) (convex_ball _ _) hb ha

private theorem inverseCoeff_norm_truncated_sub_le {F : ℕ → ℂ → ℂ} {ρ : ℝ} {B : ℕ → ℝ}
    (hρ : 0 < ρ) (hd : ∀ i, DifferentiableOn ℂ (F i) (Metric.ball 0 ρ))
    (hB : ∀ i, ∀ w ∈ Metric.ball (0 : ℂ) ρ, ‖F i w‖ ≤ B i)
    (hF0 : ∀ w ∈ Metric.ball (0 : ℂ) ρ, F 0 w = w) (s : ℂ) {J : ℕ} (hJ : 1 ≤ J)
    {a b : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) (ρ / 2)) (hb : b ∈ Metric.ball (0 : ℂ) (ρ / 2)) :
    ‖(∑ i ∈ Finset.range J, s ^ i * F i a) - (∑ i ∈ Finset.range J, s ^ i * F i b) - (a - b)‖ ≤
      (∑ i ∈ Finset.Ico 1 J, ‖s‖ ^ i * (2 * B i / ρ)) * ‖a - b‖ := by
  have hsplit : ∀ u ∈ Metric.ball (0 : ℂ) (ρ / 2),
      ∑ i ∈ Finset.range J, s ^ i * F i u = u + ∑ i ∈ Finset.Ico 1 J, s ^ i * F i u := by
    intro u hu
    have hu' : u ∈ Metric.ball (0 : ℂ) ρ := Metric.ball_subset_ball (by linarith) hu
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < J)]
    simp [hF0 u hu']
  calc ‖(∑ i ∈ Finset.range J, s ^ i * F i a) - (∑ i ∈ Finset.range J, s ^ i * F i b) - (a - b)‖
      = ‖∑ i ∈ Finset.Ico 1 J, s ^ i * (F i a - F i b)‖ := by
        rw [hsplit a ha, hsplit b hb]
        congr 1
        simp only [mul_sub, Finset.sum_sub_distrib]
        ring
    _ ≤ ∑ i ∈ Finset.Ico 1 J, ‖s ^ i * (F i a - F i b)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.Ico 1 J, ‖s‖ ^ i * (2 * B i / ρ * ‖a - b‖) := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left
          (inverseCoeff_norm_sub_le_half hρ (hd i) (hB i) ha hb) (by positivity)
    _ = (∑ i ∈ Finset.Ico 1 J, ‖s‖ ^ i * (2 * B i / ρ)) * ‖a - b‖ := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring

open Filter Topology in
private theorem inverseCoeff_iteratedDeriv_eq_zero {f : ℂ → ℂ} {R δ K : ℝ} {M : ℕ} (hR : 0 < R)
    (hd : DifferentiableOn ℂ f (Metric.ball 0 R)) (hδ : 0 < δ) (hδR : δ ≤ R)
    (hK : ∀ z : ℂ, ‖z‖ < δ → ‖f z‖ ≤ K * ‖z‖ ^ M) {k : ℕ} (hk : k < M) :
    iteratedDeriv k f 0 = 0 := by
  have hbound : ∀ r : ℝ, 0 < r → r < δ →
      ‖iteratedDeriv k f 0‖ ≤ (k.factorial : ℝ) * K * r ^ (M - k) := by
    intro r hr hrδ
    have hrR : r < R := lt_of_lt_of_le hrδ hδR
    have hDC : DiffContOnCl ℂ f (Metric.ball 0 r) := by
      refine ⟨hd.mono (Metric.ball_subset_ball hrR.le), ?_⟩
      exact (hd.mono (fun w hw => Metric.closedBall_subset_ball hrR
        (Metric.closure_ball_subset_closedBall hw))).continuousOn
    have hC : ∀ z ∈ Metric.sphere (0 : ℂ) r, ‖f z‖ ≤ K * r ^ M := by
      intro z hz
      have hzn : ‖z‖ = r := by simpa using hz
      have h1 := hK z (by rw [hzn]; exact hrδ)
      rw [hzn] at h1
      exact h1
    have h2 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr hDC hC
    have hpow : r ^ M / r ^ k = r ^ (M - k) := by
      rw [pow_sub₀ _ hr.ne' hk.le, div_eq_mul_inv]
    have he : (k.factorial : ℝ) * (K * r ^ M) / r ^ k =
        (k.factorial : ℝ) * K * r ^ (M - k) := by
      rw [← hpow]
      ring
    rw [he] at h2
    exact h2
  have hlim : Filter.Tendsto (fun r : ℝ => (k.factorial : ℝ) * K * r ^ (M - k))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hc : Continuous (fun r : ℝ => (k.factorial : ℝ) * K * r ^ (M - k)) := by fun_prop
    have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have hMk : M - k ≠ 0 := by omega
    simpa [zero_pow hMk] using h0
  have hnorm : ‖iteratedDeriv k f 0‖ ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    exact hbound r hr.1 hr.2
  exact norm_le_zero_iff.mp hnorm

open Metric Finset in
private theorem inverseCoeff_norm_taylor_tail_le {f : ℂ → ℂ} {R r M : ℝ} {z : ℂ} {J : ℕ}
    (hr : 0 < r) (hrR : r < R) (hd : DifferentiableOn ℂ f (ball 0 R)) (hM : 0 ≤ M)
    (hC : ∀ w ∈ sphere (0 : ℂ) r, ‖f w‖ ≤ M) (hz : ‖z‖ ≤ r / 2) :
    ‖f z - ∑ k ∈ range J, (k.factorial : ℂ)⁻¹ * z ^ k * iteratedDeriv k f 0‖ ≤
      2 * M * (‖z‖ / r) ^ J := by
  have hDC : DiffContOnCl ℂ f (ball 0 r) := by
    refine ⟨hd.mono (ball_subset_ball hrR.le), ?_⟩
    exact (hd.mono (fun w hw => closedBall_subset_ball hrR
      (Metric.closure_ball_subset_closedBall hw))).continuousOn
  have hzR : z ∈ ball (0 : ℂ) R := by
    rw [mem_ball, dist_zero_right]
    linarith
  have hs := Complex.hasSum_taylorSeries_on_ball hd hzR
  have hs' : HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ * z ^ n * iteratedDeriv n f 0) (f z) := by
    convert hs using 1
    funext n
    simp only [smul_eq_mul, sub_zero]
    ring
  have hs2 := (hasSum_nat_add_iff' J).mpr hs'
  set q : ℝ := ‖z‖ / r with hq
  have hq0 : 0 ≤ q := div_nonneg (norm_nonneg z) hr.le
  have hq1 : q ≤ 1 / 2 := by
    rw [hq, div_le_iff₀ hr]
    linarith
  have hterm : ∀ n : ℕ, ‖(n.factorial : ℂ)⁻¹ * z ^ n * iteratedDeriv n f 0‖ ≤ M * q ^ n := by
    intro n
    have hx := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hDC hC
    have hfac0 : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have hr0 : r ≠ 0 := hr.ne'
    rw [norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_natCast, hq, div_pow]
    calc (n.factorial : ℝ)⁻¹ * ‖z‖ ^ n * ‖iteratedDeriv n f 0‖
        ≤ (n.factorial : ℝ)⁻¹ * ‖z‖ ^ n * ((n.factorial : ℝ) * M / r ^ n) :=
          mul_le_mul_of_nonneg_left hx (by positivity)
      _ = M * (‖z‖ ^ n / r ^ n) := by
          field_simp
  have hgeom : HasSum (fun n : ℕ => M * q ^ J * q ^ n) (M * q ^ J * (1 - q)⁻¹) :=
    (hasSum_geometric_of_lt_one hq0 (by linarith)).mul_left _
  have hbd : ‖∑' n : ℕ, (((n + J).factorial : ℂ))⁻¹ * z ^ (n + J) * iteratedDeriv (n + J) f 0‖
      ≤ M * q ^ J * (1 - q)⁻¹ := by
    apply tsum_of_norm_bounded hgeom
    intro n
    calc _ ≤ M * q ^ (n + J) := hterm (n + J)
      _ = M * q ^ J * q ^ n := by rw [pow_add]; ring
  have key : f z - ∑ k ∈ range J, (k.factorial : ℂ)⁻¹ * z ^ k * iteratedDeriv k f 0 =
      ∑' n : ℕ, (((n + J).factorial : ℂ))⁻¹ * z ^ (n + J) * iteratedDeriv (n + J) f 0 :=
    hs2.tsum_eq.symm
  rw [key]
  have h12 : (1 - q)⁻¹ ≤ 2 := by
    have hpos : 0 < 1 - q := by linarith
    rw [inv_eq_one_div, div_le_iff₀ hpos]
    linarith
  calc _ ≤ M * q ^ J * (1 - q)⁻¹ := hbd
    _ ≤ M * q ^ J * 2 := mul_le_mul_of_nonneg_left h12 (mul_nonneg hM (pow_nonneg hq0 J))
    _ = 2 * M * q ^ J := by ring

private theorem inverseCoeff_factorial_norm_pow_le {J k : ℕ} {c₀ x : ℝ} (hJ : 0 < J)
    (hk : k ≤ J) (hx : 0 ≤ x) (hxc : (J : ℝ) * x ≤ c₀) : x ^ k * (k.factorial : ℝ) ≤ c₀ ^ k := by
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hc0 : 0 ≤ c₀ := le_trans (mul_nonneg hJr.le hx) hxc
  have h1 : x ≤ c₀ / J := by
    rw [le_div_iff₀ hJr]
    linarith [mul_comm x (J : ℝ)]
  have h2 : x ^ k ≤ (c₀ / J) ^ k := pow_le_pow_left₀ hx h1 k
  have h3 : (k.factorial : ℝ) ≤ (J : ℝ) ^ k := by
    exact_mod_cast (Nat.factorial_le_pow k).trans (Nat.pow_le_pow_left hk k)
  calc x ^ k * (k.factorial : ℝ) ≤ (c₀ / J) ^ k * (J : ℝ) ^ k :=
        mul_le_mul h2 h3 (Nat.cast_nonneg _) (pow_nonneg (div_nonneg hc0 hJr.le) k)
    _ = c₀ ^ k := by rw [← mul_pow, div_mul_cancel₀ c₀ hJr.ne']

private theorem inverseCoeff_geom_Ico_le {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2) (J : ℕ) :
    ∑ k ∈ Finset.Ico 1 J, q ^ k ≤ 2 * q := by
  have key : ∀ m : ℕ, ∑ k ∈ Finset.Ico 1 (m + 1), q ^ k ≤ 2 * q - 2 * q ^ (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1)]
      have hp : q ^ (m + 1 + 1) ≤ q ^ (m + 1) / 2 := by
        rw [pow_succ q (m + 1)]
        nlinarith [pow_nonneg hq0 (m + 1)]
      linarith
  rcases Nat.eq_zero_or_pos J with hJ | hJ
  · subst hJ
    rw [Finset.Ico_eq_empty_of_le (by omega : (0 : ℕ) ≤ 1), Finset.sum_empty]
    linarith
  · have h := key (J - 1)
    rw [show J - 1 + 1 = J by omega] at h
    linarith [pow_nonneg hq0 J]

private theorem inverseCoeff_value_at_zero {T : ℕ → ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (h0 : ∀ u ∈ Metric.ball (0 : ℂ) ρ, T 0 u = u) {J : ℕ} (hJ : 1 ≤ J) (w v : ℂ)
    (hn : ‖w‖ < ρ) (he : ∑ i ∈ Finset.range J, (0 : ℂ) ^ i * T i w = v) : w = v := by
  have hw : w ∈ Metric.ball (0 : ℂ) ρ := by rw [Metric.mem_ball, dist_zero_right]; exact hn
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < J)] at he
  have hz : ∑ i ∈ Finset.Ico (0 + 1) J, (0 : ℂ) ^ i * T i w = 0 :=
    Finset.sum_eq_zero (fun i hi => by
      rw [Finset.mem_Ico] at hi
      rw [zero_pow (by omega), zero_mul])
  rw [hz, add_zero, pow_zero, one_mul, h0 w hw] at he
  exact he


open Filter Topology in
private theorem inverseCoeff_truncations_eq {T : ℕ → ℂ → ℂ} {ρ C c₁ : ℝ} (v : ℂ) (hρ : 0 < ρ)
    (hC : 1 ≤ C) (hc₁ : 0 < c₁) (hT : ∀ i, DifferentiableOn ℂ (T i) (Metric.ball 0 ρ))
    (hbd : ∀ i, ∀ u ∈ Metric.ball (0 : ℂ) ρ, ‖T i u‖ ≤ C ^ (i + 1) * (i.factorial : ℝ))
    (h0 : ∀ u ∈ Metric.ball (0 : ℂ) ρ, T 0 u = u)
    {N M : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) (A B : ℂ → ℂ)
    (hAd : DifferentiableOn ℂ A (Metric.ball 0 (c₁ / N)))
    (hBd : DifferentiableOn ℂ B (Metric.ball 0 (c₁ / M)))
    (hAn : ∀ s : ℂ, (N : ℝ) * ‖s‖ < c₁ → ‖A s‖ < ρ / 2)
    (hBn : ∀ s : ℂ, (M : ℝ) * ‖s‖ < c₁ → ‖B s‖ < ρ / 2)
    (hAe : ∀ s : ℂ, (N : ℝ) * ‖s‖ < c₁ → ∑ i ∈ Finset.range N, s ^ i * T i (A s) = v)
    (hBe : ∀ s : ℂ, (M : ℝ) * ‖s‖ < c₁ → ∑ i ∈ Finset.range M, s ^ i * T i (B s) = v)
    {k : ℕ} (hk : k < M) : iteratedDeriv k A 0 = iteratedDeriv k B 0 := by
  have hC0 : 0 ≤ C := by linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hNM : (M : ℝ) ≤ N := by exact_mod_cast hMN
  set Bs : ℝ := ∑ i ∈ Finset.Ico 1 M, 2 * (C ^ (i + 1) * (i.factorial : ℝ)) / ρ with hBs
  set K0 : ℝ := ∑ i ∈ Finset.Ico M N, C ^ (i + 1) * (i.factorial : ℝ) with hK0
  have hBs0 : 0 ≤ Bs := by
    apply Finset.sum_nonneg
    intro i _
    exact div_nonneg (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hC0 _) (Nat.cast_nonneg _)))
      hρ.le
  set δ : ℝ := min (1 / (2 * (Bs + 1))) (c₁ / ((N : ℝ) + 1)) with hδ
  have hδpos : 0 < δ := lt_min (div_pos one_pos (by linarith)) (div_pos hc₁ (by linarith))
  have hδ1 : δ ≤ 1 / (2 * (Bs + 1)) := min_le_left _ _
  have hδ2 : δ ≤ c₁ / ((N : ℝ) + 1) := min_le_right _ _
  have hsmall : ∀ s : ℂ, ‖s‖ < δ → ‖s‖ * (Bs + 1) ≤ 1 / 2 := by
    intro s hs
    have h1 : ‖s‖ ≤ 1 / (2 * (Bs + 1)) := le_trans hs.le hδ1
    rw [le_div_iff₀ (by linarith)] at h1
    linarith
  have hNs : ∀ s : ℂ, ‖s‖ < δ → (N : ℝ) * ‖s‖ < c₁ := by
    intro s hs
    have h1 : ‖s‖ < c₁ / ((N : ℝ) + 1) := lt_of_lt_of_le hs hδ2
    rw [lt_div_iff₀ (by linarith)] at h1
    nlinarith [norm_nonneg s]
  have hMs : ∀ s : ℂ, ‖s‖ < δ → (M : ℝ) * ‖s‖ < c₁ := by
    intro s hs
    have h1 := hNs s hs
    have h2 := mul_le_mul_of_nonneg_right hNM (norm_nonneg s)
    linarith
  have hδR : δ ≤ c₁ / N :=
    le_trans hδ2 (div_le_div_of_nonneg_left hc₁.le hNpos (by linarith))
  have hest : ∀ s : ℂ, ‖s‖ < δ → ‖A s - B s‖ ≤ 2 * K0 * ‖s‖ ^ M := by
    intro s hs
    have hsN := hNs s hs
    have hsM := hMs s hs
    have hsm := hsmall s hs
    have hs1 : ‖s‖ ≤ 1 := by nlinarith [norm_nonneg s]
    have ha : A s ∈ Metric.ball (0 : ℂ) (ρ / 2) := by
      rw [Metric.mem_ball, dist_zero_right]; exact hAn s hsN
    have hb : B s ∈ Metric.ball (0 : ℂ) (ρ / 2) := by
      rw [Metric.mem_ball, dist_zero_right]; exact hBn s hsM
    have hae := hAe s hsN
    have hbe := hBe s hsM
    have haρ : A s ∈ Metric.ball (0 : ℂ) ρ := Metric.ball_subset_ball (by linarith) ha
    set a := A s with ha_def
    set b := B s with hb_def
    have hlip := inverseCoeff_norm_truncated_sub_le hρ hT hbd h0 s hM ha hb
    have hε : (∑ i ∈ Finset.Ico 1 M, ‖s‖ ^ i * (2 * (C ^ (i + 1) * (i.factorial : ℝ)) / ρ)) ≤
        1 / 2 := by
      have h1 : (∑ i ∈ Finset.Ico 1 M, ‖s‖ ^ i * (2 * (C ^ (i + 1) * (i.factorial : ℝ)) / ρ)) ≤
          ∑ i ∈ Finset.Ico 1 M, ‖s‖ * (2 * (C ^ (i + 1) * (i.factorial : ℝ)) / ρ) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [Finset.mem_Ico] at hi
        refine mul_le_mul_of_nonneg_right ?_
          (div_nonneg (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hC0 _) (Nat.cast_nonneg _)))
            hρ.le)
        exact pow_le_of_le_one (norm_nonneg s) hs1 (by omega)
      have h2 : ∑ i ∈ Finset.Ico 1 M, ‖s‖ * (2 * (C ^ (i + 1) * (i.factorial : ℝ)) / ρ) =
          ‖s‖ * Bs := by
        rw [hBs, Finset.mul_sum]
      nlinarith [norm_nonneg s]
    set R : ℂ := ∑ i ∈ Finset.Ico M N, s ^ i * T i a with hR
    have hRsplit : (∑ i ∈ Finset.range M, s ^ i * T i a) + R = v := by
      rw [← hae]
      exact Finset.sum_range_add_sum_Ico (fun i => s ^ i * T i a) hMN
    set X : ℂ := (∑ i ∈ Finset.range M, s ^ i * T i a) - (∑ i ∈ Finset.range M, s ^ i * T i b)
      with hXdef
    have hX : X = -R := by
      rw [hXdef, hbe]
      linear_combination hRsplit
    have hXY : ‖a - b‖ ≤ ‖X‖ + ‖X - (a - b)‖ := by
      have e : a - b = X - (X - (a - b)) := by ring
      calc ‖a - b‖ = ‖X - (X - (a - b))‖ := by rw [← e]
        _ ≤ ‖X‖ + ‖X - (a - b)‖ := norm_sub_le _ _
    have hXR : ‖X‖ = ‖R‖ := by rw [hX, norm_neg]
    have hlip' : ‖X - (a - b)‖ ≤ 1 / 2 * ‖a - b‖ := by
      calc ‖X - (a - b)‖ ≤ (∑ i ∈ Finset.Ico 1 M, ‖s‖ ^ i * (2 * (C ^ (i + 1) * (i.factorial : ℝ)) / ρ)) * ‖a - b‖ := hlip
        _ ≤ 1 / 2 * ‖a - b‖ := mul_le_mul_of_nonneg_right hε (norm_nonneg _)
    have hab : ‖a - b‖ ≤ 2 * ‖R‖ := by linarith
    have hRbd : ‖R‖ ≤ ‖s‖ ^ M * K0 := by
      rw [hR, hK0, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      rw [Finset.mem_Ico] at hi
      rw [norm_mul, norm_pow]
      have hTb := hbd i a haρ
      have hpow : ‖s‖ ^ i ≤ ‖s‖ ^ M := pow_le_pow_of_le_one (norm_nonneg s) hs1 hi.1
      exact mul_le_mul hpow hTb (norm_nonneg _) (pow_nonneg (norm_nonneg s) _)
    calc ‖A s - B s‖ = ‖a - b‖ := rfl
      _ ≤ 2 * ‖R‖ := hab
      _ ≤ 2 * (‖s‖ ^ M * K0) := by linarith [hRbd]
      _ = 2 * K0 * ‖s‖ ^ M := by ring
  have hdiffAB : DifferentiableOn ℂ (A - B) (Metric.ball 0 (c₁ / N)) :=
    hAd.sub (hBd.mono (Metric.ball_subset_ball (div_le_div_of_nonneg_left hc₁.le hMpos hNM)))
  have hvan := inverseCoeff_iteratedDeriv_eq_zero (f := A - B) (R := c₁ / N) (δ := δ)
    (K := 2 * K0) (M := M) (div_pos hc₁ hNpos) hdiffAB hδpos hδR
    (fun z hz => hest z hz) hk
  have hA0 : ContDiffAt ℂ k A 0 :=
    (hAd.analyticAt (Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self (div_pos hc₁ hNpos)))).contDiffAt
  have hB0 : ContDiffAt ℂ k B 0 :=
    (hBd.analyticAt (Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self (div_pos hc₁ hMpos)))).contDiffAt
  have hsub := iteratedDeriv_sub hA0 hB0
  rw [hvan] at hsub
  exact sub_eq_zero.mp hsub.symm

open Metric Finset in
private theorem inverseCoeff_truncation {T : ℕ → ℂ → ℂ} {ρ C c₁ : ℝ} (v : ℂ) (hρ : 0 < ρ)
    (hC : 1 ≤ C) (hc₁ : 0 < c₁) (hT : ∀ i, DifferentiableOn ℂ (T i) (ball 0 ρ))
    (hbd : ∀ i, ∀ u ∈ ball (0 : ℂ) ρ, ‖T i u‖ ≤ C ^ (i + 1) * (i.factorial : ℝ))
    (h0 : ∀ u ∈ ball (0 : ℂ) ρ, T 0 u = u) (hv : ‖v‖ < ρ / 4)
    {J : ℕ} (hJ : 1 ≤ J) (Wf : ℂ → ℂ)
    (hWd : DifferentiableOn ℂ Wf (ball 0 (c₁ / J)))
    (hWn : ∀ z : ℂ, (J : ℝ) * ‖z‖ < c₁ → ‖Wf z‖ < ρ / 2)
    (hWe : ∀ z : ℂ, (J : ℝ) * ‖z‖ < c₁ → ∑ i ∈ range J, z ^ i * T i (Wf z) = v)
    {c₀ : ℝ} (hc₀ : c₀ ≤ c₁ / 32) (hc₀' : c₀ ≤ ρ / (32 * C ^ 2)) (hc₀'' : c₀ ≤ 1 / (2 * C))
    {s : ℂ} (hs : (J : ℝ) * ‖s‖ ≤ c₀) :
    ‖∑ k ∈ range J, s ^ k * ((k.factorial : ℂ)⁻¹ * iteratedDeriv k Wf 0)‖ < ρ / 2 ∧
    ‖∑ i ∈ range J, s ^ i * T i (∑ k ∈ range J, s ^ k * ((k.factorial : ℂ)⁻¹ * iteratedDeriv k Wf 0))
        - v‖ ≤ 2 * ρ * ((2 * (J : ℝ) / c₁) * ‖s‖) ^ J := by
  have hC0 : 0 < C := by linarith
  have hJpos : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hJ0 : J ≠ 0 := by omega
  have hnorm0 : 0 ≤ ‖s‖ := norm_nonneg s
  have hc0 : 0 ≤ c₀ := le_trans (mul_nonneg hJpos.le hnorm0) hs
  have hsc1 : (J : ℝ) * ‖s‖ < c₁ := by linarith
  have hW0n : ‖Wf 0‖ < ρ := by
    have := hWn 0 (by simpa using hc₁)
    linarith
  have hW0 : Wf 0 = v :=
    inverseCoeff_value_at_zero hρ h0 hJ (Wf 0) v hW0n (hWe 0 (by simpa using hc₁))
  have hCc : C * c₀ ≤ 1 / 2 := by
    have h := (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * C)).mp hc₀''
    nlinarith
  have hC2 : 32 * C ^ 2 * c₀ ≤ ρ := by
    have h := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 32) (pow_pos hC0 2))).mp hc₀'
    nlinarith
  have hCcpos : 0 ≤ C * c₀ := mul_nonneg hC0.le hc0
  -- Taylor remainder of the function on the disc of radius `c₁ / J`
  set r : ℝ := c₁ / (2 * J) with hr_def
  have hrpos : 0 < r := div_pos hc₁ (by linarith)
  have hrR : r < c₁ / J := by
    rw [hr_def, div_lt_div_iff₀ (by linarith) hJpos]
    nlinarith
  have hCr : ∀ w ∈ sphere (0 : ℂ) r, ‖Wf w‖ ≤ ρ / 2 := by
    intro w hw
    rw [mem_sphere_zero_iff_norm] at hw
    apply le_of_lt
    apply hWn
    rw [hw, hr_def]
    have e : (J : ℝ) * (c₁ / (2 * J)) = c₁ / 2 := by field_simp
    rw [e]
    linarith
  have hz : ‖s‖ ≤ r / 2 := by
    rw [hr_def, div_div, le_div_iff₀ (by linarith)]
    nlinarith
  have htail := inverseCoeff_norm_taylor_tail_le (f := Wf) (R := c₁ / J) (r := r) (z := s)
    (J := J) hrpos hrR hWd (by linarith) hCr hz
  set S : ℂ := ∑ k ∈ range J, s ^ k * ((k.factorial : ℂ)⁻¹ * iteratedDeriv k Wf 0) with hS
  have hSeq : S = ∑ k ∈ range J, (k.factorial : ℂ)⁻¹ * s ^ k * iteratedDeriv k Wf 0 :=
    Finset.sum_congr rfl (fun k _ => by ring)
  rw [← hSeq] at htail
  set q2 : ℝ := (2 * (J : ℝ) / c₁) * ‖s‖ with hq2
  have hdiv : ‖s‖ / r = q2 := by
    rw [hr_def, hq2]
    field_simp
  rw [hdiv] at htail
  have hq2nonneg : 0 ≤ q2 := mul_nonneg (div_nonneg (by linarith) hc₁.le) hnorm0
  have hq2le : q2 ≤ 1 / 16 := by
    rw [hq2, div_mul_eq_mul_div, div_le_iff₀ hc₁]
    linarith
  have hqJ : q2 ^ J ≤ 1 / 16 := le_trans (pow_le_of_le_one hq2nonneg (by linarith) hJ0) hq2le
  have htailb : ‖Wf s - S‖ ≤ ρ * q2 ^ J := by
    refine htail.trans (le_of_eq ?_)
    ring
  have htailsmall : ‖Wf s - S‖ ≤ ρ / 16 := by
    have := mul_le_mul_of_nonneg_left hqJ hρ.le
    linarith
  -- the perturbed root at `s`
  have hWsJ : (J : ℝ) * ‖s‖ < c₁ := hsc1
  have hWsn : ‖Wf s‖ < ρ / 2 := hWn s hWsJ
  have hWsE0 : ∑ i ∈ range J, s ^ i * T i (Wf s) = v := hWe s hWsJ
  have hWsball : Wf s ∈ ball (0 : ℂ) (ρ / 2) := by
    rw [mem_ball, dist_zero_right]; exact hWsn
  have hWsball' : Wf s ∈ ball (0 : ℂ) ρ := ball_subset_ball (by linarith) hWsball
  have hWsE : Wf s + ∑ k ∈ Finset.Ico 1 J, s ^ k * T k (Wf s) = v := by
    have h := hWsE0
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < J)] at h
    simp only [zero_add, pow_zero, one_mul, h0 _ hWsball'] at h
    exact h
  have hTail : ‖∑ k ∈ Finset.Ico 1 J, s ^ k * T k (Wf s)‖ ≤ 2 * C ^ 2 * c₀ := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ k ∈ Finset.Ico 1 J, ‖s ^ k * T k (Wf s)‖ ≤ C * (C * c₀) ^ k := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      rw [norm_mul, norm_pow]
      have hTb := hbd k (Wf s) hWsball'
      have hfac := inverseCoeff_factorial_norm_pow_le (by omega : 0 < J) (by omega : k ≤ J)
        hnorm0 hs
      calc ‖s‖ ^ k * ‖T k (Wf s)‖ ≤ ‖s‖ ^ k * (C ^ (k + 1) * (k.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left hTb (pow_nonneg hnorm0 _)
        _ = C * (C ^ k * (‖s‖ ^ k * (k.factorial : ℝ))) := by ring
        _ ≤ C * (C ^ k * c₀ ^ k) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfac (pow_nonneg hC0.le _)) hC0.le
        _ = C * (C * c₀) ^ k := by ring
    calc ∑ k ∈ Finset.Ico 1 J, ‖s ^ k * T k (Wf s)‖
        ≤ ∑ k ∈ Finset.Ico 1 J, C * (C * c₀) ^ k := Finset.sum_le_sum hterm
      _ = C * ∑ k ∈ Finset.Ico 1 J, (C * c₀) ^ k := by rw [Finset.mul_sum]
      _ ≤ C * (2 * (C * c₀)) :=
          mul_le_mul_of_nonneg_left (inverseCoeff_geom_Ico_le hCcpos hCc J) hC0.le
      _ = 2 * C ^ 2 * c₀ := by ring
  have hWsub : ‖Wf s - v‖ ≤ 2 * C ^ 2 * c₀ := by
    have e : Wf s - v = -(∑ k ∈ Finset.Ico 1 J, s ^ k * T k (Wf s)) := by
      linear_combination hWsE
    rw [e, norm_neg]
    exact hTail
  have hSn : ‖S‖ < ρ / 2 := by
    have h1 : ‖S‖ ≤ ‖Wf s‖ + ‖Wf s - S‖ := by
      have := norm_sub_le (Wf s) (Wf s - S)
      rw [sub_sub_cancel] at this
      exact this
    have h2 : ‖Wf s‖ ≤ ‖v‖ + ‖Wf s - v‖ := by
      have e2 : Wf s = v + (Wf s - v) := by ring
      calc ‖Wf s‖ = ‖v + (Wf s - v)‖ := by rw [← e2]
        _ ≤ ‖v‖ + ‖Wf s - v‖ := norm_add_le _ _
    linarith
  have hSb : S ∈ ball (0 : ℂ) (ρ / 2) := by
    rw [mem_ball, dist_zero_right]; exact hSn
  -- the truncated sum is a `2`-Lipschitz perturbation at `S`, `Wf s`
  have hε1 : (∑ i ∈ Finset.Ico 1 J, ‖s‖ ^ i * (2 * (C ^ (i + 1) * (i.factorial : ℝ)) / ρ)) ≤ 1 := by
    have h1 : ∑ i ∈ Finset.Ico 1 J, ‖s‖ ^ i * (2 * (C ^ (i + 1) * (i.factorial : ℝ)) / ρ) ≤
        ∑ i ∈ Finset.Ico 1 J, (2 * C / ρ) * (C * c₀) ^ i := by
      apply Finset.sum_le_sum
      intro i hi
      rw [Finset.mem_Ico] at hi
      have hfac := inverseCoeff_factorial_norm_pow_le (by omega : 0 < J) (by omega : i ≤ J)
        hnorm0 hs
      have e : ‖s‖ ^ i * (2 * (C ^ (i + 1) * (i.factorial : ℝ)) / ρ) =
          (2 * C / ρ) * (C ^ i * (‖s‖ ^ i * (i.factorial : ℝ))) := by ring
      rw [e]
      have hA : (0 : ℝ) ≤ 2 * C / ρ := div_nonneg (by linarith) hρ.le
      calc (2 * C / ρ) * (C ^ i * (‖s‖ ^ i * (i.factorial : ℝ)))
          ≤ (2 * C / ρ) * (C ^ i * c₀ ^ i) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfac (pow_nonneg hC0.le _)) hA
        _ = (2 * C / ρ) * (C * c₀) ^ i := by ring
    have h2 : ∑ i ∈ Finset.Ico 1 J, (2 * C / ρ) * (C * c₀) ^ i =
        (2 * C / ρ) * ∑ i ∈ Finset.Ico 1 J, (C * c₀) ^ i := by
      rw [Finset.mul_sum]
    have h3 : (2 * C / ρ) * ∑ i ∈ Finset.Ico 1 J, (C * c₀) ^ i ≤
        (2 * C / ρ) * (2 * (C * c₀)) :=
      mul_le_mul_of_nonneg_left (inverseCoeff_geom_Ico_le hCcpos hCc J)
        (div_nonneg (by linarith) hρ.le)
    have h4 : (2 * C / ρ) * (2 * (C * c₀)) ≤ 1 := by
      rw [show (2 * C / ρ) * (2 * (C * c₀)) = 4 * C ^ 2 * c₀ / ρ by ring, div_le_one hρ]
      nlinarith [mul_nonneg (sq_nonneg C) hc0]
    linarith
  set gS : ℂ := ∑ i ∈ range J, s ^ i * T i S with hgS
  set gW : ℂ := ∑ i ∈ range J, s ^ i * T i (Wf s) with hgW
  have hWsE' : gW = v := hWsE0
  have hlip := inverseCoeff_norm_truncated_sub_le hρ hT hbd h0 s hJ hSb hWsball
  have hfin : ‖gS - gW‖ ≤ 2 * ‖S - Wf s‖ := by
    have e : gS - gW = (gS - gW - (S - Wf s)) + (S - Wf s) := by ring
    calc ‖gS - gW‖ = ‖(gS - gW - (S - Wf s)) + (S - Wf s)‖ := by rw [← e]
      _ ≤ ‖gS - gW - (S - Wf s)‖ + ‖S - Wf s‖ := norm_add_le _ _
      _ ≤ 2 * ‖S - Wf s‖ := by
          have h5 := mul_le_of_le_one_left (norm_nonneg (S - Wf s)) hε1
          linarith
  have hSW : ‖S - Wf s‖ ≤ ρ * q2 ^ J := by
    rw [norm_sub_rev]
    exact htailb
  have hres : gS - v = gS - gW := by rw [hWsE']
  refine ⟨hSn, ?_⟩
  rw [hres]
  calc ‖gS - gW‖ ≤ 2 * ‖S - Wf s‖ := hfin
    _ ≤ 2 * (ρ * q2 ^ J) := by linarith [hSW]
    _ = 2 * ρ * q2 ^ J := by ring

private theorem inverseCoeff_diffOn_slice_fst {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℂ P] {Ω : Set (ℂ × P)} {H : ℂ × P → ℂ} (hH : AnalyticOnNhd ℂ H Ω) {p : P}
    {r : ℝ} (hΩ : ∀ s ∈ Metric.ball (0 : ℂ) r, (s, p) ∈ Ω) :
    DifferentiableOn ℂ (fun s : ℂ => H (s, p)) (Metric.ball 0 r) := by
  intro s hs
  apply DifferentiableAt.differentiableWithinAt
  have h1 : DifferentiableAt ℂ (fun s : ℂ => ((s, p) : ℂ × P)) s :=
    differentiableAt_id.prodMk (differentiableAt_const p)
  exact ((hH (s, p) (hΩ s hs)).differentiableAt).comp s h1

private theorem inverseCoeff_diffOn_slice_snd {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℂ P] {Ω : Set (P × ℂ)} {H : P × ℂ → ℂ} (hH : AnalyticOnNhd ℂ H Ω) {p : P}
    {r : ℝ} (hΩ : ∀ u ∈ Metric.ball (0 : ℂ) r, (p, u) ∈ Ω) :
    DifferentiableOn ℂ (fun u : ℂ => H (p, u)) (Metric.ball 0 r) := by
  intro u hu
  apply DifferentiableAt.differentiableWithinAt
  have h1 : DifferentiableAt ℂ (fun u : ℂ => ((p, u) : P × ℂ)) u :=
    (differentiableAt_const p).prodMk differentiableAt_id
  exact ((hH (p, u) (hΩ u hu)).differentiableAt).comp u h1

private theorem inverseCoeff_succ_pow_le (j : ℕ) :
    ((j : ℝ) + 1) ^ j ≤ Real.exp 1 ^ (j + 1) * (j.factorial : ℝ) := by
  have hpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hx : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h := Real.pow_div_factorial_le_exp ((j + 1 : ℕ) : ℝ) hx (j + 1)
  rw [← Real.exp_one_pow] at h
  have hfac : (((j + 1).factorial : ℕ) : ℝ) = ((j : ℝ) + 1) * (j.factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  rw [hfac] at h
  push_cast at h
  rw [div_le_iff₀ (by positivity)] at h
  have h2 : ((j : ℝ) + 1) * ((j : ℝ) + 1) ^ j ≤
      ((j : ℝ) + 1) * (Real.exp 1 ^ (j + 1) * (j.factorial : ℝ)) := by
    calc ((j : ℝ) + 1) * ((j : ℝ) + 1) ^ j = ((j : ℝ) + 1) ^ (j + 1) := by ring
      _ ≤ Real.exp 1 ^ (j + 1) * (((j : ℝ) + 1) * (j.factorial : ℝ)) := h
      _ = ((j : ℝ) + 1) * (Real.exp 1 ^ (j + 1) * (j.factorial : ℝ)) := by ring
  exact le_of_mul_le_mul_left h2 hpos

private theorem inverseCoeff_final_bound {ρ c₁ : ℝ} (hρ : 0 < ρ) (hc₁ : 0 < c₁) {K : ℝ}
    (hK1 : 2 * ρ ≤ K) (hK2 : 2 * Real.exp 1 / c₁ ≤ K) (J : ℕ) (s : ℂ) :
    2 * ρ * ((2 * (J : ℝ) / c₁) * ‖s‖) ^ J ≤ K ^ (J + 1) * (J.factorial : ℝ) * ‖s‖ ^ J := by
  have hJfac : (0 : ℝ) < J.factorial := by exact_mod_cast J.factorial_pos
  have hpowJ : (J : ℝ) ^ J ≤ Real.exp 1 ^ J * (J.factorial : ℝ) := by
    have h := Real.pow_div_factorial_le_exp (J : ℝ) (Nat.cast_nonneg _) J
    rw [← Real.exp_one_pow] at h
    rw [div_le_iff₀ hJfac] at h
    exact h
  have hsplit : (2 * (J : ℝ) / c₁ * ‖s‖) ^ J = (2 / c₁) ^ J * (J : ℝ) ^ J * ‖s‖ ^ J := by
    rw [← mul_pow, ← mul_pow]
    congr 1
    ring
  have hE : (2 / c₁) ^ J * Real.exp 1 ^ J = (2 * Real.exp 1 / c₁) ^ J := by
    rw [← mul_pow]
    congr 1
    ring
  have hexpnn : 0 ≤ 2 * Real.exp 1 / c₁ := div_nonneg (by positivity) hc₁.le
  have hKJ : (2 * Real.exp 1 / c₁) ^ J ≤ K ^ J := pow_le_pow_left₀ hexpnn hK2 J
  have hK0 : 0 ≤ K := by linarith
  have hstep : 2 * ρ * ((2 * (J : ℝ) / c₁) * ‖s‖) ^ J ≤
      2 * ρ * ((2 / c₁) ^ J * Real.exp 1 ^ J * (J.factorial : ℝ)) * ‖s‖ ^ J := by
    rw [hsplit]
    have hnn : 0 ≤ 2 * ρ * ‖s‖ ^ J := by positivity
    calc 2 * ρ * ((2 / c₁) ^ J * (J : ℝ) ^ J * ‖s‖ ^ J)
        = (2 * ρ * ‖s‖ ^ J) * ((2 / c₁) ^ J * (J : ℝ) ^ J) := by ring
      _ ≤ (2 * ρ * ‖s‖ ^ J) * ((2 / c₁) ^ J * (Real.exp 1 ^ J * (J.factorial : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpowJ (by positivity)) hnn
      _ = 2 * ρ * ((2 / c₁) ^ J * Real.exp 1 ^ J * (J.factorial : ℝ)) * ‖s‖ ^ J := by ring
  have hfin : 2 * ρ * ((2 / c₁) ^ J * Real.exp 1 ^ J * (J.factorial : ℝ)) * ‖s‖ ^ J =
      2 * ρ * (2 * Real.exp 1 / c₁) ^ J * (J.factorial : ℝ) * ‖s‖ ^ J := by
    rw [← hE]
    ring
  have h1 : 2 * ρ * (2 * Real.exp 1 / c₁) ^ J ≤ K * K ^ J :=
    mul_le_mul hK1 hKJ (pow_nonneg hexpnn J) hK0
  calc 2 * ρ * ((2 * (J : ℝ) / c₁) * ‖s‖) ^ J
      ≤ 2 * ρ * (2 * Real.exp 1 / c₁) ^ J * (J.factorial : ℝ) * ‖s‖ ^ J := by
        rw [← hfin]
        exact hstep
    _ ≤ K * K ^ J * (J.factorial : ℝ) * ‖s‖ ^ J :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hJfac.le) (pow_nonneg (norm_nonneg s) J)
    _ = K ^ (J + 1) * (J.factorial : ℝ) * ‖s‖ ^ J := by ring

/-- The formal inverse of a Gevrey perturbation of the identity from the analytic inverses of its truncations.
Proof sketch: `V 0 X v := v`, `V j X v := iteratedDeriv j (fun s => W (j+1) s X v) 0 / j!` for `j ≥ 1` (analytic in `(X, v)`:
`AnalyticAt.iteratedFDeriv` of the jointly analytic `W (j+1)`, evaluated in the `s` direction). Locality: for `N > j`,
`W N s - W (j+1) s = O(s^{j+1})` (both solve equations that differ by `∑_{j+1 ≤ i < N} sⁱ T i`, and the `1/4`-Lipschitz bound
with uniqueness gives `‖W N s - W (j+1) s‖ ≤ (4/3) ∑_{i ≥ j+1} |s|^i C^{i+1} i!`), so their `s`-Taylor coefficients of order `≤ j`
agree; also `[s^0] W N = v` (`h0`, uniqueness at `s = 0`), consistent with `V 0`. Bounds: Cauchy on `|s| = c₁/(2(j+1))` with
`‖W‖ < ρ/2`: `‖V j‖ ≤ (ρ/2) (2(j+1)/c₁)^j ≤ G^{j+1} j!` (`(j+1)^j ≤ e^{j+1} j!`). Remainder (`c₀ := c₁/4`, `J |s| ≤ c₀`): `W J s`
minus its Taylor polynomial `∑_{k<J} s^k V k` (locality) is `≤ (ρ/2) (2 J |s| / c₁)^J · 2` (Cauchy on `|s| = c₁/(2J)`, geometric tail
with ratio `≤ 1/2`), so `‖∑_{k<J} s^k V k‖ < ρ/2` for small `c₀` and, by the `2`-Lipschitz bound of `u ↦ ∑_{i<J} sⁱ T i X u` on
`ball 0 (ρ/2)` and `∑_{i<J} sⁱ T i (W J s) = v`, the residual is `≤ K^{J+1} J! |s|^J` (`J^J ≤ e^J J!`).
Source: `06-additive.tex:285–294,351–364`. -/
theorem gevrey_inverse_of_truncated {n : ℕ} {U : Set (ComplexSpace n)} (hU : IsOpen U) {ρ C : ℝ}
    (hρ : 0 < ρ) (hC : 1 ≤ C) (T : ℕ → ComplexSpace n → ℂ → ℂ)
    (han : ∀ i, AnalyticOnNhd ℂ (fun p : ComplexSpace n × ℂ => T i p.1 p.2) (U ×ˢ Metric.ball 0 ρ))
    (hbd : ∀ i X u, X ∈ U → ‖u‖ < ρ → ‖T i X u‖ ≤ C ^ (i + 1) * (i.factorial : ℝ))
    (h0 : ∀ X u, X ∈ U → ‖u‖ < ρ → T 0 X u = u) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (W : ℕ → ℂ → ComplexSpace n → ℂ → ℂ)
    (hW : ∀ N : ℕ, 1 ≤ N →
      AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace n × ℂ => W N p.1 p.2.1 p.2.2)
        {p | (N : ℝ) * ‖p.1‖ < c₁ ∧ p.2.1 ∈ U ∧ ‖p.2.2‖ < ρ / 4} ∧
      ∀ (s : ℂ) (X : ComplexSpace n) (v : ℂ), (N : ℝ) * ‖s‖ < c₁ → X ∈ U → ‖v‖ < ρ / 4 →
        ‖W N s X v‖ < ρ / 2 ∧ ∑ i ∈ Finset.range N, s ^ i * T i X (W N s X v) = v ∧
        ∀ u : ℂ, ‖u‖ < ρ / 2 → ∑ i ∈ Finset.range N, s ^ i * T i X u = v → u = W N s X v) :
    ∃ (V : ℕ → ComplexSpace n → ℂ → ℂ) (G : ℝ), 1 ≤ G ∧
      (∀ j, AnalyticOnNhd ℂ (fun p : ComplexSpace n × ℂ => V j p.1 p.2)
        (U ×ˢ Metric.ball 0 (ρ / 4))) ∧
      (∀ j X v, X ∈ U → ‖v‖ < ρ / 4 → ‖V j X v‖ ≤ G ^ (j + 1) * (j.factorial : ℝ)) ∧
      (∀ X v, V 0 X v = v) ∧
      ∃ c₀ K : ℝ, 0 < c₀ ∧ 0 < K ∧
        ∀ (J : ℕ) (X : ComplexSpace n) (v s : ℂ), 1 ≤ J → X ∈ U → ‖v‖ < ρ / 4 →
          (J : ℝ) * ‖s‖ ≤ c₀ →
            ‖∑ k ∈ Finset.range J, s ^ k * V k X v‖ < ρ / 2 ∧
            ‖∑ i ∈ Finset.range J, s ^ i * T i X (∑ k ∈ Finset.range J, s ^ k * V k X v) - v‖ ≤
              K ^ (J + 1) * (J.factorial : ℝ) * ‖s‖ ^ J := by
  have hC0 : 0 < C := by linarith
  have hexp0 : 0 < Real.exp 1 := Real.exp_pos 1
  have hexpnn : 0 ≤ 2 * Real.exp 1 / c₁ := div_nonneg (by positivity) hc₁.le
  have he2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hρe : 0 ≤ ρ * Real.exp 1 := mul_nonneg hρ.le hexp0.le
  have hρe2 : 2 * ρ ≤ ρ * Real.exp 1 := by nlinarith
  set G : ℝ := 2 + ρ * Real.exp 1 + 2 * Real.exp 1 / c₁ with hG
  set c₀ : ℝ := min (c₁ / 32) (min (ρ / (32 * C ^ 2)) (1 / (2 * C))) with hc₀def
  set K : ℝ := 2 * ρ + 2 * Real.exp 1 / c₁ + 1 with hK
  have hG1 : 1 ≤ G := by linarith
  have hG2 : 2 * Real.exp 1 / c₁ ≤ G := by linarith
  have hG3 : ρ * Real.exp 1 / 2 ≤ G := by linarith
  have hc₀pos : 0 < c₀ :=
    lt_min (div_pos hc₁ (by norm_num))
      (lt_min (div_pos hρ (mul_pos (by norm_num) (pow_pos hC0 2))) (div_pos one_pos (by linarith)))
  have hc₀1 : c₀ ≤ c₁ / 32 := min_le_left _ _
  have hc₀2 : c₀ ≤ ρ / (32 * C ^ 2) := (min_le_right _ _).trans (min_le_left _ _)
  have hc₀3 : c₀ ≤ 1 / (2 * C) := (min_le_right _ _).trans (min_le_right _ _)
  have hKpos : 0 < K := by linarith
  have hK1 : 2 * ρ ≤ K := by linarith
  have hK2 : 2 * Real.exp 1 / c₁ ≤ K := by linarith
  -- the partial derivatives in the parameter direction of `W N`
  have hWdiff : ∀ N : ℕ, 1 ≤ N → ∀ (X : ComplexSpace n) (v : ℂ), X ∈ U → ‖v‖ < ρ / 4 →
      DifferentiableOn ℂ (fun s => W N s X v) (Metric.ball 0 (c₁ / N)) := by
    intro N hN X v hX hv
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    refine inverseCoeff_diffOn_slice_fst (p := (X, v)) (r := c₁ / N) (hW N hN).1 ?_
    intro s hs
    rw [Metric.mem_ball, dist_zero_right] at hs
    have h1 := (lt_div_iff₀ hNpos).mp hs
    show (N : ℝ) * ‖s‖ < c₁ ∧ X ∈ U ∧ ‖v‖ < ρ / 4
    exact ⟨by linarith [mul_comm (N : ℝ) ‖s‖], hX, hv⟩
  let V : ℕ → ComplexSpace n → ℂ → ℂ := fun j X v =>
    if j = 0 then v else ((j.factorial : ℂ))⁻¹ * iteratedDeriv j (fun s => W (j + 1) s X v) 0
  refine ⟨V, G, hG1, ?_, ?_, ?_, c₀, K, hc₀pos, hKpos, ?_⟩
  · -- analyticity in `(X, v)`
    intro j
    by_cases hj : j = 0
    · subst hj
      have e0 : (fun p : ComplexSpace n × ℂ => V 0 p.1 p.2) = fun p => p.2 := by
        funext p
        simp [V]
      rw [e0]
      exact analyticOnNhd_snd
    · have hcont1 : Continuous fun p : ℂ × ComplexSpace n × ℂ => ((j + 1 : ℕ) : ℝ) * ‖p.1‖ := by
        fun_prop
      have hcont2 : Continuous fun p : ℂ × ComplexSpace n × ℂ => ‖p.2.2‖ := by fun_prop
      have hcont3 : Continuous fun p : ℂ × ComplexSpace n × ℂ => p.2.1 := by fun_prop
      have hΩ : IsOpen {p : ℂ × ComplexSpace n × ℂ |
          ((j + 1 : ℕ) : ℝ) * ‖p.1‖ < c₁ ∧ p.2.1 ∈ U ∧ ‖p.2.2‖ < ρ / 4} :=
        (isOpen_lt hcont1 continuous_const).inter
          ((hU.preimage hcont3).inter (isOpen_lt hcont2 continuous_const))
      have hH := (hW (j + 1) (by omega)).1
      intro p hp
      have hpU : p.1 ∈ U := hp.1
      have hpv : ‖p.2‖ < ρ / 4 := by
        have := hp.2
        rw [mem_ball_zero_iff] at this
        exact this
      have hmem : ((0 : ℂ), p) ∈ {p : ℂ × ComplexSpace n × ℂ |
          ((j + 1 : ℕ) : ℝ) * ‖p.1‖ < c₁ ∧ p.2.1 ∈ U ∧ ‖p.2.2‖ < ρ / 4} := by
        show ((j + 1 : ℕ) : ℝ) * ‖(0 : ℂ)‖ < c₁ ∧ p.1 ∈ U ∧ ‖p.2‖ < ρ / 4
        exact ⟨by simpa using hc₁, hpU, hpv⟩
      have key := inverseCoeff_analyticAt_iteratedDeriv _ hΩ j
        (fun q : ℂ × (ComplexSpace n × ℂ) => W (j + 1) q.1 q.2.1 q.2.2) hH p hmem
      have e : (fun p' : ComplexSpace n × ℂ => V j p'.1 p'.2) = fun p' =>
          ((j.factorial : ℂ))⁻¹ * iteratedDeriv j
            (fun s => (fun q : ℂ × (ComplexSpace n × ℂ) => W (j + 1) q.1 q.2.1 q.2.2) (s, p')) 0 := by
        funext p'
        simp [V, hj]
      rw [e]
      exact analyticAt_const.mul key
  · -- Cauchy bounds
    intro j X v hX hv
    by_cases hj : j = 0
    · subst hj
      simp [V]
      linarith [hexpnn, hρe2]
    · have hjpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have hNcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
      set r : ℝ := c₁ / (2 * ((j : ℝ) + 1)) with hr_def
      have hr : 0 < r := div_pos hc₁ (by linarith)
      have hrR : r < c₁ / ((j + 1 : ℕ) : ℝ) := by
        rw [hNcast, hr_def, div_lt_div_iff₀ (by linarith) hjpos]
        nlinarith
      have hd := hWdiff (j + 1) (by omega) X v hX hv
      have hDC : DiffContOnCl ℂ (fun s => W (j + 1) s X v) (Metric.ball 0 r) := by
        refine ⟨hd.mono (Metric.ball_subset_ball hrR.le), ?_⟩
        exact (hd.mono (fun w hw => Metric.closedBall_subset_ball hrR
          (Metric.closure_ball_subset_closedBall hw))).continuousOn
      have hC : ∀ z ∈ Metric.sphere (0 : ℂ) r, ‖W (j + 1) z X v‖ ≤ ρ / 2 := by
        intro z hz
        rw [mem_sphere_zero_iff_norm] at hz
        apply le_of_lt
        apply ((hW (j + 1) (by omega)).2 z X v ?_ hX hv).1
        rw [hz, hNcast, hr_def]
        have e : ((j : ℝ) + 1) * (c₁ / (2 * ((j : ℝ) + 1))) = c₁ / 2 := by field_simp
        rw [e]
        linarith
      have hCauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr hDC hC
      have hVj : V j X v = ((j.factorial : ℂ))⁻¹ * iteratedDeriv j (fun s => W (j + 1) s X v) 0 := by
        simp [V, hj]
      rw [hVj, norm_mul, norm_inv, Complex.norm_natCast]
      have hfac0 : (0 : ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
      have hinv : 1 / r = (2 / c₁) * ((j : ℝ) + 1) := by
        rw [hr_def]
        field_simp
      have hr0 : r ≠ 0 := hr.ne'
      have h1 : (j.factorial : ℝ)⁻¹ * ‖iteratedDeriv j (fun s => W (j + 1) s X v) 0‖ ≤
          (ρ / 2) * (1 / r) ^ j := by
        calc (j.factorial : ℝ)⁻¹ * ‖iteratedDeriv j (fun s => W (j + 1) s X v) 0‖
            ≤ (j.factorial : ℝ)⁻¹ * ((j.factorial : ℝ) * (ρ / 2) / r ^ j) :=
              mul_le_mul_of_nonneg_left hCauchy (by positivity)
          _ = (ρ / 2) * (1 / r) ^ j := by
              rw [one_div_pow]
              field_simp
      have h2 : (1 / r) ^ j ≤ (2 / c₁) ^ j * (Real.exp 1 ^ (j + 1) * (j.factorial : ℝ)) := by
        rw [hinv, mul_pow]
        exact mul_le_mul_of_nonneg_left (inverseCoeff_succ_pow_le j) (by positivity)
      have hGj : (2 * Real.exp 1 / c₁) ^ j ≤ G ^ j := pow_le_pow_left₀ hexpnn hG2 j
      calc (j.factorial : ℝ)⁻¹ * ‖iteratedDeriv j (fun s => W (j + 1) s X v) 0‖
          ≤ (ρ / 2) * (1 / r) ^ j := h1
        _ ≤ (ρ / 2) * ((2 / c₁) ^ j * (Real.exp 1 ^ (j + 1) * (j.factorial : ℝ))) :=
            mul_le_mul_of_nonneg_left h2 (by linarith)
        _ = (ρ * Real.exp 1 / 2) * (2 * Real.exp 1 / c₁) ^ j * (j.factorial : ℝ) := by
            have e2 : (2 * Real.exp 1 / c₁) ^ j = (2 / c₁) ^ j * Real.exp 1 ^ j := by
              rw [← mul_pow]
              congr 1
              ring
            rw [e2]
            ring
        _ ≤ G * G ^ j * (j.factorial : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hG3 hGj (pow_nonneg hexpnn j) (by linarith))
              (by positivity)
        _ = G ^ (j + 1) * (j.factorial : ℝ) := by ring
  · -- the zeroth coefficient
    intro X v
    simp [V]
  · -- truncation estimate
    intro J X v s hJ hX hv hs
    have hTX : ∀ i, DifferentiableOn ℂ (fun u => T i X u) (Metric.ball 0 ρ) := fun i =>
      inverseCoeff_diffOn_slice_snd (Ω := U ×ˢ Metric.ball 0 ρ)
        (H := fun q : ComplexSpace n × ℂ => T i q.1 q.2) (han i) (p := X) (r := ρ)
        (fun u hu => Set.mk_mem_prod hX hu)
    have hbdX : ∀ i, ∀ u ∈ Metric.ball (0 : ℂ) ρ, ‖T i X u‖ ≤ C ^ (i + 1) * (i.factorial : ℝ) :=
      fun i u hu => hbd i X u hX (mem_ball_zero_iff.mp hu)
    have h0X : ∀ u ∈ Metric.ball (0 : ℂ) ρ, T 0 X u = u :=
      fun u hu => h0 X u hX (mem_ball_zero_iff.mp hu)
    have hWd := hWdiff J hJ X v hX hv
    have hWn : ∀ z : ℂ, (J : ℝ) * ‖z‖ < c₁ → ‖W J z X v‖ < ρ / 2 :=
      fun z hz => ((hW J hJ).2 z X v hz hX hv).1
    have hWe : ∀ z : ℂ, (J : ℝ) * ‖z‖ < c₁ → ∑ i ∈ Finset.range J, z ^ i * T i X (W J z X v) = v :=
      fun z hz => ((hW J hJ).2 z X v hz hX hv).2.1
    have hres := inverseCoeff_truncation (T := fun i u => T i X u) v hρ hC hc₁ hTX hbdX h0X hv hJ
      (fun s => W J s X v) hWd hWn hWe hc₀1 hc₀2 hc₀3 hs
    have hloc : ∀ k, k < J → V k X v = ((k.factorial : ℂ))⁻¹ * iteratedDeriv k (fun s => W J s X v) 0 := by
      intro k hk
      by_cases hk0 : k = 0
      · subst hk0
        have hn0 : ‖W J 0 X v‖ < ρ := by
          have := ((hW J hJ).2 0 X v (by simpa using hc₁) hX hv).1
          linarith
        have he0 : ∑ i ∈ Finset.range J, (0 : ℂ) ^ i * T i X (W J 0 X v) = v :=
          ((hW J hJ).2 0 X v (by simpa using hc₁) hX hv).2.1
        have hW0 : W J 0 X v = v :=
          inverseCoeff_value_at_zero (T := fun i u => T i X u) hρ h0X hJ (W J 0 X v) v hn0 he0
        simp [V, hW0]
      · have hl : iteratedDeriv k (fun s => W J s X v) 0 =
            iteratedDeriv k (fun s => W (k + 1) s X v) 0 :=
          inverseCoeff_truncations_eq (T := fun i u => T i X u) v hρ hC hc₁ hTX hbdX h0X
            (N := J) (M := k + 1) (by omega) (by omega) (fun s => W J s X v)
            (fun s => W (k + 1) s X v) hWd (hWdiff (k + 1) (by omega) X v hX hv)
            (fun s hs => ((hW J hJ).2 s X v hs hX hv).1)
            (fun s hs => ((hW (k + 1) (by omega)).2 s X v hs hX hv).1)
            (fun s hs => ((hW J hJ).2 s X v hs hX hv).2.1)
            (fun s hs => ((hW (k + 1) (by omega)).2 s X v hs hX hv).2.1) (by omega)
        simp only [V, if_neg hk0]
        rw [hl]
    have hSum : ∑ k ∈ Finset.range J, s ^ k * V k X v =
        ∑ k ∈ Finset.range J, s ^ k * ((k.factorial : ℂ)⁻¹ * iteratedDeriv k (fun s => W J s X v) 0) :=
      Finset.sum_congr rfl (fun k hk => by rw [hloc k (Finset.mem_range.mp hk)])
    rw [hSum]
    refine ⟨hres.1, ?_⟩
    exact hres.2.trans (inverseCoeff_final_bound hρ hc₁ hK1 hK2 J s)


end Hilbert16.AdditiveA
