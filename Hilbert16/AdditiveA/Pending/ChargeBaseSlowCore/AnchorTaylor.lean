import Hilbert16.AdditiveA.ChargeCoreFraction
/-! # Profile Taylor remainders uniform in the anchor, from anchor stability -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- Newton's expansion of a function at `0` in divided differences: the values `dslope^[k] g 0`
are the Taylor coefficients. -/
private theorem anchorTaylor_newton (g : ℂ → ℂ) (b : ℂ) (n : ℕ) :
    g b = (∑ k ∈ Finset.range n, b ^ k * ((Function.swap dslope (0 : ℂ))^[k] g) 0)
      + b ^ n * ((Function.swap dslope (0 : ℂ))^[n] g) b := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hbasic : ∀ h : ℂ → ℂ, h b = h 0 + b * dslope h 0 b := by
      intro h
      have := sub_smul_dslope h 0 b
      simp only [sub_zero, smul_eq_mul] at this
      linear_combination -this
    have hn := hbasic ((Function.swap dslope (0 : ℂ))^[n] g)
    have hit : (Function.swap dslope (0 : ℂ))^[n + 1] g
        = dslope ((Function.swap dslope (0 : ℂ))^[n] g) 0 :=
      Function.iterate_succ_apply' _ _ _
    rw [ih, Finset.sum_range_succ, hn, hit]
    ring

/-- The `k`-th divided difference at `0` is the `k`-th Taylor coefficient divided by `k!`. -/
private theorem anchorTaylor_iterate_dslope_zero (f : ℂ → ℂ) (hf0 : AnalyticAt ℂ f 0) (k : ℕ) :
    (Function.swap dslope (0 : ℂ))^[k] f 0 = iteratedDeriv k f 0 / (k.factorial : ℂ) := by
  have hp := hf0.hasFPowerSeriesAt
  rw [← (HasFPowerSeriesAt.has_fpower_series_iterate_dslope_fslope k hp).coeff_zero 1]
  show (FormalMultilinearSeries.fslope^[k] _).coeff 0 = _
  rw [FormalMultilinearSeries.coeff_iterate_fslope, zero_add]
  unfold FormalMultilinearSeries.coeff
  have hone : (1 : Fin k → ℂ) = fun _ => (1 : ℂ) := rfl
  rw [hone, FormalMultilinearSeries.ofScalars_apply_eq]
  simp only [one_pow, smul_eq_mul, mul_one]

open Metric in
private theorem anchorTaylor_iterate_dslope_diffOn {ρ : ℝ} (hρ : 0 < ρ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) ρ)) (n : ℕ) :
    DifferentiableOn ℂ ((Function.swap dslope (0 : ℂ))^[n] f) (ball (0 : ℂ) ρ) := by
  induction n generalizing f with
  | zero => simpa using hf
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    exact (Complex.differentiableOn_dslope (ball_mem_nhds (0 : ℂ) hρ)).mpr hf

open Metric in
/-- Taylor remainder of order `N` at `0` for a function analytic on a disc, bounded by `B` on the
circle of radius `t`, at a point `z` with `‖z‖ ≤ t`. -/
private theorem anchorTaylor_piece (f : ℂ → ℂ) {ρ t B : ℝ} (ht : 0 < t) (htρ : t < ρ)
    (hf : ∀ ζ : ℂ, ‖ζ‖ < ρ → AnalyticAt ℂ f ζ)
    (hB : ∀ ζ : ℂ, ‖ζ‖ = t → ‖f ζ‖ ≤ B) (N : ℕ) (z : ℂ) (hz : ‖z‖ ≤ t) :
    ‖f z - ∑ α ∈ Finset.range N, (iteratedDeriv α f 0 / (α.factorial : ℂ)) * z ^ α‖
      ≤ ((N : ℝ) + 1) * B * (‖z‖ / t) ^ N := by
  have hρ : 0 < ρ := ht.trans htρ
  have hfd : DifferentiableOn ℂ f (ball (0 : ℂ) ρ) := fun ζ hζ =>
    (hf ζ (by simpa using hζ)).differentiableAt.differentiableWithinAt
  have hf0 : AnalyticAt ℂ f 0 := hf 0 (by simpa using hρ)
  have hcl : closure (ball (0 : ℂ) t) = closedBall (0 : ℂ) t := closure_ball (0 : ℂ) ht.ne'
  have hsub : closedBall (0 : ℂ) t ⊆ ball (0 : ℂ) ρ := Metric.closedBall_subset_ball htρ
  have hdiffT : DiffContOnCl ℂ f (ball (0 : ℂ) t) :=
    DifferentiableOn.diffContOnCl (by rw [hcl]; exact hfd.mono hsub)
  have hcoef : ∀ α : ℕ, ‖iteratedDeriv α f 0 / (α.factorial : ℂ)‖ ≤ B / t ^ α := by
    intro α
    have hfac : (0 : ℝ) < (α.factorial : ℝ) := by positivity
    have hL := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le α ht hdiffT
      (fun ζ hζ => hB ζ (by simpa using hζ))
    calc ‖iteratedDeriv α f 0 / (α.factorial : ℂ)‖
        = ‖iteratedDeriv α f 0‖ / (α.factorial : ℝ) := by
          rw [norm_div, Complex.norm_natCast]
      _ ≤ ((α.factorial : ℝ) * B / t ^ α) / (α.factorial : ℝ) :=
          div_le_div_of_nonneg_right hL hfac.le
      _ = B / t ^ α := by field_simp
  have hPsph : ∀ ζ : ℂ, ‖ζ‖ = t →
      ‖∑ α ∈ Finset.range N, (iteratedDeriv α f 0 / (α.factorial : ℂ)) * ζ ^ α‖ ≤ (N : ℝ) * B := by
    intro ζ hζ
    calc ‖∑ α ∈ Finset.range N, (iteratedDeriv α f 0 / (α.factorial : ℂ)) * ζ ^ α‖
        ≤ ∑ α ∈ Finset.range N, ‖(iteratedDeriv α f 0 / (α.factorial : ℂ)) * ζ ^ α‖ :=
          norm_sum_le _ _
      _ ≤ ∑ α ∈ Finset.range N, B := by
          refine Finset.sum_le_sum fun α _ => ?_
          rw [norm_mul, norm_pow, hζ]
          have ht_pow : (0 : ℝ) < t ^ α := pow_pos ht α
          calc ‖iteratedDeriv α f 0 / (α.factorial : ℂ)‖ * t ^ α ≤ B / t ^ α * t ^ α :=
                mul_le_mul_of_nonneg_right (hcoef α) ht_pow.le
            _ = B := by field_simp
      _ = (N : ℝ) * B := by simp
  have hNew : ∀ b : ℂ, f b = (∑ α ∈ Finset.range N,
      (iteratedDeriv α f 0 / (α.factorial : ℂ)) * b ^ α)
      + b ^ N * ((Function.swap dslope (0 : ℂ))^[N] f) b := by
    intro b
    rw [anchorTaylor_newton f b N]
    congr 1
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [anchorTaylor_iterate_dslope_zero f hf0 α, mul_comm]
  have hGd : DifferentiableOn ℂ ((Function.swap dslope (0 : ℂ))^[N] f) (ball (0 : ℂ) ρ) :=
    anchorTaylor_iterate_dslope_diffOn hρ f hfd N
  set G := (Function.swap dslope (0 : ℂ))^[N] f with hGdef
  have hGsph : ∀ ζ : ℂ, ‖ζ‖ = t → ‖G ζ‖ ≤ ((N : ℝ) + 1) * B / t ^ N := by
    intro ζ hζ
    have hid : ζ ^ N * G ζ = f ζ - ∑ α ∈ Finset.range N,
        (iteratedDeriv α f 0 / (α.factorial : ℂ)) * ζ ^ α := by
      rw [hNew ζ]
      ring
    have hn : ‖ζ ^ N * G ζ‖ ≤ ((N : ℝ) + 1) * B := by
      rw [hid]
      calc ‖f ζ - ∑ α ∈ Finset.range N, (iteratedDeriv α f 0 / (α.factorial : ℂ)) * ζ ^ α‖
          ≤ ‖f ζ‖ + ‖∑ α ∈ Finset.range N, (iteratedDeriv α f 0 / (α.factorial : ℂ)) * ζ ^ α‖ :=
            norm_sub_le _ _
        _ ≤ B + (N : ℝ) * B := add_le_add (hB ζ hζ) (hPsph ζ hζ)
        _ = ((N : ℝ) + 1) * B := by ring
    rw [norm_mul, norm_pow, hζ] at hn
    rw [le_div_iff₀ (pow_pos ht N), mul_comm]
    exact hn
  have hGdc : DiffContOnCl ℂ G (ball (0 : ℂ) t) :=
    DifferentiableOn.diffContOnCl (by rw [hcl]; exact hGd.mono hsub)
  have hz' : z ∈ closure (ball (0 : ℂ) t) := by
    rw [hcl, mem_closedBall, dist_zero_right]
    exact hz
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le (f := G) (U := ball (0 : ℂ) t)
    isBounded_ball hGdc (C := ((N : ℝ) + 1) * B / t ^ N)
    (fun ζ hζ => by
      rw [frontier_ball (0 : ℂ) ht.ne'] at hζ
      exact hGsph ζ (mem_sphere_zero_iff_norm.mp hζ)) hz'
  have hres : f z - ∑ α ∈ Finset.range N, (iteratedDeriv α f 0 / (α.factorial : ℂ)) * z ^ α
      = z ^ N * G z := by
    rw [hNew z]
    ring
  rw [hres, norm_mul, norm_pow]
  calc ‖z‖ ^ N * ‖G z‖ ≤ ‖z‖ ^ N * (((N : ℝ) + 1) * B / t ^ N) :=
        mul_le_mul_of_nonneg_left hmax (by positivity)
    _ = ((N : ℝ) + 1) * B * (‖z‖ / t) ^ N := by
        rw [div_pow]
        ring

/-- A radius `ρ` at which the cap `‖ζ‖^d R' < 128 s` holds, with the bound `1/ρ` used below. -/
private theorem anchorTaylor_cap {d : ℕ} (hd : 0 < d) {r s R' : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hR' : 0 < R') (z : ℂ) (hz : ‖z‖ < r) (hzR : ‖z‖ ^ d * R' < 128 * s) :
    ∃ ρ : ℝ, 0 < ρ ∧ ‖z‖ < ρ ∧ ρ ≤ 2 * r ∧
      (∀ ζ : ℂ, ‖ζ‖ < ρ → ‖ζ‖ ^ d * R' < 128 * s) ∧
      1 / ρ ≤ 1 / (2 * r) + 1 + R' / (128 * s) := by
  have hq0 : (0 : ℝ) < 128 * s / R' := by positivity
  have hud : ((128 * s / R') ^ ((d : ℝ)⁻¹)) ^ d = 128 * s / R' :=
    Real.rpow_inv_natCast_pow hq0.le hd.ne'
  have hu0 : 0 < (128 * s / R') ^ ((d : ℝ)⁻¹) := Real.rpow_pos_of_pos hq0 _
  set u : ℝ := (128 * s / R') ^ ((d : ℝ)⁻¹) with hu
  have hzd : ‖z‖ ^ d < u ^ d := by
    rw [hud, lt_div_iff₀ hR']
    exact hzR
  have hzu : ‖z‖ < u := lt_of_pow_lt_pow_left₀ d hu0.le hzd
  refine ⟨min (2 * r) u, lt_min (by positivity) hu0,
    lt_min (by linarith [norm_nonneg z]) hzu, min_le_left _ _, ?_, ?_⟩
  · intro ζ hζ
    have hζu : ‖ζ‖ < u := lt_of_lt_of_le hζ (min_le_right _ _)
    have h1 : ‖ζ‖ ^ d < u ^ d := pow_lt_pow_left₀ hζu (norm_nonneg _) hd.ne'
    rw [hud, lt_div_iff₀ hR'] at h1
    exact h1
  · have hw : 1 / u ≤ 1 + R' / (128 * s) := by
      have hwd : (1 / u) ^ d = R' / (128 * s) := by
        rw [one_div_pow, hud, one_div_div]
      rcases le_or_gt (1 / u) 1 with h1 | h1
      · have : (0 : ℝ) ≤ R' / (128 * s) := by positivity
        linarith
      · have h2 : 1 / u ≤ (1 / u) ^ d := le_self_pow₀ h1.le hd.ne'
        rw [hwd] at h2
        linarith
    have hmin : 1 / min (2 * r) u ≤ 1 / (2 * r) + 1 / u := by
      have hA : (0 : ℝ) < 1 / (2 * r) := by positivity
      have hB : (0 : ℝ) < 1 / u := by positivity
      rcases le_total (2 * r) u with h | h
      · rw [min_eq_left h]
        linarith
      · rw [min_eq_right h]
        linarith
    linarith

/-- Reciprocal of a radius at least half of `ρ`. -/
private theorem anchorTaylor_inv_half {ρ t : ℝ} (hρ : 0 < ρ) (ht : ρ / 2 ≤ t) :
    1 / t ≤ 2 * (1 / ρ) := by
  have h := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < ρ / 2) ht
  rw [one_div_div] at h
  have e : (2 : ℝ) / ρ = 2 * (1 / ρ) := by ring
  linarith

/-- Constant for the decay of `(1 + x)^P' x^N exp (-c x)` on `x ≥ 1`. -/
private theorem anchorTaylor_poly {P' c : ℝ} (hc : 0 < c) (N : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 1 ≤ x → (1 + x) ^ P' * x ^ N * Real.exp (-c * x) ≤ K / x := by
  refine ⟨2 ^ (⌈P'⌉₊) * ((⌈P'⌉₊ + N + 1).factorial : ℝ) / c ^ (⌈P'⌉₊ + N + 1), by positivity,
    fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hkey : x ^ (⌈P'⌉₊ + N + 1) * Real.exp (-c * x)
      ≤ ((⌈P'⌉₊ + N + 1).factorial : ℝ) / c ^ (⌈P'⌉₊ + N + 1) := by
    have hE : (c * x) ^ (⌈P'⌉₊ + N + 1) / ((⌈P'⌉₊ + N + 1).factorial : ℝ)
        ≤ Real.exp (c * x) :=
      Real.pow_div_factorial_le_exp (c * x) (by positivity) _
    have hfpos : (0 : ℝ) < ((⌈P'⌉₊ + N + 1).factorial : ℝ) := by positivity
    have h1 : (c * x) ^ (⌈P'⌉₊ + N + 1) ≤ ((⌈P'⌉₊ + N + 1).factorial : ℝ) * Real.exp (c * x) := by
      have h0 := (div_le_iff₀ hfpos).mp hE
      exact h0.trans_eq (mul_comm _ _)
    rw [le_div_iff₀ (pow_pos hc _), neg_mul, Real.exp_neg]
    rw [show x ^ (⌈P'⌉₊ + N + 1) * (Real.exp (c * x))⁻¹ * c ^ (⌈P'⌉₊ + N + 1)
        = (c * x) ^ (⌈P'⌉₊ + N + 1) / Real.exp (c * x) by ring]
    rw [div_le_iff₀ (Real.exp_pos _)]
    exact h1
  have hp1 : (1 + x) ^ P' ≤ 2 ^ (⌈P'⌉₊) * x ^ (⌈P'⌉₊) := by
    calc (1 + x) ^ P' ≤ (1 + x) ^ ((⌈P'⌉₊ : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil P')
      _ = (1 + x) ^ (⌈P'⌉₊) := Real.rpow_natCast _ _
      _ ≤ (2 * x) ^ (⌈P'⌉₊) := pow_le_pow_left₀ (by linarith) (by linarith) _
      _ = 2 ^ (⌈P'⌉₊) * x ^ (⌈P'⌉₊) := mul_pow _ _ _
  rw [le_div_iff₀ hx0]
  have h2 : (1 + x) ^ P' * x ^ N * Real.exp (-c * x) * x
      ≤ (2 ^ (⌈P'⌉₊) * x ^ (⌈P'⌉₊)) * x ^ N * Real.exp (-c * x) * x := by
    apply mul_le_mul_of_nonneg_right _ hx0.le
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_right hp1 (by positivity)
  calc (1 + x) ^ P' * x ^ N * Real.exp (-c * x) * x
      ≤ (2 ^ (⌈P'⌉₊) * x ^ (⌈P'⌉₊)) * x ^ N * Real.exp (-c * x) * x := h2
    _ = 2 ^ (⌈P'⌉₊) * (x ^ (⌈P'⌉₊ + N + 1) * Real.exp (-c * x)) := by ring
    _ ≤ 2 ^ (⌈P'⌉₊) * (((⌈P'⌉₊ + N + 1).factorial : ℝ) / c ^ (⌈P'⌉₊ + N + 1)) :=
        mul_le_mul_of_nonneg_left hkey (by positivity)
    _ = 2 ^ (⌈P'⌉₊) * ((⌈P'⌉₊ + N + 1).factorial : ℝ) / c ^ (⌈P'⌉₊ + N + 1) := by ring

/-- Norm of `a` is at most the norm of `b` plus the norm of `a - b`. -/
private theorem anchorTaylor_norm_le_add_sub (a b : ℂ) : ‖a‖ ≤ ‖b‖ + ‖a - b‖ := by
  have := norm_add_le b (a - b)
  simpa using this

open Metric in
/-- Base case: an anchor `R' ≤ s`, with a bound `G` on the capped disc. -/
private theorem anchorTaylor_base {d : ℕ} (hd : 0 < d) {r s G R' : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hG : 0 ≤ G) (hR' : 0 < R') (hRs : R' ≤ s) (F : ℂ → ℂ) (N : ℕ) (z : ℂ) (hz : ‖z‖ < r)
    (hzR : ‖z‖ ^ d * R' < 128 * s)
    (hf : ∀ ζ : ℂ, ‖ζ‖ < 2 * r → ‖ζ‖ ^ d * R' < 128 * s → AnalyticAt ℂ F ζ)
    (hbd : ∀ ζ : ℂ, ‖ζ‖ < 2 * r → ‖ζ‖ ^ d * R' < 128 * s → ‖F ζ‖ ≤ G) :
    ‖F z - ∑ α ∈ Finset.range N, (iteratedDeriv α F 0 / (α.factorial : ℂ)) * z ^ α‖
      ≤ ((N : ℝ) + 1) * G * (2 * (1 / (2 * r) + 2)) ^ N * ‖z‖ ^ N := by
  obtain ⟨ρ, hρ0, hzρ, hρ2r, hρd, hinv⟩ := anchorTaylor_cap hd hr hs hR' z hz hzR
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
  have ht0 : 0 < (‖z‖ + ρ) / 2 := by positivity
  have htρ : (‖z‖ + ρ) / 2 < ρ := by linarith
  have hzt : ‖z‖ ≤ (‖z‖ + ρ) / 2 := by linarith
  have hinvt : 1 / ((‖z‖ + ρ) / 2) ≤ 2 * (1 / (2 * r) + 2) := by
    have h3 : R' / (128 * s) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have h1 := anchorTaylor_inv_half hρ0 (show ρ / 2 ≤ (‖z‖ + ρ) / 2 by linarith)
    linarith
  have hpiece := anchorTaylor_piece F ht0 htρ
    (fun ζ hζ => hf ζ (lt_of_lt_of_le hζ hρ2r) (hρd ζ hζ))
    (fun ζ hζ => hbd ζ (by rw [hζ]; exact lt_of_lt_of_le htρ hρ2r)
      (hρd ζ (by rw [hζ]; exact htρ)))
    N z hzt
  have hq : ‖z‖ / ((‖z‖ + ρ) / 2) ≤ ‖z‖ * (2 * (1 / (2 * r) + 2)) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hinvt hz0
  calc _ ≤ ((N : ℝ) + 1) * G * (‖z‖ / ((‖z‖ + ρ) / 2)) ^ N := hpiece
    _ ≤ ((N : ℝ) + 1) * G * (‖z‖ * (2 * (1 / (2 * r) + 2))) ^ N :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg hz0 ht0.le) hq N)
          (by positivity)
    _ = ((N : ℝ) + 1) * G * (2 * (1 / (2 * r) + 2)) ^ N * ‖z‖ ^ N := by
        rw [mul_pow ‖z‖]
        ring

open Metric in
/-- Telescoping step: the difference of two anchors `R'` and `R'/2` has Taylor remainder bounded
by the exponential decay of the anchor difference, divided by `R'/2`. -/
private theorem anchorTaylor_step (Fa Fb : ℂ → ℂ) {d : ℕ} (hd : 0 < d) {r s A c P' K : ℝ}
    (hr : 0 < r) (hs : 2 ≤ s) (hA : 0 ≤ A) (N : ℕ)
    (hK : ∀ x : ℝ, 1 ≤ x → (1 + x) ^ P' * x ^ N * Real.exp (-c * x) ≤ K / x)
    {R' : ℝ} (hRs : s < R') (z : ℂ) (hz : ‖z‖ < r) (hzR : ‖z‖ ^ d * R' < 128 * s)
    (hFa : ∀ ζ : ℂ, ‖ζ‖ < 2 * r → ‖ζ‖ ^ d * R' < 128 * s → AnalyticAt ℂ Fa ζ)
    (hFb : ∀ ζ : ℂ, ‖ζ‖ < 2 * r → ‖ζ‖ ^ d * R' < 128 * s → AnalyticAt ℂ Fb ζ)
    (hdiff : ∀ ζ : ℂ, ‖ζ‖ < 2 * r → ‖ζ‖ ^ d * R' < 128 * s →
      ‖Fb ζ - Fa ζ‖ ≤ A * (1 + R' / 2) ^ P' * Real.exp (-c * (R' / 2))) :
    ‖(Fa z - ∑ α ∈ Finset.range N, (iteratedDeriv α Fa 0 / (α.factorial : ℂ)) * z ^ α)
        - (Fb z - ∑ α ∈ Finset.range N, (iteratedDeriv α Fb 0 / (α.factorial : ℂ)) * z ^ α)‖
      ≤ ((N : ℝ) + 1) * A * (4 * (1 / (2 * r) + 2)) ^ N * K * ‖z‖ ^ N / (R' / 2) := by
  have hR'1 : 1 ≤ R' / 2 := by linarith
  have hR'1' : 1 ≤ R' := by linarith
  have hR'pos : 0 < R' := by linarith
  have hs0 : 0 < s := by linarith
  obtain ⟨ρ, hρ0, hzρ, hρ2r, hρd, hinv⟩ := anchorTaylor_cap hd hr hs0 hR'pos z hz hzR
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
  have ht0 : 0 < (‖z‖ + ρ) / 2 := by positivity
  have htρ : (‖z‖ + ρ) / 2 < ρ := by linarith
  have hzt : ‖z‖ ≤ (‖z‖ + ρ) / 2 := by linarith
  have hinvt : 1 / ((‖z‖ + ρ) / 2) ≤ 2 * ((1 / (2 * r) + 2) * R') := by
    have h1 := anchorTaylor_inv_half hρ0 (show ρ / 2 ≤ (‖z‖ + ρ) / 2 by linarith)
    have h3 : R' / (128 * s) ≤ R' := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have h4 : 1 / (2 * r) ≤ 1 / (2 * r) * R' := le_mul_of_one_le_right (by positivity) hR'1'
    have h5 : 1 / ρ ≤ 1 / (2 * r) * R' + 2 * R' := by linarith
    nlinarith
  have hq : ‖z‖ / ((‖z‖ + ρ) / 2) ≤ ‖z‖ * (2 * ((1 / (2 * r) + 2) * R')) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hinvt hz0
  have hpiece := anchorTaylor_piece (fun ζ => Fa ζ - Fb ζ) (B := A * (1 + R' / 2) ^ P' *
      Real.exp (-c * (R' / 2))) ht0 htρ
    (fun ζ hζ => (hFa ζ (lt_of_lt_of_le hζ hρ2r) (hρd ζ hζ)).sub
      (hFb ζ (lt_of_lt_of_le hζ hρ2r) (hρd ζ hζ)))
    (fun ζ hζ => by
      have h := hdiff ζ (by rw [hζ]; exact lt_of_lt_of_le htρ hρ2r)
        (hρd ζ (by rw [hζ]; exact htρ))
      show ‖Fa ζ - Fb ζ‖ ≤ _
      rw [norm_sub_rev]
      exact h)
    N z hzt
  have h0a : ‖(0 : ℂ)‖ ^ d * R' < 128 * s := by
    rw [norm_zero, zero_pow hd.ne', zero_mul]
    positivity
  have h0r : ‖(0 : ℂ)‖ < 2 * r := by
    rw [norm_zero]
    positivity
  have hitD : ∀ α : ℕ, iteratedDeriv α (fun ζ => Fa ζ - Fb ζ) 0
      = iteratedDeriv α Fa 0 - iteratedDeriv α Fb 0 := fun α =>
    iteratedDeriv_fun_sub (AnalyticAt.contDiffAt (hFa 0 h0r h0a))
      (AnalyticAt.contDiffAt (hFb 0 h0r h0a))
  have hsum : ∑ α ∈ Finset.range N,
      (iteratedDeriv α (fun ζ => Fa ζ - Fb ζ) 0 / (α.factorial : ℂ)) * z ^ α
      = (∑ α ∈ Finset.range N, (iteratedDeriv α Fa 0 / (α.factorial : ℂ)) * z ^ α)
        - ∑ α ∈ Finset.range N, (iteratedDeriv α Fb 0 / (α.factorial : ℂ)) * z ^ α := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [hitD α]
    ring
  have heq : (Fa z - ∑ α ∈ Finset.range N, (iteratedDeriv α Fa 0 / (α.factorial : ℂ)) * z ^ α)
        - (Fb z - ∑ α ∈ Finset.range N, (iteratedDeriv α Fb 0 / (α.factorial : ℂ)) * z ^ α)
      = (fun ζ => Fa ζ - Fb ζ) z
        - ∑ α ∈ Finset.range N,
          (iteratedDeriv α (fun ζ => Fa ζ - Fb ζ) 0 / (α.factorial : ℂ)) * z ^ α := by
    rw [hsum]
    ring
  rw [heq]
  calc _ ≤ ((N : ℝ) + 1) * (A * (1 + R' / 2) ^ P' * Real.exp (-c * (R' / 2)))
        * (‖z‖ / ((‖z‖ + ρ) / 2)) ^ N := hpiece
    _ ≤ ((N : ℝ) + 1) * (A * (1 + R' / 2) ^ P' * Real.exp (-c * (R' / 2)))
        * (‖z‖ * (2 * ((1 / (2 * r) + 2) * R'))) ^ N :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg hz0 ht0.le) hq N)
          (by positivity)
    _ = ((N : ℝ) + 1) * A * (4 * (1 / (2 * r) + 2)) ^ N * ‖z‖ ^ N
        * ((1 + R' / 2) ^ P' * (R' / 2) ^ N * Real.exp (-c * (R' / 2))) := by
        have hp : (2 * ((1 / (2 * r) + 2) * R')) ^ N
            = (4 * (1 / (2 * r) + 2)) ^ N * (R' / 2) ^ N := by
          rw [← mul_pow]
          congr 1
          ring
        rw [mul_pow ‖z‖, hp]
        ring
    _ ≤ ((N : ℝ) + 1) * A * (4 * (1 / (2 * r) + 2)) ^ N * ‖z‖ ^ N * (K / (R' / 2)) :=
        mul_le_mul_of_nonneg_left (hK (R' / 2) hR'1) (by positivity)
    _ = ((N : ℝ) + 1) * A * (4 * (1 / (2 * r) + 2)) ^ N * K * ‖z‖ ^ N / (R' / 2) := by
        ring

open Metric in
/-- Induction over the dyadic anchors `R' ≤ 2^n s`. -/
private theorem anchorTaylor_induction (F : ℝ → ℂ → ℂ) {d : ℕ} (hd : 0 < d) {r G A c P' K : ℝ}
    (hr : 0 < r) (hG : 0 ≤ G) (hA : 0 ≤ A) (hK0 : 0 ≤ K) (N : ℕ)
    (hK : ∀ x : ℝ, 1 ≤ x → (1 + x) ^ P' * x ^ N * Real.exp (-c * x) ≤ K / x)
    (s R : ℝ) (hs : 2 ≤ s)
    (H1 : ∀ R' : ℝ, s < 2 * R' → R' ≤ R → ∀ z : ℂ, ‖z‖ < 2 * r →
      ‖z‖ ^ d * R' < 128 * s → AnalyticAt ℂ (F R') z)
    (H2 : ∀ R' : ℝ, s < 2 * R' → R' ≤ R → ∀ z : ℂ, ‖z‖ < 2 * r →
      ‖z‖ ^ d * R' < 128 * s → ‖F R' z‖ ≤ G)
    (H3 : ∀ R' R'' : ℝ, 1 ≤ R' → R' ≤ R'' → R'' ≤ 2 * R' → s < 2 * R' → R'' ≤ R →
      ∀ z : ℂ, ‖z‖ < 2 * r → ‖z‖ ^ d * R'' < 128 * s →
        ‖F R' z - F R'' z‖ ≤ A * (1 + R') ^ P' * Real.exp (-c * R'))
    (z : ℂ) (hz : ‖z‖ < r) :
    ∀ n : ℕ, ∀ R' : ℝ, R' ≤ 2 ^ n * s → s < 2 * R' → R' ≤ R → ‖z‖ ^ d * R' < 128 * s →
      ‖F R' z - ∑ α ∈ Finset.range N, (iteratedDeriv α (F R') 0 / (α.factorial : ℂ)) * z ^ α‖
        ≤ (((N : ℝ) + 1) * G * (2 * (1 / (2 * r) + 2)) ^ N
          + 2 * (((N : ℝ) + 1) * A * (4 * (1 / (2 * r) + 2)) ^ N * K) * (1 - 1 / R')) * ‖z‖ ^ N := by
  have base : ∀ R' : ℝ, R' ≤ s → s < 2 * R' → R' ≤ R → ‖z‖ ^ d * R' < 128 * s →
      ‖F R' z - ∑ α ∈ Finset.range N, (iteratedDeriv α (F R') 0 / (α.factorial : ℂ)) * z ^ α‖
        ≤ (((N : ℝ) + 1) * G * (2 * (1 / (2 * r) + 2)) ^ N
          + 2 * (((N : ℝ) + 1) * A * (4 * (1 / (2 * r) + 2)) ^ N * K) * (1 - 1 / R')) * ‖z‖ ^ N := by
    intro R' hRs hsR' hR'R hzR'
    have hR'pos : 0 < R' := by linarith
    have hR'1 : 1 ≤ R' := by linarith
    have hb := anchorTaylor_base hd hr (by linarith) hG hR'pos hRs (F R') N z hz hzR'
      (fun ζ h1 h2 => H1 R' hsR' hR'R ζ h1 h2) (fun ζ h1 h2 => H2 R' hsR' hR'R ζ h1 h2)
    have hU : 0 ≤ 2 * (((N : ℝ) + 1) * A * (4 * (1 / (2 * r) + 2)) ^ N * K) * (1 - 1 / R') := by
      apply mul_nonneg
      · positivity
      · have h1 : 0 ≤ 1 / R' := by positivity
        have h2 : 1 / R' ≤ 1 := by
          rw [div_le_one hR'pos]
          exact hR'1
        linarith
    refine le_trans hb (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg z) N))
    linarith
  intro n
  induction n with
  | zero =>
    intro R' hR'n hsR' hR'R hzR'
    exact base R' (by simpa using hR'n) hsR' hR'R hzR'
  | succ n ih =>
    intro R' hR'n hsR' hR'R hzR'
    by_cases hRs : R' ≤ s
    · exact base R' hRs hsR' hR'R hzR'
    · have hRs' : s < R' := not_le.mp hRs
      have hR'pos : 0 < R' := by linarith
      have hR'1 : 1 ≤ R' / 2 := by linarith
      have hFa : ∀ ζ : ℂ, ‖ζ‖ < 2 * r → ‖ζ‖ ^ d * R' < 128 * s → AnalyticAt ℂ (F R') ζ :=
        fun ζ h1 h2 => H1 R' hsR' hR'R ζ h1 h2
      have hFb : ∀ ζ : ℂ, ‖ζ‖ < 2 * r → ‖ζ‖ ^ d * R' < 128 * s → AnalyticAt ℂ (F (R' / 2)) ζ :=
        fun ζ h1 h2 => H1 (R' / 2) (by linarith) (by linarith) ζ h1
          (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) h2)
      have hdiff : ∀ ζ : ℂ, ‖ζ‖ < 2 * r → ‖ζ‖ ^ d * R' < 128 * s →
          ‖F (R' / 2) ζ - F R' ζ‖ ≤ A * (1 + R' / 2) ^ P' * Real.exp (-c * (R' / 2)) :=
        fun ζ h1 h2 => H3 (R' / 2) R' hR'1 (by linarith) (by linarith) (by linarith) hR'R ζ h1 h2
      have hstep := anchorTaylor_step (F R') (F (R' / 2)) hd hr hs hA N hK hRs' z hz hzR'
        hFa hFb hdiff
      have hih := ih (R' / 2) (by rw [pow_succ] at hR'n; linarith) (by linarith) (by linarith)
        (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hzR')
      have htri := anchorTaylor_norm_le_add_sub
        (F R' z - ∑ α ∈ Finset.range N, (iteratedDeriv α (F R') 0 / (α.factorial : ℂ)) * z ^ α)
        (F (R' / 2) z - ∑ α ∈ Finset.range N,
          (iteratedDeriv α (F (R' / 2)) 0 / (α.factorial : ℂ)) * z ^ α)
      have hne : R' ≠ 0 := hR'pos.ne'
      calc _ ≤ _ := htri
        _ ≤ ((((N : ℝ) + 1) * G * (2 * (1 / (2 * r) + 2)) ^ N
              + 2 * (((N : ℝ) + 1) * A * (4 * (1 / (2 * r) + 2)) ^ N * K) * (1 - 1 / (R' / 2)))
              * ‖z‖ ^ N)
            + ((N : ℝ) + 1) * A * (4 * (1 / (2 * r) + 2)) ^ N * K * ‖z‖ ^ N / (R' / 2) :=
          add_le_add hih hstep
        _ = (((N : ℝ) + 1) * G * (2 * (1 / (2 * r) + 2)) ^ N
              + 2 * (((N : ℝ) + 1) * A * (4 * (1 / (2 * r) + 2)) ^ N * K) * (1 - 1 / R')) * ‖z‖ ^ N := by
          field_simp
          ring

/-- A family `F R'` of functions of the profile ratio `z`, analytic and bounded by `G` on the capped discs
`{‖z‖ < 2 r, ‖z‖^d R' < 128 s}` for every anchor `R'` with `s < 2 R' ≤ 2 R`, and stable under neighbouring anchors with an exponentially
small error, has Taylor remainders of order `N` at `0` bounded by `C_N ‖z‖^N` on `{‖z‖ < r, ‖z‖^d R < 128 s}`, uniformly in `R` and `s`.
Proof sketch. Let `K ≥ 0` be least with `R_K := R / 2^K ≤ s` (so `R_K > s/2 ≥ 1`; `K = 0` if `R ≤ s`), `R_k := R / 2^k`. Write `T_N f` for the
Taylor polynomial of degree `< N` at `0` (linear in `f`), so `F_R - T_N F_R = (F_{R_K} - T_N F_{R_K}) + ∑_{k<K} (D_k - T_N D_k)`,
`D_k := F_{R_k} - F_{R_{k+1}}`. Fix `z` with `‖z‖ < r`, `‖z‖^d R < 128 s`. Each piece `f` is analytic on the disc `‖ζ‖ < ρ_k :=
min (2 r) ((128 s / R_k)^{1/d})` (the cap at the larger anchor `R_k`; `R_{k+1} < R_k`), and `‖z‖ < ρ_k` (`R_k ≤ R`). On the circle of radius
`t_k ∈ (‖z‖, ρ_k)`, `t_k := min ((‖z‖ + 2 r)/2) (((‖z‖^d + 128 s/R_k)/2)^{1/d})`, the Taylor coefficients satisfy `‖c_j‖ ≤ M_k / t_k^j`
(Cauchy, `M_k` the sup of `‖f‖` on the circle), so `‖T_N f‖ ≤ N M_k` on it, and `g := (f - T_N f)/ζ^N` (analytic, removable at `0`) is
`≤ (N + 1) M_k / t_k^N` on the circle, hence at `z` (maximum modulus, `Complex.norm_le_of_forall_mem_frontier_norm_le` on the disc):
`‖f z - T_N f z‖ ≤ (N + 1) M_k (‖z‖ / t_k)^N`. Now `t_k ≥ min (r, (64 s / R_k)^{1/d})`. Bottom piece: `M_K ≤ G`, `64 s / R_K ≥ 64`, so the bound is
`(N+1) G ‖z‖^N max (r^{-N}, 1)`. Differences: `M_k ≤ A (1 + R_{k+1})^{P'} e^{-c R_{k+1}}` (anchor stability with `R' = R_{k+1}`, `R'' = R_k = 2 R'`,
`s < 2 R_{k+1}` since `R_{k+1} ≥ R_K > s/2`), and `t_k^{-N} ≤ max (r^{-N}, (R_k/(64 s))^{N/d}) ≤ max (r^{-N}, R_k^{N/d})` (`s ≥ 2`); the sum over
`k` of `(1 + R_{k+1})^{P'} (2 R_{k+1})^{N/d} e^{-c R_{k+1}}` over the dyadic values `R_{k+1} ≥ 1` is bounded by a constant depending only on
`P', N, d, c` (each dyadic interval `[2^j, 2^{j+1})` contains at most one `R_{k+1}`; `∑_j (1 + 2^{j+1})^{P'} 2^{(j+2)N/d} e^{-c 2^j} < ∞`).
Source: `06-additive.tex:978–1020` (finite-anchor kernels and their power-accurate retirement). -/
theorem taylor_remainder_of_anchor_family {d : ℕ} (hd : 0 < d) {r G A c P' : ℝ} (hr : 0 < r) (hG : 0 ≤ G)
    (hA : 0 ≤ A) (hc : 0 < c) (hP' : 0 ≤ P') (N : ℕ) :
    ∃ CN : ℝ, 0 < CN ∧ ∀ (F : ℝ → ℂ → ℂ) (s R : ℝ), 2 ≤ s → s < 2 * R →
      (∀ R', s < 2 * R' → R' ≤ R → ∀ z : ℂ, ‖z‖ < 2 * r → ‖z‖ ^ d * R' < 128 * s → AnalyticAt ℂ (F R') z) →
      (∀ R', s < 2 * R' → R' ≤ R → ∀ z : ℂ, ‖z‖ < 2 * r → ‖z‖ ^ d * R' < 128 * s → ‖F R' z‖ ≤ G) →
      (∀ R' R'', 1 ≤ R' → R' ≤ R'' → R'' ≤ 2 * R' → s < 2 * R' → R'' ≤ R → ∀ z : ℂ, ‖z‖ < 2 * r →
          ‖z‖ ^ d * R'' < 128 * s → ‖F R' z - F R'' z‖ ≤ A * (1 + R') ^ P' * Real.exp (-c * R')) →
      ∀ z : ℂ, ‖z‖ < r → ‖z‖ ^ d * R < 128 * s →
        ‖F R z - ∑ α ∈ Finset.range N, (iteratedDeriv α (F R) 0 / (α.factorial : ℂ)) * z ^ α‖ ≤ CN * ‖z‖ ^ N := by
  obtain ⟨K, hK0, hK⟩ := anchorTaylor_poly (P' := P') hc N
  have hK5 : 0 ≤ ((N : ℝ) + 1) * A * (4 * (1 / (2 * r) + 2)) ^ N * K := by
    have : (0 : ℝ) ≤ 4 * (1 / (2 * r) + 2) := by positivity
    positivity
  refine ⟨((N : ℝ) + 1) * G * (2 * (1 / (2 * r) + 2)) ^ N
      + 2 * (((N : ℝ) + 1) * A * (4 * (1 / (2 * r) + 2)) ^ N * K) + 1, by positivity, ?_⟩
  intro F s R hs hsR H1 H2 H3 z hz hzR
  have hs0 : 0 < s := by linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (R / s) one_lt_two
  have hRn : R ≤ 2 ^ n * s := by
    have := (div_lt_iff₀ hs0).mp hn
    linarith
  have key := anchorTaylor_induction F hd hr hG hA hK0 N hK s R hs H1 H2 H3 z hz n R hRn hsR
    le_rfl hzR
  have hR1 : 0 < R := by linarith
  have h1R : 0 ≤ 1 / R := by positivity
  have hU : 2 * (((N : ℝ) + 1) * A * (4 * (1 / (2 * r) + 2)) ^ N * K) * (1 - 1 / R)
      ≤ 2 * (((N : ℝ) + 1) * A * (4 * (1 / (2 * r) + 2)) ^ N * K) := by
    have h2 : 0 ≤ 2 * (((N : ℝ) + 1) * A * (4 * (1 / (2 * r) + 2)) ^ N * K) * (1 / R) :=
      mul_nonneg (by linarith) h1R
    nlinarith
  refine le_trans key (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg z) N))
  linarith

end Hilbert16.AdditiveA
