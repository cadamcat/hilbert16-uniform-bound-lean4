import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
/-! # Holomorphic functions of two variables that are small along a logarithmic curve -/

noncomputable section

namespace Hilbert16.AdditiveA

open Filter Topology

/-- A polynomial in a real variable with complex coefficients that tends to zero at `-∞` has zero
coefficients. -/
private lemma logCurve_coeff_eq_zero_of_tendsto (A : ℕ → ℂ) :
    ∀ n : ℕ, Tendsto (fun L : ℝ => ∑ k ∈ Finset.range (n + 1), A k * (L : ℂ) ^ k) atBot (𝓝 0) →
      ∀ k ≤ n, A k = 0 := by
  intro n
  induction n with
  | zero =>
    intro h k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one] at h
    exact tendsto_nhds_unique tendsto_const_nhds h
  | succ n ih =>
    intro h
    have hinv : Tendsto (fun L : ℝ => ((L : ℂ)⁻¹)) atBot (𝓝 0) := by
      have h2 := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atBot_zero (𝕜 := ℝ))
      simpa [Function.comp_def] using h2
    have hprod := h.mul (hinv.pow (n + 1))
    rw [zero_mul] at hprod
    have hlim : Tendsto (fun L : ℝ => A (n + 1) +
        ∑ k ∈ Finset.range (n + 1), A k * ((L : ℂ)⁻¹) ^ (n + 1 - k)) atBot
        (𝓝 (A (n + 1) + ∑ k ∈ Finset.range (n + 1), A k * 0)) := by
      refine tendsto_const_nhds.add (tendsto_finsetSum _ fun k hk => ?_)
      have hk' : n + 1 - k ≠ 0 := by
        have := Finset.mem_range.1 hk
        omega
      have h3 := (hinv.pow (n + 1 - k)).const_mul (A k)
      rwa [zero_pow hk'] at h3
    have heq : ∀ᶠ L : ℝ in atBot,
        (∑ k ∈ Finset.range (n + 1 + 1), A k * (L : ℂ) ^ k) * ((L : ℂ)⁻¹) ^ (n + 1) =
          A (n + 1) + ∑ k ∈ Finset.range (n + 1), A k * ((L : ℂ)⁻¹) ^ (n + 1 - k) := by
      filter_upwards [eventually_le_atBot (-1 : ℝ)] with L hL
      have hL0 : (L : ℂ) ≠ 0 := by
        rw [Complex.ofReal_ne_zero]
        linarith
      rw [Finset.sum_range_succ, add_mul, Finset.sum_mul, add_comm]
      congr 1
      · rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hL0, one_pow, mul_one]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hk' := Finset.mem_range.1 hk
        have hsplit : ((L : ℂ)⁻¹) ^ (n + 1) = ((L : ℂ)⁻¹) ^ k * ((L : ℂ)⁻¹) ^ (n + 1 - k) := by
          rw [← pow_add]
          congr 1
          omega
        rw [hsplit, mul_assoc, ← mul_assoc ((L : ℂ) ^ k), ← mul_pow, mul_inv_cancel₀ hL0, one_pow,
          one_mul]
    have htop : A (n + 1) = 0 := by
      have h4 := tendsto_nhds_unique (hprod.congr' heq) hlim
      simpa using h4.symm
    intro k hk
    rcases Nat.lt_or_ge k (n + 1) with hkn | hkn
    · refine ih ?_ k (by omega)
      have h5 : (fun L : ℝ => ∑ k ∈ Finset.range (n + 1 + 1), A k * (L : ℂ) ^ k) =
          fun L : ℝ => ∑ k ∈ Finset.range (n + 1), A k * (L : ℂ) ^ k := by
        funext L
        rw [Finset.sum_range_succ, htop, zero_mul, add_zero]
      rwa [h5] at h
    · have : k = n + 1 := by omega
      rw [this]
      exact htop

/-- `e^L (1 + |L|)^m → 0` as `L → -∞`. -/
private lemma logCurve_exp_tendsto (m : ℕ) :
    Tendsto (fun L : ℝ => Real.exp L * (1 + |L|) ^ m) atBot (𝓝 0) := by
  have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m
  have h2 : Tendsto (fun L : ℝ => 1 + -L) atBot atTop :=
    tendsto_atTop_add_const_left _ 1 tendsto_neg_atBot_atTop
  have h3 := (h1.comp h2).const_mul (Real.exp 1)
  rw [mul_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_le_atBot (0 : ℝ)] with L hL
  simp only [Function.comp]
  rw [abs_of_nonpos hL]
  have h4 : Real.exp 1 * Real.exp (-(1 + -L)) = Real.exp L := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc Real.exp 1 * ((1 + -L) ^ m * Real.exp (-(1 + -L)))
      = (Real.exp 1 * Real.exp (-(1 + -L))) * (1 + -L) ^ m := by ring
    _ = Real.exp L * (1 + -L) ^ m := by rw [h4]

/-- A continuous multilinear map on the diagonal `w₁ + μ w₂` is a polynomial in `μ`. -/
private lemma logCurve_expand {n : ℕ} (f : ContinuousMultilinearMap ℂ (fun _ : Fin n => ℂ × ℂ) ℂ)
    (w₁ w₂ : ℂ × ℂ) (μ : ℂ) :
    f (fun _ => w₁ + μ • w₂) = ∑ k ∈ Finset.range (n + 1),
      (∑ s ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun s => s.card = k),
        f (s.piecewise (fun _ => w₂) (fun _ => w₁))) * μ ^ k := by
  classical
  have h1 : (fun _ : Fin n => w₁ + μ • w₂) = (fun _ => μ • w₂) + (fun _ => w₁) := by
    funext i
    simp [add_comm]
  rw [h1, f.map_add_univ]
  have h2 : ∀ s : Finset (Fin n), f (s.piecewise (fun _ => μ • w₂) (fun _ => w₁)) =
      μ ^ s.card * f (s.piecewise (fun _ => w₂) (fun _ => w₁)) := by
    intro s
    have h3 : s.piecewise (fun _ => μ • w₂) (fun _ => w₁) =
        s.piecewise (fun i => (fun _ => μ) i • (s.piecewise (fun _ => w₂) (fun _ => w₁)) i)
          (s.piecewise (fun _ => w₂) (fun _ => w₁)) := by
      funext i
      by_cases hi : i ∈ s <;> simp [Finset.piecewise, hi]
    rw [h3, f.map_piecewise_smul, Finset.prod_const, smul_eq_mul]
  simp_rw [h2]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (n + 1))
    (g := Finset.card) (fun s _ => by
      rw [Finset.mem_range]
      have := Finset.card_le_univ s
      simp only [Fintype.card_fin] at this
      omega)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [(Finset.mem_filter.1 hs).2, mul_comm]

/-- A continuous multilinear map whose diagonal vanishes on the line `(a, μ b)` (`a, b ≠ 0`) has
vanishing diagonal. -/
private lemma logCurve_homog_zero {n : ℕ}
    (f : ContinuousMultilinearMap ℂ (fun _ : Fin n => ℂ × ℂ) ℂ) {a b : ℂ} (ha : a ≠ 0)
    (hb : b ≠ 0) (h : ∀ μ : ℂ, f (fun _ => (a, 0) + μ • (0, b)) = 0) :
    ∀ v : ℂ × ℂ, f (fun _ => v) = 0 := by
  have hne : ∀ v : ℂ × ℂ, v.1 ≠ 0 → f (fun _ => v) = 0 := by
    intro v hv
    have hv' : v = (v.1 / a) • ((a, 0) + (a * v.2 / (b * v.1)) • (0, b)) := by
      ext
      · simp
        field_simp
      · simp
        field_simp
    rw [hv']
    have h3 := f.map_smul_univ (fun _ => v.1 / a) (fun _ => (a, 0) + (a * v.2 / (b * v.1)) • (0, b))
    rw [h3, h, smul_zero]
  intro v
  by_cases hv : v.1 = 0
  · have hcont : Continuous fun x : ℂ => f (fun _ => (x, v.2)) :=
      f.coe_continuous.comp (continuous_pi fun _ => continuous_id.prodMk continuous_const)
    have hlim : Tendsto (fun x : ℂ => f (fun _ => (x, v.2))) (𝓝[≠] 0) (𝓝 (f (fun _ => (0, v.2)))) :=
      (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    have hev : (fun x : ℂ => f (fun _ => (x, v.2))) =ᶠ[𝓝[≠] (0 : ℂ)] fun _ => 0 := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact hne (x, v.2) hx
    have h4 := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev.symm)
    have hv2 : v = (0, v.2) := Prod.ext hv rfl
    rw [hv2]
    exact h4
  · exact hne v hv

/-- Along the logarithmic curve, the homogeneous parts of the power series of `D` at the origin
vanish below the order of smallness. -/
private lemma logCurve_vanish {D : ℂ × ℂ → ℂ} {p : FormalMultilinearSeries ℂ (ℂ × ℂ) ℂ}
    (hp : HasFPowerSeriesAt D p 0) {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) {K K' : ℕ} {C s₀ : ℝ}
    (hs₀ : 0 < s₀)
    (hcurve : ∀ s : ℝ, 0 < s → s < s₀ →
      ‖D (a * s, b * s * Real.log s)‖ ≤ C * s ^ K * (1 + |Real.log s|) ^ K') :
    ∀ n < K, ∀ v : ℂ × ℂ, p n (fun _ => v) = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hnK
  have ih' : ∀ k < n, ∀ v : ℂ × ℂ, p k (fun _ => v) = 0 := fun k hk => ih k hk (by omega)
  have hps : ∀ y, p.partialSum (n + 1) y = p n (fun _ => y) := by
    intro y
    rw [FormalMultilinearSeries.partialSum, Finset.sum_range_succ,
      Finset.sum_eq_zero (fun k hk => ih' k (Finset.mem_range.1 hk) y), zero_add]
  obtain ⟨c₁, hc₁⟩ := (hp.isBigO_sub_partialSum_pow (n + 1)).bound
  set u : ℝ → ℂ × ℂ := fun L => (a, 0) + (L : ℂ) • (0, b) with hu_def
  set γ : ℝ → ℂ × ℂ := fun L => (Real.exp L : ℂ) • u L with hγ_def
  have hγ_eq : ∀ L : ℝ, γ L = (a * (Real.exp L : ℂ), b * (Real.exp L : ℂ) * (L : ℂ)) := by
    intro L
    ext
    · simp [γ, u]
      ring
    · simp [γ, u]
      ring
  have hu_norm : ∀ L : ℝ, ‖u L‖ ≤ (‖a‖ + ‖b‖) * (1 + |L|) := by
    intro L
    have h1 : u L = (a, (L : ℂ) * b) := by
      ext <;> simp [u]
    rw [h1, Prod.norm_def]
    have hL : ‖(L : ℂ)‖ = |L| := Complex.norm_real L
    refine max_le ?_ ?_
    · nlinarith [norm_nonneg a, norm_nonneg b, abs_nonneg L]
    · rw [norm_mul, hL]
      nlinarith [norm_nonneg a, norm_nonneg b, abs_nonneg L]
  have hγ_norm : ∀ L : ℝ, ‖γ L‖ ≤ Real.exp L * ((‖a‖ + ‖b‖) * (1 + |L|)) := by
    intro L
    simp only [γ]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos L).le]
    exact mul_le_mul_of_nonneg_left (hu_norm L) (Real.exp_pos L).le
  have hγ_lim : Tendsto γ atBot (𝓝 0) := by
    refine squeeze_zero_norm hγ_norm ?_
    have h1 := (logCurve_exp_tendsto 1).const_mul (‖a‖ + ‖b‖)
    rw [mul_zero] at h1
    refine h1.congr fun L => ?_
    ring
  have hfγ : ∀ L : ℝ, p n (fun _ => γ L) = (Real.exp L : ℂ) ^ n * p n (fun _ => u L) := by
    intro L
    have h1 := (p n).map_smul_univ (fun _ => (Real.exp L : ℂ)) (fun _ => u L)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    exact h1
  set m := K' + n + 1 with hm
  set Cb := |C| + |c₁| * (‖a‖ + ‖b‖) ^ (n + 1) with hCb
  have hbound : ∀ᶠ L in atBot, ‖p n (fun _ => u L)‖ ≤ Cb * (Real.exp L * (1 + |L|) ^ m) := by
    have h1 := hγ_lim.eventually hc₁
    have h2 : ∀ᶠ L in atBot, Real.exp L < s₀ :=
      Real.tendsto_exp_atBot.eventually (gt_mem_nhds hs₀)
    filter_upwards [h1, h2, eventually_le_atBot (0 : ℝ)] with L h1 h2 h3
    set s := Real.exp L with hs_def
    set X := 1 + |L| with hX_def
    have hs : 0 < s := Real.exp_pos L
    have hs1 : s ≤ 1 := Real.exp_le_one_iff.2 h3
    have hX : 1 ≤ X := by
      have := abs_nonneg L
      linarith
    have hc := hcurve s hs h2
    rw [hs_def, Real.log_exp, ← hs_def, ← hγ_eq L] at hc
    rw [zero_add, hps, norm_pow, norm_norm] at h1
    have hfn : ‖p n (fun _ => γ L)‖ = s ^ n * ‖p n (fun _ => u L)‖ := by
      rw [hfγ L, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.le]
    have htri : ‖p n (fun _ => γ L)‖ ≤ ‖D (γ L)‖ + ‖D (γ L) - p n (fun _ => γ L)‖ := by
      have := norm_sub_le (D (γ L)) (D (γ L) - p n (fun _ => γ L))
      rwa [sub_sub_cancel] at this
    have hA : 0 ≤ ‖a‖ + ‖b‖ := add_nonneg (norm_nonneg a) (norm_nonneg b)
    have hγn : ‖γ L‖ ^ (n + 1) ≤ (s * ((‖a‖ + ‖b‖) * X)) ^ (n + 1) :=
      pow_le_pow_left₀ (norm_nonneg _) (hγ_norm L) _
    have hK : s ^ K ≤ s ^ n * s := by
      have h4 : K = n + (K - n) := by omega
      rw [h4, pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hs.le hs1 (by omega)) (pow_nonneg hs.le _)
    have hXK : X ^ K' ≤ X ^ m := pow_le_pow_right₀ hX (by omega)
    have hXn : X ^ (n + 1) ≤ X ^ m := pow_le_pow_right₀ hX (by omega)
    have hX0 : 0 ≤ X := by linarith
    have hsn : 0 < s ^ n := pow_pos hs n
    have e1 : C * s ^ K * X ^ K' ≤ |C| * (s ^ n * s) * X ^ m := by
      calc C * s ^ K * X ^ K' ≤ |C| * s ^ K * X ^ K' := by
            have := le_abs_self C
            have := pow_nonneg hs.le K
            have := pow_nonneg hX0 K'
            nlinarith [mul_nonneg (pow_nonneg hs.le K) (pow_nonneg hX0 K')]
        _ ≤ |C| * (s ^ n * s) * X ^ m := by
            gcongr
    have e2 : c₁ * ‖γ L‖ ^ (n + 1) ≤
        |c₁| * (s ^ n * s) * ((‖a‖ + ‖b‖) ^ (n + 1) * X ^ m) := by
      calc c₁ * ‖γ L‖ ^ (n + 1) ≤ |c₁| * ‖γ L‖ ^ (n + 1) :=
            mul_le_mul_of_nonneg_right (le_abs_self c₁) (pow_nonneg (norm_nonneg _) _)
        _ ≤ |c₁| * (s * ((‖a‖ + ‖b‖) * X)) ^ (n + 1) :=
            mul_le_mul_of_nonneg_left hγn (abs_nonneg _)
        _ = |c₁| * (s ^ n * s) * ((‖a‖ + ‖b‖) ^ (n + 1) * X ^ (n + 1)) := by
            rw [mul_pow, mul_pow, pow_succ s n]
            ring
        _ ≤ |c₁| * (s ^ n * s) * ((‖a‖ + ‖b‖) ^ (n + 1) * X ^ m) := by
            gcongr
    have hmain : s ^ n * ‖p n (fun _ => u L)‖ ≤ s ^ n * (Cb * (s * X ^ m)) := by
      rw [← hfn]
      calc ‖p n (fun _ => γ L)‖ ≤ ‖D (γ L)‖ + ‖D (γ L) - p n (fun _ => γ L)‖ := htri
        _ ≤ C * s ^ K * X ^ K' + c₁ * ‖γ L‖ ^ (n + 1) := add_le_add hc h1
        _ ≤ |C| * (s ^ n * s) * X ^ m +
            |c₁| * (s ^ n * s) * ((‖a‖ + ‖b‖) ^ (n + 1) * X ^ m) := add_le_add e1 e2
        _ = s ^ n * (Cb * (s * X ^ m)) := by rw [hCb]; ring
    exact le_of_mul_le_mul_left hmain hsn
  have hlim0 : Tendsto (fun L : ℝ => p n (fun _ => u L)) atBot (𝓝 0) := by
    refine squeeze_zero_norm' hbound ?_
    have h1 := (logCurve_exp_tendsto m).const_mul Cb
    rwa [mul_zero] at h1
  set A : ℕ → ℂ := fun k => ∑ s ∈ (Finset.univ : Finset (Finset (Fin n))).filter
      (fun s => s.card = k), p n (s.piecewise (fun _ => ((0 : ℂ), b)) (fun _ => (a, (0 : ℂ))))
    with hA_def
  have hexp : ∀ μ : ℂ, p n (fun _ => (a, 0) + μ • (0, b)) =
      ∑ k ∈ Finset.range (n + 1), A k * μ ^ k := fun μ => logCurve_expand (p n) _ _ μ
  have hAz := logCurve_coeff_eq_zero_of_tendsto A n (by
    refine hlim0.congr fun L => ?_
    exact hexp (L : ℂ))
  have hzero : ∀ μ : ℂ, p n (fun _ => (a, 0) + μ • (0, b)) = 0 := by
    intro μ
    rw [hexp]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [hAz k (by have := Finset.mem_range.1 hk; omega), zero_mul]
  exact logCurve_homog_zero (p n) ha hb hzero

/-- The Schwarz step on one complex line: if the homogeneous parts of `D` below order `K` vanish,
then `‖D (t v)‖ ≤ M (t / r)^K` for a unit vector `v` and `0 ≤ t < r`. -/
private lemma logCurve_schwarz {D : ℂ × ℂ → ℂ} {r M : ℝ} (hr : 0 < r)
    (hD : AnalyticOnNhd ℂ D (Metric.ball 0 r))
    (hM : ∀ z ∈ Metric.ball (0 : ℂ × ℂ) r, ‖D z‖ ≤ M)
    {p : FormalMultilinearSeries ℂ (ℂ × ℂ) ℂ} (hp : HasFPowerSeriesAt D p 0) {K : ℕ}
    (hvan : ∀ n < K, ∀ v : ℂ × ℂ, p n (fun _ => v) = 0)
    (v : ℂ × ℂ) (hv : ‖v‖ = 1) (t : ℝ) (ht0 : 0 ≤ t) (htr : t < r) :
    ‖D ((t : ℂ) • v)‖ ≤ M * (t / r) ^ K := by
  set u : ℂ →L[ℂ] ℂ × ℂ := ContinuousLinearMap.toSpanSingleton ℂ v with hu_def
  set g : ℂ → ℂ := D ∘ u with hg_def
  have hu : ∀ x : ℂ, u x = x • v := fun x => ContinuousLinearMap.toSpanSingleton_apply ℂ v x
  have hmaps : Set.MapsTo u (Metric.ball 0 r) (Metric.ball 0 r) := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx ⊢
    rw [hu, norm_smul, hv, mul_one]
    exact hx
  have hg : DifferentiableOn ℂ g (Metric.ball 0 r) :=
    hD.differentiableOn.comp u.differentiableOn hmaps
  have hgM : ∀ x ∈ Metric.ball (0 : ℂ) r, ‖g x‖ ≤ M := fun x hx => hM _ (hmaps hx)
  have hpg : HasFPowerSeriesAt g (p.compContinuousLinearMap u) 0 := by
    have h0 : u 0 = 0 := by rw [hu, zero_smul]
    have : HasFPowerSeriesAt D p (u 0) := by rw [h0]; exact hp
    exact this.compContinuousLinearMap
  set gk : ℕ → ℂ → ℂ := fun k => (Function.swap dslope (0 : ℂ))^[k] g with hgk_def
  have hgk0 : ∀ k < K, gk k 0 = 0 := by
    intro k hk
    have h1 := (hpg.has_fpower_series_iterate_dslope_fslope k).coeff_zero (fun _ => 1)
    simp only [gk]
    rw [← h1]
    have h2 : (FormalMultilinearSeries.fslope^[k] (p.compContinuousLinearMap u)) 0 (fun _ => 1) =
        (FormalMultilinearSeries.fslope^[k] (p.compContinuousLinearMap u)).coeff 0 := rfl
    rw [h2, FormalMultilinearSeries.coeff_iterate_fslope, zero_add, FormalMultilinearSeries.coeff,
      FormalMultilinearSeries.compContinuousLinearMap_apply]
    have h3 : (⇑u ∘ (1 : Fin k → ℂ)) = fun _ => v := by
      funext i
      simp [hu]
    rw [h3]
    exact hvan k hk v
  have hgk_succ : ∀ k, gk (k + 1) = dslope (gk k) 0 := by
    intro k
    simp only [gk]
    rw [Function.iterate_succ_apply']
  have hgk_diff : ∀ k, DifferentiableOn ℂ (gk k) (Metric.ball 0 r) := by
    intro k
    induction k with
    | zero => exact hg
    | succ k ih =>
      rw [hgk_succ]
      exact (Complex.differentiableOn_dslope (Metric.ball_mem_nhds 0 hr)).2 ih
  have hfac : ∀ k ≤ K, ∀ x : ℂ, g x = x ^ k * gk k x := by
    intro k
    induction k with
    | zero =>
      intro _ x
      simp [gk]
    | succ k ih =>
      intro hk x
      rw [ih (by omega) x]
      have h1 := sub_smul_dslope (gk k) 0 x
      rw [hgk0 k (by omega), sub_zero, sub_zero, smul_eq_mul] at h1
      rw [hgk_succ, ← h1]
      ring
  have hbound : ∀ ρ : ℝ, t < ρ → ρ < r → ‖D ((t : ℂ) • v)‖ ≤ M * (t / ρ) ^ K := by
    intro ρ htρ hρr
    have hρ : 0 < ρ := lt_of_le_of_lt ht0 htρ
    have hsub : Metric.closedBall (0 : ℂ) ρ ⊆ Metric.ball 0 r := Metric.closedBall_subset_ball hρr
    have hdc : DiffContOnCl ℂ (gk K) (Metric.ball 0 ρ) := by
      refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball 0 hρ.ne']
      exact (hgk_diff K).mono hsub
    have hfr : ∀ x ∈ frontier (Metric.ball (0 : ℂ) ρ), ‖gk K x‖ ≤ M / ρ ^ K := by
      intro x hx
      rw [frontier_ball 0 hρ.ne', mem_sphere_zero_iff_norm] at hx
      have h1 := hfac K le_rfl x
      have h2 := hgM x (hsub (mem_closedBall_zero_iff.2 hx.le))
      rw [h1, norm_mul, norm_pow, hx] at h2
      rw [le_div_iff₀ (pow_pos hρ K)]
      linarith
    have hin : (t : ℂ) ∈ closure (Metric.ball (0 : ℂ) ρ) := by
      rw [closure_ball 0 hρ.ne', mem_closedBall_zero_iff, Complex.norm_real,
        Real.norm_of_nonneg ht0]
      exact htρ.le
    have h3 := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdc hfr hin
    have h4 := hfac K le_rfl (t : ℂ)
    have h5 : D ((t : ℂ) • v) = g t := by
      simp only [g, Function.comp, hu]
    rw [h5, h4, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0]
    calc t ^ K * ‖gk K t‖ ≤ t ^ K * (M / ρ ^ K) :=
          mul_le_mul_of_nonneg_left h3 (pow_nonneg ht0 _)
      _ = M * (t / ρ) ^ K := by rw [div_pow]; ring
  have hlim : Tendsto (fun ρ : ℝ => M * (t / ρ) ^ K) (𝓝[<] r) (𝓝 (M * (t / r) ^ K)) := by
    have hc : ContinuousAt (fun ρ : ℝ => M * (t / ρ) ^ K) r :=
      continuousAt_const.mul ((continuousAt_const.div continuousAt_id hr.ne').pow K)
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT htr] with ρ hρ
  exact hbound ρ hρ.1 hρ.2

/- Proof sketch. Write `‖z‖` for the sup norm of `ℂ × ℂ` (`Prod` norm), so `Metric.ball 0 r` is the
polydisc. Assume `0 < r` (else the ball is empty).
(1) Lines. For `v : ℂ × ℂ` put `h_v λ := D (λ • v)`. For `‖v‖ ≤ 1 + ‖v‖` and `|λ| (1 + ‖v‖) < r` the
point is in the ball, so `h_v` is holomorphic on the disc of radius `r / (1 + ‖v‖)` and bounded by `M`
there; its Taylor coefficients `c_n v := iteratedDeriv n h_v 0 / n!` satisfy the Cauchy bound
`‖c_n v‖ ≤ M ((1 + ‖v‖) / r)^n` (`DifferentiableOn.hasFPowerSeriesOnBall`, `cauchyPowerSeries`,
`norm_cauchyPowerSeries_le`, or `Complex.norm_iteratedDeriv_le_...` on circles), and
`h_v λ = ∑ c_n v λ^n` on that disc.
(2) Homogeneous polynomials. `c_n v = (1/n!) iteratedFDeriv ℂ n D 0 (fun _ => v)`
(`iteratedDeriv_eq_iteratedFDeriv`, `ContinuousLinearMap.iteratedFDeriv_comp_right` for the linear map
`λ ↦ λ • v`, `D` analytic at `0`). Expanding `v = (a, b L) = a • e₁ + L • (b • e₂)` by multilinearity
(`ContinuousMultilinearMap.map_add_univ`, `map_smul_univ`), `p_n L := c_n (a, b L)` is a polynomial in
`L` of degree `≤ n`; and `p_n = 0` as a polynomial implies `c_n ≡ 0`: every `v = (v₁, v₂)` with
`v₁ ≠ 0` is `(v₁ / a) • (a, b L)` with `L = a v₂ / (b v₁)`, `c_n` is `n`-homogeneous, and the set
`v₁ ≠ 0` is dense with `c_n` continuous.
(3) Vanishing below `K`. Suppose some `c_n` with `n < K` is not identically zero and let `n₀` be the
least. By (2) `p_{n₀}` is a nonzero polynomial, so `‖p_{n₀} L‖ ≥ ε₀ > 0` for all real `L ≥ L₀`
(leading coefficient). The curve point at `s` is `s • (a, b L_s)` with `L_s = log s`
(as a real, then complex); for `s` small, by (1) with `v = (a, b L_s)`:
`‖D (a s, b s log s)‖ ≥ s^{n₀} ‖p_{n₀}(L_s)‖ - ∑_{n > n₀} M ((1 + ‖v‖) s / r)^n`
`≥ s^{n₀} (ε₀ - 2 M r^{-(n₀+1)} s (1 + |a| + |b| |log s|)^{n₀+1})`, using `|log s| → ∞` (so eventually
`L_s` is beyond `L₀` in modulus; work with `L = log s → -∞`, the polynomial bound holds as `|L| → ∞`)
and `s (1 + |log s|)^{n₀+1} → 0`. Against `hcurve`, `s^{n₀} ε₀ / 2 ≤ C s^K (1 + |log s|)^{K'}`
for all small `s`, which fails since `s^{K - n₀} (1 + |log s|)^{K'} → 0`. So `c_n ≡ 0` for `n < K`.
(4) Schwarz. Fix `z` in the ball with `z ≠ 0` and put `g λ := D (λ • (z / ‖z‖))` on `|λ| < r`
(`‖z / ‖z‖‖ = 1`): holomorphic, bounded by `M`, with Taylor coefficients `c_n (z/‖z‖) = 0` for
`n < K`. Then `g λ / λ^K` extends holomorphically (iterated `dslope`, `Complex.differentiableOn_dslope`
or the power series) and is bounded by `M / ρ^K` on `|λ| = ρ < r`; by the maximum modulus principle
(`Complex.norm_le_of_forall_mem_frontier_norm_le`) `‖g λ‖ ≤ M (|λ| / ρ)^K`, and `ρ → r` gives the claim
at `λ = ‖z‖`. At `z = 0`: `D 0 = c_0 0 = 0` if `K > 0` (and the claim is `‖D 0‖ ≤ M` if `K = 0`). -/
/-- A holomorphic function `D` on the polydisc `‖z‖ < r` of `ℂ × ℂ`, bounded by `M`, which along the
logarithmic curve `s ↦ (a s, b s log s)` (`s > 0` small, `a, b ≠ 0`) is `O(s^K (1 + |log s|)^{K'})`,
vanishes to order `K` at the origin: `‖D z‖ ≤ M (‖z‖ / r)^K` on the polydisc. Along the curve every
homogeneous part of degree `n` is `s^n` times a polynomial in `log s`, and that polynomial is nonzero
unless the part vanishes. Source: `06-additive.tex:1385–1400` (the bounded formal expansion of a
charge in `Q^{-1/d}` and `Q^{-1/d} log Q` is determined by its values at real `Q`). -/
theorem norm_le_of_logCurve_bound {D : ℂ × ℂ → ℂ} {r M : ℝ}
    (hD : AnalyticOnNhd ℂ D (Metric.ball 0 r))
    (hM : ∀ z ∈ Metric.ball (0 : ℂ × ℂ) r, ‖D z‖ ≤ M)
    {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) {K K' : ℕ} {C s₀ : ℝ} (hs₀ : 0 < s₀)
    (hcurve : ∀ s : ℝ, 0 < s → s < s₀ →
      ‖D (a * s, b * s * Real.log s)‖ ≤ C * s ^ K * (1 + |Real.log s|) ^ K') :
    ∀ z ∈ Metric.ball (0 : ℂ × ℂ) r, ‖D z‖ ≤ M * (‖z‖ / r) ^ K := by
  intro z hz
  have hzr : ‖z‖ < r := mem_ball_zero_iff.mp hz
  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg _) hzr
  obtain ⟨p, hp⟩ := hD 0 (Metric.mem_ball_self hr)
  have hvan := logCurve_vanish hp ha hb hs₀ hcurve
  by_cases hz0 : z = 0
  · have h1 := logCurve_schwarz hr hD hM hp hvan ((1 : ℂ), (0 : ℂ)) (by simp) 0 le_rfl hr
    simpa [hz0] using h1
  · have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
    have hv : ‖((‖z‖ : ℂ)⁻¹) • z‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        inv_mul_cancel₀ hn]
    have h1 := logCurve_schwarz hr hD hM hp hvan _ hv ‖z‖ (norm_nonneg _) hzr
    have hn' : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn
    rwa [smul_smul, mul_inv_cancel₀ hn', one_smul] at h1

end Hilbert16.AdditiveA
