import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Pending.FieldComplex
import Hilbert16.MixedLayers.Pending.FieldSchwarz
import Hilbert16.MixedLayers.Pending.ProfileIntegral
import Hilbert16.MixedLayers.Pending.ProfileNorm
/-!
# The actual mixed solution stays near its expansion state
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Put `u = K.solution x`, `σ = if S.damped then 0 else z`,
`ω = if S.damped then W else 0`, `v s = (u s : ℂ) - σ`. By `K.solution_derivative`
(`HasDerivAt.ofReal_comp`) and `mixedKernel_field_complex`, on `[0,1]`,
`v' = -ω v + G` with `G s = L * S.field.value (…)` (damped: `σ = 0`; undamped: `ω = 0`).
Admission (`(C.admitted x).mp hx`, `hlay`) gives `0 < L`, rates, fast rates `> fastLower/2`,
`‖e‖, ‖d‖ < C.amplitude`; for fast `j`, `‖E_j s‖ ≤ C.amplitude * exp (-(fastLower/2) L s)` and
`‖H_j s‖ ≤ C.amplitude * exp (-(fastLower/2) L (1 - s))`. By `mixedField_norm_le` with
`m = C.amplitude * (exp (-(f/2) L s) + exp (-(f/2) L (1 - s)))` (room conditions as in
`mixedKernel_field_complex`), `‖G s‖ ≤ (B / R) C.amplitude * L * (…)`. `G` is continuous on
`[0,1]` (it equals the cast kernel field plus `ω v`, and `K.field_analytic` is continuous
along `s ↦ (x, s, u s)`). FTC for `s ↦ exp (ω s) v s` (derivative `exp (ω s) G s`) on `[0, t]`
and `exp (-ω (t - s)) ≤ 1` give `‖v t‖ ≤ ‖v 0‖ + ∫ 0..1 ‖G‖`; `v 0 = z - σ`
(`K.solution_initial`, `C.input_identity`), of norm `if S.damped then |z| else 0`; and
`integral_fastProfiles_le` with `c = fastLower/2` bounds the integral by
`(B/R) C.amplitude (4 / fastLower)`. -/
private lemma norm_complexify_real {n : ℕ} (x : Space n) : ‖complexify x‖ = ‖x‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
    intro j
    simpa only [complexify, Complex.norm_real] using norm_le_pi_norm x j
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (complexify x))).mpr
    intro j
    simpa only [complexify, Complex.norm_real] using norm_le_pi_norm (complexify x) j

private lemma complexify_sub {n : ℕ} (x y : Space n) :
    complexify x - complexify y = complexify (x - y) := by
  funext j
  simp [complexify]

private lemma norm_complexify_apply {n : ℕ} (x : Space n) (j : Fin n) :
    ‖complexify x j‖ = |x j| := by
  simp only [complexify, Complex.norm_real, Real.norm_eq_abs]

private lemma norm_complexify_mixedProfiles_coord_le (R : MixedRateList) {L W s : ℝ}
    (hL : 0 < L) {c : ℝ} (hc : ∀ j ∈ R.fast, c < R.rate (W / L) j)
    (hs : 0 ≤ s) (e : Space R.count) {A : ℝ} (he : ‖e‖ ≤ A) (hA : 0 ≤ A)
    (j : Fin R.count) (hj : j ∈ R.fast) :
    ‖complexify (mixedProfiles R L W s e) j‖ ≤ A * Real.exp (-(c * L * s)) := by
  rw [norm_complexify_apply]
  dsimp [mixedProfiles]
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hcoord : |e j| ≤ A := (norm_le_pi_norm e j).trans he
  have hrate : c * L * s ≤ R.rate (W / L) j * L * s := by
    calc c * L * s = c * (L * s) := by ring
      _ ≤ R.rate (W / L) j * (L * s) :=
        mul_le_mul_of_nonneg_right (hc j hj).le (mul_nonneg hL.le hs)
      _ = R.rate (W / L) j * L * s := by ring
  have hexp : Real.exp (-R.rate (W / L) j * L * s) ≤ Real.exp (-(c * L * s)) := by
    apply Real.exp_le_exp_of_le
    have : -R.rate (W / L) j * L * s = -(R.rate (W / L) j * L * s) := by ring
    rw [this]
    exact neg_le_neg hrate
  exact mul_le_mul hcoord hexp (by positivity) hA

private lemma complex_hasDerivAt_exp (x : ℂ) : HasDerivAt Complex.exp (Complex.exp x) x := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have : (1 : ℕ) < 2 := by decide
  refine (Asymptotics.IsBigO.of_bound ‖Complex.exp x‖ ?_).trans_isLittleO (Asymptotics.isLittleO_pow_id this)
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one]
  simp only [Metric.mem_ball, dist_zero_right, norm_pow]
  exact fun z hz => Complex.exp_bound_sq x z hz.le

private lemma hasDerivAt_cexp_omega (ω s : ℝ) :
    HasDerivAt (fun s : ℝ => (Real.exp (ω * s) : ℂ))
      ((ω : ℂ) * (Real.exp (ω * s) : ℂ)) s := by
  have h_lin : HasDerivAt (fun s' : ℝ => (s' : ℂ) * (ω : ℂ)) (ω : ℂ) s := by
    have h := ((ContinuousLinearMap.id ℝ ℝ).smulRight (ω : ℂ)).hasDerivAt (x := s)
    have heq : (⇑((ContinuousLinearMap.id ℝ ℝ).smulRight (ω : ℂ))) =
        fun s' : ℝ => (s' : ℂ) * (ω : ℂ) := by
      funext s'
      simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, Complex.real_smul]
    rw [heq] at h
    dsimp at h
    rw [one_mul] at h
    exact h
  have h_exp := (complex_hasDerivAt_exp ((s : ℂ) * (ω : ℂ))).comp s h_lin
  have h_eq : (fun s' : ℝ => (Real.exp (ω * s') : ℂ)) =
      (Complex.exp ∘ fun s' : ℝ => (s' : ℂ) * (ω : ℂ)) := by
    funext s'
    dsimp
    rw [mul_comm, ← Complex.ofReal_mul, Complex.ofReal_exp]
  rw [h_eq]
  have h_val : (Complex.exp ((s : ℂ) * (ω : ℂ))) * (ω : ℂ) =
      (ω : ℂ) * (Real.exp (ω * s) : ℂ) := by
    rw [mul_comm (s : ℂ), ← Complex.ofReal_mul, Complex.ofReal_exp, mul_comm]
  rw [h_val] at h_exp
  exact h_exp

private lemma exp_neg_mul_exp (ω t : ℝ) :
    (Real.exp (-(ω * t)) : ℂ) * (Real.exp (ω * t) : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, ← Real.exp_add]
  have : -(ω * t) + ω * t = 0 := by ring
  rw [this, Real.exp_zero, Complex.ofReal_one]

private lemma exp_neg_mul_exp_s (ω t s : ℝ) :
    (Real.exp (-(ω * t)) : ℂ) * (Real.exp (ω * s) : ℂ) =
      (Real.exp (-(ω * (t - s))) : ℂ) := by
  rw [← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  ring

private lemma exp_neg_le_one {ω u : ℝ} (hω : 0 ≤ ω) (hu : 0 ≤ u) :
    Real.exp (-(ω * u)) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  nlinarith

private def mixedG (S : MixedSpec) {a : ℕ} (K : ScalarKernel a) (x : Space a) (L W : ℝ)
    (e : Space S.left.count) (d : Space S.right.count) (η : Space S.ordinaryDimension) (s : ℝ) : ℂ :=
  (L : ℂ) * S.field.value (Fin.append (Fin.append (Fin.append
    (complexify (mixedProfiles S.left L W s e))
    (complexify (mixedProfiles S.right L W (1 - s) d)))
      (fun _ : Fin 1 => (K.solution x s : ℂ))) (complexify η))

private lemma damping_term_eq (S : MixedSpec) (W : ℝ) (u : ℂ) (z : ℝ) :
    (if S.damped then -(W : ℂ) * u else 0) =
      -((if S.damped then (W : ℂ) else 0)) * (u - (if S.damped then 0 else (z : ℂ))) := by
  by_cases hd : S.damped
  · simp [hd]
  · simp [hd]

private def mixedIntegrand (S : MixedSpec) (L : ℝ) (s : ℝ) : ℝ :=
  L * (Real.exp (-(S.fastLower / 2 * L * s)) + Real.exp (-(S.fastLower / 2 * L * (1 - s))))

private def mixedMajorant (S : MixedSpec) (amplitude L : ℝ) (s : ℝ) : ℝ :=
  (S.field.bound * amplitude / S.profileRadius) * mixedIntegrand S L s

private lemma mixedMajorant_continuous (S : MixedSpec) (amplitude L : ℝ) :
    Continuous (mixedMajorant S amplitude L) := by
  refine continuous_const.mul (continuous_const.mul ?_)
  refine Continuous.add ?_ ?_
  · exact Real.continuous_exp.comp (continuous_const.mul continuous_id).neg
  · exact Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)).neg

private lemma mixedMajorant_nonneg (S : MixedSpec) {amplitude L : ℝ}
    (hamp : 0 ≤ amplitude) (hL : 0 < L) (s : ℝ) :
    0 ≤ mixedMajorant S amplitude L s := by
  have hB : 0 ≤ S.field.bound * amplitude / S.profileRadius :=
    div_nonneg (mul_nonneg S.field.bound_positive.le hamp) S.profileRadius_positive.le
  have hpos : 0 ≤ L * (Real.exp (-(S.fastLower / 2 * L * s)) + Real.exp (-(S.fastLower / 2 * L * (1 - s)))) :=
    mul_nonneg hL.le (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  exact mul_nonneg hB hpos

private lemma hasDerivAt_mul_complex (c d : ℝ → ℂ) (c' d' : ℂ) (x : ℝ)
    (hc : HasDerivAt c c' x) (hd : HasDerivAt d d' x) :
    HasDerivAt (fun t => c t * d t) (c' * d x + c x * d') x := by
  have hd_cont : ContinuousAt d x := hd.continuousAt
  rw [hasDerivAt_iff_isLittleO] at hc hd ⊢
  rw [Asymptotics.isLittleO_iff] at hc hd ⊢
  intro ε hε
  have hε3 : 0 < ε / 3 := div_pos hε (by norm_num)
  have hdx_pos : 0 < ‖d x‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have hcx_pos : 0 < ‖c x‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have hcp_pos : 0 < ‖c'‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have h_ball1 := hd_cont (Metric.ball_mem_nhds (d x) zero_lt_one)
  have h_ball2 := hd_cont (Metric.ball_mem_nhds (d x) (div_pos hε3 hcp_pos))
  have hc_bound := hc (div_pos hε3 hdx_pos)
  have hd_bound2 := hd (div_pos hε3 hcx_pos)
  filter_upwards [h_ball1, h_ball2, hc_bound, hd_bound2] with y hyd1 hy_diff hyc hyd2
  change d y ∈ Metric.ball (d x) 1 at hyd1
  change d y ∈ Metric.ball (d x) (ε / 3 / (‖c'‖ + 1)) at hy_diff
  rw [Metric.mem_ball, dist_eq_norm] at hyd1 hy_diff
  have hyd_le : ‖d y‖ ≤ ‖d x‖ + 1 := by
    calc ‖d y‖ = ‖d x + (d y - d x)‖ := by congr 1; ring
      _ ≤ ‖d x‖ + ‖d y - d x‖ := norm_add_le _ _
      _ ≤ ‖d x‖ + 1 := by linarith [hyd1]
  have hid : c y * d y - c x * d x - (y - x) • (c' * d x + c x * d') =
      (c y - c x - (y - x) • c') * d y + c x * (d y - d x - (y - x) • d') +
      ((y - x) • c') * (d y - d x) := by
    simp only [Complex.real_smul]
    ring
  rw [hid]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  rw [norm_mul, norm_mul, norm_mul, norm_smul, Real.norm_eq_abs]
  have hterm1 : ‖c y - c x - (y - x) • c'‖ * ‖d y‖ ≤ (ε / 3) * |y - x| := by
    refine (mul_le_mul_of_nonneg_left hyd_le (norm_nonneg _)).trans ?_
    have h1 : ‖c y - c x - (y - x) • c'‖ * (‖d x‖ + 1) ≤
        ((ε / 3 / (‖d x‖ + 1)) * ‖y - x‖) * (‖d x‖ + 1) :=
      mul_le_mul_of_nonneg_right hyc hdx_pos.le
    refine h1.trans ?_
    rw [mul_comm ((ε / 3 / (‖d x‖ + 1)) * ‖y - x‖), ← mul_assoc, mul_div_cancel₀ _ hdx_pos.ne', Real.norm_eq_abs]
  have hterm2 : ‖c x‖ * ‖d y - d x - (y - x) • d'‖ ≤ (ε / 3) * |y - x| := by
    have hcx_le : ‖c x‖ ≤ ‖c x‖ + 1 := by linarith
    refine (mul_le_mul_of_nonneg_right hcx_le (norm_nonneg _)).trans ?_
    have h2 : (‖c x‖ + 1) * ‖d y - d x - (y - x) • d'‖ ≤
        (‖c x‖ + 1) * ((ε / 3 / (‖c x‖ + 1)) * ‖y - x‖) :=
      mul_le_mul_of_nonneg_left hyd2 hcx_pos.le
    refine h2.trans ?_
    rw [← mul_assoc, mul_div_cancel₀ _ hcx_pos.ne', Real.norm_eq_abs]
  have hterm3 : (|y - x| * ‖c'‖) * ‖d y - d x‖ ≤ (ε / 3) * |y - x| := by
    rw [mul_assoc]
    have hcp_le : ‖c'‖ ≤ ‖c'‖ + 1 := by linarith
    have h3 : ‖c'‖ * ‖d y - d x‖ ≤ (‖c'‖ + 1) * (ε / 3 / (‖c'‖ + 1)) :=
      mul_le_mul hcp_le hy_diff.le (norm_nonneg _) hcp_pos.le
    refine (mul_le_mul_of_nonneg_left h3 (abs_nonneg _)).trans ?_
    rw [mul_div_cancel₀ _ hcp_pos.ne', mul_comm]
  have hsum : (ε / 3) * |y - x| + (ε / 3) * |y - x| + (ε / 3) * |y - x| = ε * ‖y - x‖ := by
    rw [Real.norm_eq_abs]
    ring
  linarith

/-- The deviation of the actual solution from its expansion state is at most the input
size (damped model) plus a fixed multiple of the amplitude. -/
theorem mixedSolution_deviation_le (S : MixedSpec) {a : ℕ} {K : ScalarKernel a}
    (C : MixedCertificate K S) {x : Space a} (hx : x ∈ K.domain) {L W : ℝ}
    {e : Space S.left.count} {d : Space S.right.count} {z : ℝ} {η : Space S.ordinaryDimension}
    (hlay : C.layout x = (L, W, e, d, z, η)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(K.solution x t : ℂ) - (if S.damped then 0 else (z : ℂ))‖ ≤
      (if S.damped then |z| else 0) +
        4 * S.field.bound * C.amplitude / (S.fastLower * S.profileRadius) := by
  have hadm := (C.admitted x).mp hx
  have hadm' : 0 < (C.layout x).1 ∧ 0 < (C.layout x).2.1 ∧
      (S.damped = false → (C.layout x).2.1 / (C.layout x).1 < C.maxSlope) ∧
      (∀ j, 0 < S.left.rate ((C.layout x).2.1 / (C.layout x).1) j) ∧
      (∀ j, 0 < S.right.rate ((C.layout x).2.1 / (C.layout x).1) j) ∧
      (∀ j ∈ S.left.fast, S.fastLower / 2 < S.left.rate ((C.layout x).2.1 / (C.layout x).1) j) ∧
      (∀ j ∈ S.right.fast, S.fastLower / 2 < S.right.rate ((C.layout x).2.1 / (C.layout x).1) j) ∧
      ‖(C.layout x).2.2.1‖ < C.amplitude ∧ ‖(C.layout x).2.2.2.1‖ < C.amplitude ∧
      |(C.layout x).2.2.2.2.1 - S.stateCenter| < C.inputRadius ∧
      ‖(C.layout x).2.2.2.2.2 - S.parameterCenter‖ < C.parameterSlack := hadm
  rw [hlay] at hadm'
  simp only at hadm'
  obtain ⟨hL, hW, -, h_rate_left, h_rate_right, h_fast_left, h_fast_right,
          he_amp, hd_amp, hz_in, hη_slack⟩ := hadm'
  set σ : ℂ := if S.damped then 0 else (z : ℂ)
  set ω : ℝ := if S.damped then W else 0
  set v : ℝ → ℂ := fun s => (K.solution x s : ℂ) - σ
  set G : ℝ → ℂ := mixedG S K x L W e d η
  set f : ℝ → ℂ := fun s => (Real.exp (ω * s) : ℂ) * v s
  have hω_nonneg : 0 ≤ ω := by
    dsimp [ω]
    split_ifs with hd
    · exact hW.le
    · rfl
  have hdamp_eq : ∀ s : ℝ,
      (if S.damped then -(W : ℂ) * (K.solution x s : ℂ) else 0) =
        -((ω : ℂ)) * v s := by
    intro s
    dsimp [v, σ, ω]
    by_cases hd : S.damped
    · simp [hd]
    · simp [hd]
  have hfield_eq : ∀ s ∈ Icc (0 : ℝ) 1,
      ((K.field (x, s, K.solution x s) : ℝ) : ℂ) =
        -((ω : ℂ)) * v s + G s := by
    intro s hs
    rw [mixedKernel_field_complex S C hx hlay hs]
    rw [hdamp_eq s]
    rfl
  have hv_deriv : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt v (-((ω : ℂ)) * v s + G s) s := by
    intro s hs
    have hsol := (K.solution_derivative x hx s hs).ofReal_comp
    have hv : HasDerivAt v ((K.field (x, s, K.solution x s) : ℝ) : ℂ) s :=
      hsol.sub_const σ
    rw [hfield_eq s hs] at hv
    exact hv
  have hf_deriv : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt f ((Real.exp (ω * s) : ℂ) * G s) s := by
    intro s hs
    have he := hasDerivAt_cexp_omega ω s
    have hv := hv_deriv s hs
    have hprod := hasDerivAt_mul_complex _ _ _ _ s he hv
    convert hprod using 1
    ring
  have hucont : ContinuousOn (K.solution x) (Icc 0 1) := fun s hs =>
    (K.solution_derivative x hx s hs).continuousAt.continuousWithinAt
  have hF : ContinuousOn (fun s => K.field (x, s, K.solution x s)) (Icc 0 1) :=
    K.field_analytic.continuousOn.comp
      (continuousOn_const.prodMk (continuousOn_id.prodMk hucont))
      (fun s hs => K.solution_room x hx s hs)
  have hFc : ContinuousOn (fun s => ((K.field (x, s, K.solution x s) : ℝ) : ℂ)) (Icc 0 1) :=
    Complex.continuous_ofReal.comp_continuousOn hF
  have hvc : ContinuousOn v (Icc 0 1) :=
    (Complex.continuous_ofReal.comp_continuousOn hucont).sub continuousOn_const
  have hG_sum_cont : ContinuousOn (fun s => ((K.field (x, s, K.solution x s) : ℝ) : ℂ) + (ω : ℂ) * v s) (Icc 0 1) :=
    hFc.add (continuousOn_const.mul hvc)
  have hG_cont : ContinuousOn G (Icc 0 1) := by
    refine hG_sum_cont.congr (fun s hs => ?_)
    dsimp
    rw [hfield_eq s hs]
    ring
  have he_cont : Continuous (fun s : ℝ => (Real.exp (ω * s) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hf'_cont : ContinuousOn (fun s => (Real.exp (ω * s) : ℂ) * G s) (Icc 0 1) :=
    he_cont.continuousOn.mul hG_cont
  have hf'_int : IntervalIntegrable (fun s => (Real.exp (ω * s) : ℂ) * G s) MeasureTheory.volume 0 t :=
    (hf'_cont.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := f) (f' := fun s => (Real.exp (ω * s) : ℂ) * G s)
    (fun s hs => hf_deriv s (by
      rw [uIcc_of_le ht.1] at hs
      exact ⟨hs.1, hs.2.trans ht.2⟩))
    hf'_int
  have h_int_G : (Real.exp (-(ω * t)) : ℂ) * ∫ s in (0 : ℝ)..t, (Real.exp (ω * s) : ℂ) * G s =
      ∫ s in (0 : ℝ)..t, (Real.exp (-(ω * (t - s))) : ℂ) * G s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun s _ => ?_)
    rw [← mul_assoc, exp_neg_mul_exp_s]
  have h_vt_eq : v t = (Real.exp (-(ω * t)) : ℂ) * v 0 +
      ∫ s in (0 : ℝ)..t, (Real.exp (-(ω * (t - s))) : ℂ) * G s := by
    have h1 : (Real.exp (ω * t) : ℂ) * v t = v 0 + ∫ s in (0 : ℝ)..t, (Real.exp (ω * s) : ℂ) * G s := by
      have hf0 : f 0 = v 0 := by
        dsimp [f]
        rw [mul_zero, Real.exp_zero, Complex.ofReal_one, one_mul]
      have hft : f t = (Real.exp (ω * t) : ℂ) * v t := rfl
      rw [hft, hf0] at hFTC
      rw [hFTC]
      ring
    have h2 := congr_arg (fun c => (Real.exp (-(ω * t)) : ℂ) * c) h1
    rw [← mul_assoc, exp_neg_mul_exp, one_mul] at h2
    rw [mul_add, h_int_G] at h2
    exact h2
  have h_norm_add : ‖v t‖ ≤ ‖(Real.exp (-(ω * t)) : ℂ) * v 0‖ +
      ‖∫ s in (0 : ℝ)..t, (Real.exp (-(ω * (t - s))) : ℂ) * G s‖ := by
    rw [h_vt_eq]
    exact norm_add_le _ _
  have h_v0_norm : ‖v 0‖ = if S.damped then |z| else 0 := by
    dsimp [v, σ]
    have h_init : K.solution x 0 = z := by
      rw [K.solution_initial x hx]
      have := C.input_identity x hx
      rw [hlay] at this
      exact this
    rw [h_init]
    by_cases hd : S.damped
    · simp [hd]
    · simp [hd]
  have h_first_term : ‖(Real.exp (-(ω * t)) : ℂ) * v 0‖ ≤ if S.damped then |z| else 0 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), h_v0_norm]
    have h_exp_le := exp_neg_le_one hω_nonneg ht.1
    have h_nonneg : 0 ≤ if S.damped then |z| else 0 := by split_ifs with hd <;> [exact abs_nonneg _; rfl]
    have h_le := mul_le_mul_of_nonneg_right h_exp_le h_nonneg
    rwa [one_mul] at h_le
  have hG_norm : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖mixedG S K x L W e d η s‖ ≤ mixedMajorant S C.amplitude L s := by
    intro s hs
    set E_s := complexify (mixedProfiles S.left L W s e)
    set H_s := complexify (mixedProfiles S.right L W (1 - s) d)
    set u_s := (K.solution x s : ℂ)
    set η' := complexify η
    set m_s := C.amplitude * (Real.exp (-(S.fastLower / 2 * L * s)) + Real.exp (-(S.fastLower / 2 * L * (1 - s))))
    have hEt := norm_complexify_mixedProfiles_le S.left hL h_rate_left hs.1 e
    have hE : ‖E_s‖ < S.profileRadius := lt_of_le_of_lt (hEt.trans he_amp.le) C.amplitude_small
    have h1s : 0 ≤ 1 - s := by linarith [hs.2]
    have hHt := norm_complexify_mixedProfiles_le S.right hL h_rate_right h1s d
    have hH : ‖H_s‖ < S.profileRadius := lt_of_le_of_lt (hHt.trans hd_amp.le) C.amplitude_small
    have hu : ‖u_s - (S.stateCenter : ℂ)‖ < S.stateRadius := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact C.trajectory_room x hx s hs
    have hη : ‖η' - complexify S.parameterCenter‖ < S.parameterRadius := by
      rw [complexify_sub, norm_complexify_real]
      exact hη_slack.trans C.parameterSlack_small
    have hmE : ∀ j ∈ S.left.fast, ‖E_s j‖ ≤ m_s := by
      intro j hj
      have hj_le := norm_complexify_mixedProfiles_coord_le S.left hL h_fast_left hs.1 e he_amp.le C.amplitude_positive.le j hj
      refine hj_le.trans ?_
      dsimp [m_s]
      have hexp2 : 0 ≤ Real.exp (-(S.fastLower / 2 * L * (1 - s))) := (Real.exp_pos _).le
      nlinarith [C.amplitude_positive]
    have hmH : ∀ j ∈ S.right.fast, ‖H_s j‖ ≤ m_s := by
      intro j hj
      have hj_le := norm_complexify_mixedProfiles_coord_le S.right hL h_fast_right h1s d hd_amp.le C.amplitude_positive.le j hj
      refine hj_le.trans ?_
      dsimp [m_s]
      have hexp1 : 0 ≤ Real.exp (-(S.fastLower / 2 * L * s)) := (Real.exp_pos _).le
      nlinarith [C.amplitude_positive]
    have hm_s : 0 ≤ m_s := by
      dsimp [m_s]
      have := C.amplitude_positive
      positivity
    have h_field_le := mixedField_norm_le S E_s H_s u_s η' hE hH hu hη hm_s hmE hmH
    dsimp [mixedG]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
    have h_bound := mul_le_mul_of_nonneg_left h_field_le hL.le
    refine h_bound.trans ?_
    dsimp [mixedMajorant, mixedIntegrand, m_s]
    have : L * (S.field.bound * (C.amplitude * (Real.exp (-(S.fastLower / 2 * L * s)) + Real.exp (-(S.fastLower / 2 * L * (1 - s))))) / S.profileRadius) =
        S.field.bound * C.amplitude / S.profileRadius * (L * (Real.exp (-(S.fastLower / 2 * L * s)) + Real.exp (-(S.fastLower / 2 * L * (1 - s))))) := by
      ring
    rw [this]
  have h_int_bound : ‖∫ s in (0 : ℝ)..t, (Real.exp (-(ω * (t - s))) : ℂ) * G s‖ ≤
      4 * S.field.bound * C.amplitude / (S.fastLower * S.profileRadius) := by
    have h_integrand_bound : ∀ s ∈ Ioc (0 : ℝ) t,
        ‖(Real.exp (-(ω * (t - s))) : ℂ) * G s‖ ≤ mixedMajorant S C.amplitude L s := by
      intro s hs
      have hs_icc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.trans ht.2⟩
      have h_exp_le : Real.exp (-(ω * (t - s))) ≤ 1 := by
        apply exp_neg_le_one hω_nonneg (by linarith [hs.2])
      calc ‖(Real.exp (-(ω * (t - s))) : ℂ) * G s‖
          = ‖(Real.exp (-(ω * (t - s))) : ℂ)‖ * ‖G s‖ := norm_mul _ _
        _ = Real.exp (-(ω * (t - s))) * ‖G s‖ := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        _ ≤ 1 * ‖G s‖ := mul_le_mul_of_nonneg_right h_exp_le (norm_nonneg _)
        _ = ‖G s‖ := one_mul _
        _ ≤ mixedMajorant S C.amplitude L s := hG_norm s hs_icc
    have h_maj_int : IntervalIntegrable (mixedMajorant S C.amplitude L) MeasureTheory.volume 0 t :=
      (mixedMajorant_continuous S C.amplitude L).intervalIntegrable 0 t
    have h_int_le := intervalIntegral.norm_integral_le_of_norm_le ht.1
      (Filter.Eventually.of_forall h_integrand_bound)
      h_maj_int
    refine h_int_le.trans ?_
    have h_maj_int1 : IntervalIntegrable (mixedMajorant S C.amplitude L) MeasureTheory.volume 0 1 :=
      (mixedMajorant_continuous S C.amplitude L).intervalIntegrable 0 1
    have h_mono := intervalIntegral.integral_mono_interval (μ := MeasureTheory.volume)
      le_rfl ht.1 ht.2
      (Filter.Eventually.of_forall (fun s => mixedMajorant_nonneg S C.amplitude_positive.le hL s))
      h_maj_int1
    refine h_mono.trans ?_
    dsimp [mixedMajorant]
    rw [intervalIntegral.integral_const_mul]
    have hc_pos : 0 < S.fastLower / 2 := half_pos S.fastLower_positive
    have h_fast_int := integral_fastProfiles_le (c := S.fastLower / 2) (L := L) hc_pos hL
    have hB'_nonneg : 0 ≤ S.field.bound * C.amplitude / S.profileRadius := by
      refine div_nonneg (mul_nonneg S.field.bound_positive.le C.amplitude_positive.le) S.profileRadius_positive.le
    have h_mul_le := mul_le_mul_of_nonneg_left h_fast_int hB'_nonneg
    refine h_mul_le.trans ?_
    have hf_ne : S.fastLower ≠ 0 := S.fastLower_positive.ne'
    have hr_ne : S.profileRadius ≠ 0 := S.profileRadius_positive.ne'
    have h_calc : (S.field.bound * C.amplitude / S.profileRadius) * (2 / (S.fastLower / 2)) =
        4 * S.field.bound * C.amplitude / (S.fastLower * S.profileRadius) := by
      field_simp
      ring
    rw [h_calc]
  exact h_norm_add.trans (add_le_add h_first_term h_int_bound)

end Hilbert16.MixedLayers
