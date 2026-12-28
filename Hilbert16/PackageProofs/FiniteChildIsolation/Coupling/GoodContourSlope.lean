import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.WeightedMaximum.BandAngles
/-!
# Exponential bounds for the slopes of good contours

Differentiate the cosine equation along the actual good contour. The vertical
phase speed controls its slope, while the horizontal phase bound supplies the
numerator.
Source: 02-flags.tex:581–597; 03-separation.tex:270–294.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteChildIsolation.Coupling

open Set Filter Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

private theorem band_logarithm_diff (G : AngularGeometry P) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (G.room sign j).domain) (l : Fin m) :
    DifferentiableAt ℝ ((G.determination sign j).logarithm l) z := by
  have hdom := G.domain_inside sign j hz
  have hd := ((G.determination sign j).logarithm_smooth l).differentiableOn (by simp) z hdom
  exact hd.differentiableAt ((G.determination sign j).domain_open.mem_nhds hdom)

private theorem rate_differentiable (P : FreePath F) (j : Fin m) :
    Differentiable ℝ (P.rate j) := by
  have hderiv := (P.referenceLog_smooth j).differentiable_iteratedDeriv 1 (by simp)
  have heq : P.rate j = deriv (P.referenceLog j) := rfl
  rw [heq]
  simpa [iteratedDeriv_one] using hderiv

private lemma lateralSign_sq (sign : Bool) : lateralSign sign * lateralSign sign = 1 := by
  cases sign <;> simp [lateralSign]

private lemma abs_lateralSign (sign : Bool) : |lateralSign sign| = 1 := by
  cases sign <;> simp [lateralSign]

private lemma complex_dir_eq (s γ' : ℝ) :
    1 + Complex.I * ((s : ℂ) * (γ' : ℂ)) = (1 : ℂ) + (s * γ') • Complex.I := by
  apply Complex.ext <;> simp [mul_comm]

private lemma fderiv_dir_expand (T : ℂ →L[ℝ] ℝ) (s γ' : ℝ) :
    T (1 + Complex.I * ((s : ℂ) * (γ' : ℂ))) = T 1 + s * γ' * T Complex.I := by
  rw [complex_dir_eq, map_add, ContinuousLinearMap.map_smul, smul_eq_mul, mul_assoc]

private lemma sin_ge_half_of_cos_le_half {x c : ℝ} (hcos : Real.cos x = c)
    (hc_nonneg : 0 ≤ c) (hc_le : c ≤ 1 / 2) :
    1 / 2 ≤ |Real.sin x| := by
  have hcos2 : (Real.cos x) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [hcos]
    nlinarith
  have hsin2 : (1 / 2 : ℝ) ^ 2 ≤ (Real.sin x) ^ 2 := by
    have hsum := Real.sin_sq_add_cos_sq x
    nlinarith
  have hsq : (1 / 2 : ℝ) ^ 2 ≤ |Real.sin x| ^ 2 := by
    rwa [sq_abs]
  exact (sq_le_sq₀ (by norm_num) (abs_nonneg _)).mp hsq

private theorem hasDerivAt_good_path (G : AngularGeometry P) (sign : Bool) (j : Fin m)
    {u : ℝ} (hu : (G.room sign j).start < u) :
    HasDerivAt (fun t => atHeight sign t ((G.room sign j).good t))
      (1 + Complex.I * ((lateralSign sign : ℂ) * (((deriv (G.room sign j).good u : ℝ) : ℂ)))) u := by
  let room := G.room sign j
  let s := lateralSign sign
  set γ' : ℝ := deriv room.good u
  have hdiff : DifferentiableAt ℝ room.good u :=
    ((room.smooth_good.differentiableOn (by simp)) u (mem_Ioi.mpr hu)).differentiableAt
      (isOpen_Ioi.mem_nhds (mem_Ioi.mpr hu))
  have hγ : HasDerivAt room.good γ' u := hdiff.hasDerivAt
  have hcast : HasDerivAt (fun t => ((room.good t : ℝ) : ℂ)) (γ' : ℂ) u := hγ.ofReal_comp
  have hheight : HasDerivAt (fun t => Complex.I * ((s : ℂ) * (room.good t : ℂ)))
      (Complex.I * ((s : ℂ) * (γ' : ℂ))) u :=
    (hcast.const_mul (s : ℂ)).const_mul Complex.I
  have hre : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u := (hasDerivAt_id' u).ofReal_comp
  have hfun : (fun t => atHeight sign t (room.good t)) =
      (fun t : ℝ => (t : ℂ)) + fun t : ℝ => Complex.I * ((s : ℂ) * (room.good t : ℂ)) := by
    funext t
    simp [atHeight, s]
  rw [hfun]
  simpa using (hre.add hheight)

theorem good_slope_of_horizontal_phase (G : AngularGeometry P) (sign : Bool) (j : Fin m)
    (hphase : ∃ c U : ℝ, ∀ u, U < u →
      |fderiv ℝ (fun w => ((G.determination sign j).logarithm j w).im)
          (atHeight sign u ((G.room sign j).good u)) 1| ≤
        Real.exp (c * P.referenceLog j u)) :
    ∃ c U : ℝ, ∀ u, U < u →
      |deriv (G.room sign j).good u| ≤ Real.exp (c * P.referenceLog j u) := by
  rcases hphase with ⟨c₀, U_phase, hphase_bound⟩
  let room := G.room sign j
  let s := lateralSign sign
  let g : ℂ → ℝ := fun w => ((G.determination sign j).logarithm j w).im
  let γ : ℝ → ℂ := fun t => atHeight sign t (room.good t)
  let φ : ℝ → ℝ := fun t => g (γ t)
  have herr : ∀ᶠ u in atTop, G.error.value u < 1 / 2 :=
    G.error.tends_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hrate : ∀ᶠ u in atTop, 2 * G.epsilon j ≤ P.rate j u :=
    (G.rate_diverges j).eventually (eventually_ge_atTop (2 * G.epsilon j))
  have hevt : ∀ᶠ u in atTop, room.start < u ∧ U_phase < u ∧ G.error.value u < 1 / 2 ∧ 2 * G.epsilon j ≤ P.rate j u := by
    filter_upwards [eventually_gt_atTop room.start, eventually_gt_atTop U_phase, herr, hrate] with u hstart hU_phase herr_u hrate_u
    exact ⟨hstart, hU_phase, herr_u, hrate_u⟩
  obtain ⟨U₀, hU₀⟩ := eventually_atTop.mp hevt
  let c₀' := max 0 c₀
  let K := 2 * G.constant * (G.epsilon j + 1)
  have hK_pos : 0 < K := by
    have hc := G.constant_positive
    have he := G.epsilon_positive j
    positivity
  let c := max 0 (Real.log K) + c₀'
  use c, U₀
  intro u hu
  have hu_le : U₀ ≤ u := le_of_lt hu
  have ⟨hu_start, hu_phase, hu_err, hu_rate⟩ := hU₀ u hu_le
  have hz : γ u ∈ room.domain := Hilbert16.PackageProofs.WeightedMaximum.good_height_mem_band room hu_start
  have hlog := band_logarithm_diff G hz j
  have hg : DifferentiableAt ℝ g (γ u) := Complex.imCLM.differentiableAt.comp (γ u) hlog
  have hatt := hasDerivAt_good_path G sign j hu_start
  have hcomp := hg.hasFDerivAt.comp_hasDerivAt u hatt
  have hdir := fderiv_dir_expand (fderiv ℝ g (γ u)) s (deriv room.good u)
  have hphi : HasDerivAt φ (fderiv ℝ g (γ u) 1 + s * deriv room.good u * fderiv ℝ g (γ u) Complex.I) u := by
    rw [hdir] at hcomp
    exact hcomp
  have hcos_eq : (fun t => Real.cos (φ t)) =ᶠ[nhds u] (fun t => G.epsilon j / P.rate j t) := by
    filter_upwards [isOpen_Ioi.mem_nhds (mem_Ioi.mpr hu_start)] with t ht
    exact G.good_equation sign j t ht
  have hcos_deriv : HasDerivAt (fun t => Real.cos (φ t))
      (- Real.sin (φ u) * (fderiv ℝ g (γ u) 1 + s * deriv room.good u * fderiv ℝ g (γ u) Complex.I)) u :=
    (Real.hasDerivAt_cos (φ u)).comp u hphi
  have hrate_diff := rate_differentiable P j
  have hrate_pos := G.rates_positive sign j u hu_start
  have hinv_deriv : HasDerivAt (fun t => (P.rate j t)⁻¹)
      (- deriv (P.rate j) u / (P.rate j u) ^ 2) u :=
    hrate_diff.differentiableAt.hasDerivAt.inv hrate_pos.ne'
  have hrhs_deriv : HasDerivAt (fun t => G.epsilon j / P.rate j t)
      (G.epsilon j * (- deriv (P.rate j) u / (P.rate j u) ^ 2)) u := by
    have heq : (fun t => G.epsilon j / P.rate j t) = fun t => G.epsilon j * (P.rate j t)⁻¹ := by
      funext t
      rw [div_eq_mul_inv]
    rw [heq]
    exact hinv_deriv.const_mul (G.epsilon j)
  have hderiv_eq : - Real.sin (φ u) * (fderiv ℝ g (γ u) 1 + s * deriv room.good u * fderiv ℝ g (γ u) Complex.I) =
      G.epsilon j * (- deriv (P.rate j) u / (P.rate j u) ^ 2) :=
    (hcos_deriv.congr_of_eventuallyEq hcos_eq.symm).unique hrhs_deriv
  have hsin_mul : Real.sin (φ u) * (fderiv ℝ g (γ u) 1 + s * deriv room.good u * fderiv ℝ g (γ u) Complex.I) =
      G.epsilon j * (deriv (P.rate j) u / (P.rate j u) ^ 2) := by
    calc Real.sin (φ u) * (fderiv ℝ g (γ u) 1 + s * deriv room.good u * fderiv ℝ g (γ u) Complex.I)
        = - (- Real.sin (φ u) * (fderiv ℝ g (γ u) 1 + s * deriv room.good u * fderiv ℝ g (γ u) Complex.I)) := by ring
      _ = - (G.epsilon j * (- deriv (P.rate j) u / (P.rate j u) ^ 2)) := by rw [hderiv_eq]
      _ = G.epsilon j * (deriv (P.rate j) u / (P.rate j u) ^ 2) := by ring
  have habs_prod : |Real.sin (φ u)| * |fderiv ℝ g (γ u) 1 + s * deriv room.good u * fderiv ℝ g (γ u) Complex.I| =
      G.epsilon j * (|deriv (P.rate j) u| / (P.rate j u) ^ 2) := by
    have h1 : |Real.sin (φ u) * (fderiv ℝ g (γ u) 1 + s * deriv room.good u * fderiv ℝ g (γ u) Complex.I)| =
        |G.epsilon j * (deriv (P.rate j) u / (P.rate j u) ^ 2)| := by rw [hsin_mul]
    rw [abs_mul] at h1
    have hepos := (G.epsilon_positive j).le
    have hdenpos : 0 < (P.rate j u) ^ 2 := sq_pos_of_pos hrate_pos
    rw [abs_mul, abs_of_nonneg hepos, abs_div, abs_of_pos hdenpos] at h1
    exact h1
  have hsec := G.second_rate_small sign j j u hu_start
  have hdenpos : 0 < (P.rate j u) ^ 2 := sq_pos_of_pos hrate_pos
  have hrate_bound : |deriv (P.rate j) u| / (P.rate j u) ^ 2 ≤ G.error.value u := by
    rw [div_le_iff₀ hdenpos]
    exact hsec
  have hprod_le : |Real.sin (φ u)| * |fderiv ℝ g (γ u) 1 + s * deriv room.good u * fderiv ℝ g (γ u) Complex.I| ≤
      G.epsilon j / 2 := by
    rw [habs_prod]
    have h1 : G.epsilon j * (|deriv (P.rate j) u| / (P.rate j u) ^ 2) ≤ G.epsilon j * G.error.value u :=
      mul_le_mul_of_nonneg_left hrate_bound (G.epsilon_positive j).le
    have h2 : G.epsilon j * G.error.value u ≤ G.epsilon j * (1 / 2) :=
      mul_le_mul_of_nonneg_left hu_err.le (G.epsilon_positive j).le
    linarith
  have hcos_val : Real.cos (φ u) = G.epsilon j / P.rate j u := G.good_equation sign j u hu_start
  have hcos_nonneg : 0 ≤ G.epsilon j / P.rate j u := div_nonneg (G.epsilon_positive j).le hrate_pos.le
  have hcos_le_half : G.epsilon j / P.rate j u ≤ 1 / 2 := by
    rw [div_le_iff₀ hrate_pos]
    linarith
  have hsin_ge_half : 1 / 2 ≤ |Real.sin (φ u)| :=
    sin_ge_half_of_cos_le_half hcos_val hcos_nonneg hcos_le_half
  have hsum_le : |fderiv ℝ g (γ u) 1 + s * deriv room.good u * fderiv ℝ g (γ u) Complex.I| ≤ G.epsilon j := by
    have hstep : (1 / 2) * |fderiv ℝ g (γ u) 1 + s * deriv room.good u * fderiv ℝ g (γ u) Complex.I| ≤
        |Real.sin (φ u)| * |fderiv ℝ g (γ u) 1 + s * deriv room.good u * fderiv ℝ g (γ u) Complex.I| :=
      mul_le_mul_of_nonneg_right hsin_ge_half (abs_nonneg _)
    linarith
  set A_u := fderiv ℝ g (γ u) 1
  set B_u := fderiv ℝ g (γ u) Complex.I
  have htri : |s * deriv room.good u * B_u| ≤ G.epsilon j + |A_u| := by
    have heq : s * deriv room.good u * B_u = (A_u + s * deriv room.good u * B_u) - A_u := by ring
    rw [heq]
    have hle := abs_sub (A_u + s * deriv room.good u * B_u) A_u
    linarith
  have hs_abs : |s * deriv room.good u * B_u| = |deriv room.good u| * |B_u| := by
    calc |s * deriv room.good u * B_u| = |s| * |deriv room.good u| * |B_u| := by
          rw [abs_mul, abs_mul]
      _ = 1 * |deriv room.good u| * |B_u| := by rw [abs_lateralSign]
      _ = |deriv room.good u| * |B_u| := by ring
  have hmain_prod : |deriv room.good u| * |B_u| ≤ G.epsilon j + |A_u| := by
    rwa [hs_abs] at htri
  have hspeed := G.angular_speed sign j j (γ u) le_rfl hz
  rw [Hilbert16.PackageProofs.WeightedMaximum.atHeight_re] at hspeed
  have hB_le : P.rate j u ≤ |B_u - P.rate j u| + |B_u| := by
    linarith [le_abs_self (P.rate j u - B_u), abs_sub_comm (P.rate j u) B_u, le_abs_self B_u]
  have hspeed_le : |B_u - P.rate j u| ≤ (1 / 2) * P.rate j u := by
    have hle : G.error.value u * P.rate j u ≤ (1 / 2) * P.rate j u :=
      mul_le_mul_of_nonneg_right hu_err.le hrate_pos.le
    exact hspeed.trans hle
  have hB_ge : (1 / 2) * P.rate j u ≤ |B_u| := by linarith
  have hprod_half : |deriv room.good u| * ((1 / 2) * P.rate j u) ≤ G.epsilon j + |A_u| := by
    have h1 : |deriv room.good u| * ((1 / 2) * P.rate j u) ≤ |deriv room.good u| * |B_u| :=
      mul_le_mul_of_nonneg_left hB_ge (abs_nonneg _)
    exact h1.trans hmain_prod
  have hrate_bound_good : |deriv room.good u| * P.rate j u ≤ 2 * (G.epsilon j + |A_u|) := by
    linarith
  have hrate_lower := (G.real_rate_bounds sign j j u hu_start).1
  have hlog_gt_1 := G.reference_positive sign j j u hu_start
  have hconst_pos := G.constant_positive
  have hrate_inv_ge : 1 / G.constant ≤ P.rate j u := by
    have hdiv : 1 / G.constant ≤ P.referenceLog j u / G.constant :=
      div_le_div_of_nonneg_right (by linarith) hconst_pos.le
    exact hdiv.trans hrate_lower
  have hslope_const : |deriv room.good u| * (1 / G.constant) ≤ 2 * (G.epsilon j + |A_u|) := by
    have h1 : |deriv room.good u| * (1 / G.constant) ≤ |deriv room.good u| * P.rate j u :=
      mul_le_mul_of_nonneg_left hrate_inv_ge (abs_nonneg _)
    exact h1.trans hrate_bound_good
  have hslope_le : |deriv room.good u| ≤ 2 * G.constant * (G.epsilon j + |A_u|) := by
    have hpos : 0 < G.constant := hconst_pos
    have heq : |deriv room.good u| * (1 / G.constant) * G.constant = |deriv room.good u| := by
      calc |deriv room.good u| * (1 / G.constant) * G.constant
          = |deriv room.good u| * ((1 / G.constant) * G.constant) := by ring
        _ = |deriv room.good u| * 1 := by rw [one_div_mul_cancel hpos.ne']
        _ = |deriv room.good u| := mul_one _
    rw [← heq]
    have hmul := mul_le_mul_of_nonneg_right hslope_const hpos.le
    have heq2 : 2 * (G.epsilon j + |A_u|) * G.constant = 2 * G.constant * (G.epsilon j + |A_u|) := by ring
    rwa [heq2] at hmul
  set L := P.referenceLog j u
  have hL_gt_1 : 1 < L := hlog_gt_1
  have hL_pos : 0 < L := by linarith
  have hA_phase : |A_u| ≤ Real.exp (c₀ * L) := hphase_bound u hu_phase
  have hc₀_le : c₀ * L ≤ c₀' * L :=
    mul_le_mul_of_nonneg_right (le_max_right 0 c₀) hL_pos.le
  have hA_le : |A_u| ≤ Real.exp (c₀' * L) :=
    hA_phase.trans (Real.exp_le_exp.mpr hc₀_le)
  have hc₀'_nonneg : 0 ≤ c₀' := le_max_left 0 c₀
  have hc₀'L_nonneg : 0 ≤ c₀' * L := mul_nonneg hc₀'_nonneg hL_pos.le
  have hone_le_exp : 1 ≤ Real.exp (c₀' * L) := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr hc₀'L_nonneg
  have he_le : G.epsilon j ≤ G.epsilon j * Real.exp (c₀' * L) := by
    have := mul_le_mul_of_nonneg_left hone_le_exp (G.epsilon_positive j).le
    rwa [mul_one] at this
  have hsum_exp : G.epsilon j + |A_u| ≤ (G.epsilon j + 1) * Real.exp (c₀' * L) := by
    calc G.epsilon j + |A_u|
        ≤ G.epsilon j * Real.exp (c₀' * L) + Real.exp (c₀' * L) := add_le_add he_le hA_le
      _ = (G.epsilon j + 1) * Real.exp (c₀' * L) := by ring
  have hK_bound : 2 * G.constant * (G.epsilon j + |A_u|) ≤ K * Real.exp (c₀' * L) := by
    have h1 := mul_le_mul_of_nonneg_left hsum_exp (by positivity : 0 ≤ 2 * G.constant)
    have heqK : 2 * G.constant * ((G.epsilon j + 1) * Real.exp (c₀' * L)) = K * Real.exp (c₀' * L) := by
      dsimp [K]
      ring
    rwa [heqK] at h1
  have hK_exp : K * Real.exp (c₀' * L) = Real.exp (Real.log K + c₀' * L) := by
    rw [Real.exp_add, Real.exp_log hK_pos]
  have hlogK_le : Real.log K ≤ max 0 (Real.log K) := le_max_right 0 (Real.log K)
  have hmax_le : max 0 (Real.log K) ≤ max 0 (Real.log K) * L := by
    have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ L) (le_max_left 0 (Real.log K))
    rwa [mul_one] at this
  have hexp_arg : Real.log K + c₀' * L ≤ c * L := by
    dsimp [c]
    calc Real.log K + c₀' * L
        ≤ max 0 (Real.log K) + c₀' * L := by linarith
      _ ≤ max 0 (Real.log K) * L + c₀' * L := by linarith
      _ = (max 0 (Real.log K) + c₀') * L := by ring
  have hfinal_exp : Real.exp (Real.log K + c₀' * L) ≤ Real.exp (c * L) :=
    Real.exp_le_exp.mpr hexp_arg
  exact hslope_le.trans (hK_bound.trans (hK_exp.le.trans hfinal_exp))

/-- The geometry's horizontal phase field supplies the slope estimate on its
own good contour, for both sides and every level. -/
theorem exists_good_slope (G : AngularGeometry P) (sign : Bool) (j : Fin m) :
    ∃ c U : ℝ, ∀ u, U < u →
      |deriv (G.room sign j).good u| ≤ Real.exp (c * P.referenceLog j u) := by
  apply good_slope_of_horizontal_phase G sign j
  obtain ⟨c, U, hG⟩ := G.horizontal_phase sign j
  refine ⟨c, max U (G.room sign j).start, fun u hu => ?_⟩
  have hstart := (le_max_right U (G.room sign j).start).trans_lt hu
  have hmem := Hilbert16.PackageProofs.WeightedMaximum.good_height_mem_band
    (G.room sign j) hstart
  have h := hG _ hmem (by simpa [atHeight] using (le_max_left U _).trans_lt hu)
  simpa [atHeight] using h

end Hilbert16.PackageProofs.FiniteChildIsolation.Coupling
