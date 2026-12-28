import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.WeightedMaximum.BandAngles
/-!
# A pointwise bound for the good-contour slope

Differentiate the original cosine equation along the actual good contour.
Its vertical phase speed bounds the slope in terms of the horizontal
phase derivative at the same point, retaining all numerical conditions.
Source: 02-flags.tex:581–597; 03-separation.tex:270–294,1335–1355.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies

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

/-- The good-contour slope is controlled at each actual point whose
geometry error and angular speed satisfy the stated numerical bounds. -/
theorem leaf_good_slope_bound (G : AngularGeometry P) (sign : Bool) (j : Fin m)
    (u : ℝ) (hu_start : (G.room sign j).start < u)
    (hu_err : G.error.value u ≤ 1 / 2) (hu_rate : 2 * G.epsilon j ≤ P.rate j u) :
    |deriv (G.room sign j).good u| ≤ 2 * G.constant *
      (G.epsilon j + |fderiv ℝ (fun w => ((G.determination sign j).logarithm j w).im)
        (atHeight sign u ((G.room sign j).good u)) 1|) := by
  let room := G.room sign j
  let s := lateralSign sign
  let g : ℂ → ℝ := fun w => ((G.determination sign j).logarithm j w).im
  let γ : ℝ → ℂ := fun t => atHeight sign t (room.good t)
  let φ : ℝ → ℝ := fun t => g (γ t)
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
      mul_le_mul_of_nonneg_left hu_err (G.epsilon_positive j).le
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
      mul_le_mul_of_nonneg_right hu_err hrate_pos.le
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
  exact hslope_le

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
