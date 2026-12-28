import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.MeanValue
import Hilbert16.AdditiveA.FormalTransform
import Hilbert16.AdditiveA.Pending.FiberInvIdentity
import Hilbert16.AdditiveA.Pending.SchwarzOrder
/-! # The inverse of `u ∂_u - 1` loses no radius -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Metric

/- Proof sketch. Let `c_m = iteratedDeriv m F 0 / m!`; by Cauchy on circles of radius
`ρ' < ρ`, `‖c_m‖ ≤ M / ρ' ^ m`, so the series `H u = ∑_{m ≥ 2} c_m u ^ m / (m - 1)` converges on
`ball 0 ρ` and `fiberInv F u = -F 0 + H u`. Put `G u = F u - F 0 - c_1 u`; `‖c_1‖ ≤ M / ρ`, so
`‖G‖ ≤ 3 M` on the ball, and `G` vanishes to order two, so `‖G v‖ ≤ 3 M (‖v‖ / ρ) ^ 2`
(Schwarz: `norm_le_of_iteratedDeriv_zero`-type argument on circles `ρ' ↑ ρ`, or
`Complex.norm_le_of_forall_mem_frontier_norm_le` for `G v / v ^ 2`). Termwise, `u H' - H = G`
and `H = O (u ^ 2)`, so `φ = H / u` (with `φ 0 = 0`) has `φ' = G / u ^ 2`, of norm at most
`3 M / ρ ^ 2`; integrating along the segment from `0` gives `‖φ u‖ ≤ 3 M ‖u‖ / ρ ^ 2`, hence
`‖H u‖ ≤ 3 M (‖u‖ / ρ) ^ 2 ≤ 3 M`. Equivalently `H u = ∫₀¹ G (t u) / t ^ 2 dt`. With
`‖F 0‖ ≤ M` the total is at most `4 M`. -/
/-- On the disk where `F` is analytic and bounded by `M`, the normalized
inverse of `u ∂_u - 1` is bounded by `4 M`, with no loss of radius. -/
theorem fiberInv_bound {F : ℂ → ℂ} {ρ M : ℝ} (hρ : 0 < ρ)
    (hF : DifferentiableOn ℂ F (ball 0 ρ)) (hM : ∀ u ∈ ball (0 : ℂ) ρ, ‖F u‖ ≤ M) :
    ∀ u ∈ ball (0 : ℂ) ρ, ‖fiberInv F u‖ ≤ 4 * M := by
  intro u hu
  obtain ⟨hdiff, hid, h0, hd0⟩ := fiberInv_identity hρ hF
  have h0mem : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self hρ
  have hF0 : ‖F 0‖ ≤ M := hM 0 h0mem
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hF0
  by_cases hu0 : u = 0
  · subst hu0
    rw [h0, norm_neg]
    linarith
  have hun : ‖u‖ < ρ := mem_ball_zero_iff.mp hu
  have hunpos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  set ρ₁ := (‖u‖ + ρ) / 2 with hρ₁def
  have hρ₁ : ‖u‖ < ρ₁ := by rw [hρ₁def]; linarith
  have hρ₁ρ : ρ₁ < ρ := by rw [hρ₁def]; linarith
  have hρ₁0 : 0 < ρ₁ := by linarith
  have hsub : closure (ball (0 : ℂ) ρ₁) ⊆ ball 0 ρ := by
    rw [closure_ball _ hρ₁0.ne']
    exact closedBall_subset_ball hρ₁ρ
  -- Cauchy bound for the linear coefficient
  have hF1 : ‖deriv F 0‖ ≤ M / ρ₁ := by
    have hd : DiffContOnCl ℂ F (ball 0 ρ₁) :=
      DifferentiableOn.diffContOnCl (hF.mono hsub)
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ₁0 hd (fun z hz => hM z ?_)
    apply hsub
    rw [closure_ball _ hρ₁0.ne']
    exact sphere_subset_closedBall hz
  -- the remainder of order two
  set G : ℂ → ℂ := fun v => F v - F 0 - deriv F 0 * v with hGdef
  have hGd : DifferentiableOn ℂ G (ball 0 ρ) :=
    (hF.sub (differentiableOn_const _)).sub ((differentiableOn_const _).mul differentiableOn_id)
  have hFd0 : HasDerivAt F (deriv F 0) 0 :=
    (hF.differentiableAt (isOpen_ball.mem_nhds h0mem)).hasDerivAt
  have hG0 : iteratedDeriv 0 G 0 = 0 := by simp [hGdef]
  have hG1 : iteratedDeriv 1 G 0 = 0 := by
    rw [iteratedDeriv_one]
    have h : HasDerivAt G (deriv F 0 - 0 - deriv F 0 * 1) 0 :=
      (hFd0.sub (hasDerivAt_const _ _)).sub ((hasDerivAt_id (0 : ℂ)).const_mul (deriv F 0))
    rw [h.deriv]
    ring
  have hGM : ∀ v ∈ closedBall (0 : ℂ) ρ₁, ‖G v‖ ≤ 3 * M := by
    intro v hv
    have hv' : ‖v‖ ≤ ρ₁ := by simpa using hv
    have hvb : v ∈ ball (0 : ℂ) ρ := closedBall_subset_ball hρ₁ρ hv
    have h1 : ‖deriv F 0 * v‖ ≤ M := by
      rw [norm_mul]
      calc ‖deriv F 0‖ * ‖v‖ ≤ M / ρ₁ * ρ₁ :=
            mul_le_mul hF1 hv' (norm_nonneg _) (div_nonneg hM0 hρ₁0.le)
        _ = M := by field_simp
    calc ‖G v‖ ≤ ‖F v - F 0‖ + ‖deriv F 0 * v‖ := norm_sub_le _ _
      _ ≤ ‖F v‖ + ‖F 0‖ + ‖deriv F 0 * v‖ := by linarith [norm_sub_le (F v) (F 0)]
      _ ≤ 3 * M := by linarith [hM v hvb]
  have hSchwarz : ∀ v : ℂ, ‖v‖ ≤ ρ₁ → ‖G v‖ ≤ 3 * M * (‖v‖ / ρ₁) ^ 2 := by
    intro v hv
    refine norm_le_of_iteratedDeriv_zero hρ₁0 hρ₁ρ hGd (J := 2) (fun k hk => ?_) hGM hv
    interval_cases k
    · exact hG0
    · exact hG1
  -- `H = fiberInv F + F 0` and its slope at the center
  set H : ℂ → ℂ := fun v => fiberInv F v + F 0 with hHdef
  have hH0 : H 0 = 0 := by simp [hHdef, h0]
  have hHd : ∀ v ∈ ball (0 : ℂ) ρ, HasDerivAt H (deriv (fiberInv F) v) v := fun v hv =>
    ((hdiff.differentiableAt (isOpen_ball.mem_nhds hv)).hasDerivAt).add_const _
  have hHid : ∀ v ∈ ball (0 : ℂ) ρ, v * deriv (fiberInv F) v - H v = G v := by
    intro v hv
    have := hid v hv
    simp only [hHdef, hGdef]
    linear_combination this
  set ψ : ℂ → ℂ := dslope H 0 with hψdef
  have hHdiff : DifferentiableOn ℂ H (ball 0 ρ) := fun v hv =>
    (hHd v hv).differentiableAt.differentiableWithinAt
  have hψdiff : DifferentiableOn ℂ ψ (ball 0 ρ) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0mem)).mpr hHdiff
  have hψne : ∀ v : ℂ, v ≠ 0 → ψ v = v⁻¹ * H v := by
    intro v hv
    rw [hψdef, dslope_of_ne _ hv, slope_def_module, hH0, sub_zero, sub_zero, smul_eq_mul]
  have hψ0 : ψ 0 = 0 := by
    rw [hψdef, dslope_same, (hHd 0 h0mem).deriv, hd0]
  have hψd : ∀ v ∈ ball (0 : ℂ) ρ, v ≠ 0 → HasDerivAt ψ (G v / v ^ 2) v := by
    intro v hv hv0
    have h1 : HasDerivAt (fun w : ℂ => w⁻¹ * H w)
        (-(v ^ 2)⁻¹ * H v + v⁻¹ * deriv (fiberInv F) v) v :=
      (hasDerivAt_inv hv0).mul (hHd v hv)
    have h2 : (fun w : ℂ => w⁻¹ * H w) =ᶠ[nhds v] ψ := by
      filter_upwards [eventually_ne_nhds hv0] with w hw
      exact (hψne w hw).symm
    refine (h1.congr_of_eventuallyEq h2.symm).congr_deriv ?_
    rw [← hHid v hv]
    field_simp
    ring
  -- integrate the slope along the segment from `u` to `0`
  set γ : ℝ → ℂ := fun s => ((1 - s : ℝ) : ℂ) * u with hγdef
  have hγn : ∀ s ∈ Icc (0 : ℝ) 1, ‖γ s‖ = (1 - s) * ‖u‖ := by
    intro s hs
    simp only [hγdef, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (by linarith [hs.2] : (0 : ℝ) ≤ 1 - s)]
  have hγball : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ ball (0 : ℂ) ρ := by
    intro s hs
    rw [mem_ball_zero_iff, hγn s hs]
    nlinarith [hs.1, hs.2]
  have hγd : ∀ s : ℝ, HasDerivAt γ (-u) s := by
    intro s
    have h := (((hasDerivAt_id s).const_sub 1).ofReal_comp).mul_const u
    convert h using 1
    · funext y; simp [hγdef]
    · simp
  set C := 3 * M / ρ₁ ^ 2 * ‖u‖ with hCdef
  have hseg := norm_image_sub_le_of_norm_deriv_right_le_segment (f := fun s => ψ (γ s))
    (f' := fun s => deriv ψ (γ s) * (-u)) (C := C) (a := 0) (b := 1)
    (fun s hs => ((hψdiff (γ s) (hγball s hs)).differentiableAt
      (isOpen_ball.mem_nhds (hγball s hs))).continuousAt.comp_continuousWithinAt
        (hγd s).continuousAt.continuousWithinAt)
    (fun s hs => by
      have hs' := Ico_subset_Icc_self hs
      have h := ((hψdiff (γ s) (hγball s hs')).differentiableAt
        (isOpen_ball.mem_nhds (hγball s hs'))).hasDerivAt.comp s (hγd s)
      exact h.hasDerivWithinAt)
    (fun s hs => by
      have hs' := Ico_subset_Icc_self hs
      have hγ0 : γ s ≠ 0 := by
        intro h
        have := hγn s hs'
        rw [h, norm_zero] at this
        have : 0 < (1 - s) * ‖u‖ := mul_pos (by linarith [hs.2]) hunpos
        linarith
      rw [(hψd (γ s) (hγball s hs') hγ0).deriv, norm_mul, norm_neg, norm_div, norm_pow]
      have hγpos : 0 < ‖γ s‖ := norm_pos_iff.mpr hγ0
      have hγle : ‖γ s‖ ≤ ρ₁ := by rw [hγn s hs']; nlinarith [hs.1, hs.2]
      have hS := hSchwarz (γ s) hγle
      have : ‖G (γ s)‖ / ‖γ s‖ ^ 2 ≤ 3 * M / ρ₁ ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        calc ‖G (γ s)‖ ≤ 3 * M * (‖γ s‖ / ρ₁) ^ 2 := hS
          _ = 3 * M / ρ₁ ^ 2 * ‖γ s‖ ^ 2 := by field_simp
      rw [hCdef]
      exact mul_le_mul_of_nonneg_right this (norm_nonneg _))
    1 ⟨zero_le_one, le_rfl⟩
  have hγ1 : γ 1 = 0 := by simp [hγdef]
  have hγ0' : γ 0 = u := by simp [hγdef]
  simp only [hγ1, hγ0', hψ0, zero_sub, norm_neg, sub_zero, mul_one] at hseg
  -- conclude
  have hHu : H u = u * ψ u := by rw [hψne u hu0]; field_simp
  have hHb : ‖H u‖ ≤ 3 * M := by
    rw [hHu, norm_mul]
    calc ‖u‖ * ‖ψ u‖ ≤ ‖u‖ * C := mul_le_mul_of_nonneg_left hseg (norm_nonneg _)
      _ = 3 * M * (‖u‖ / ρ₁) ^ 2 := by rw [hCdef]; field_simp
      _ ≤ 3 * M * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have : ‖u‖ / ρ₁ ≤ 1 := (div_le_one hρ₁0).mpr hρ₁.le
          have h0' : 0 ≤ ‖u‖ / ρ₁ := by positivity
          nlinarith
      _ = 3 * M := mul_one _
  have e : fiberInv F u = H u - F 0 := by simp [hHdef]
  rw [e]
  calc ‖H u - F 0‖ ≤ ‖H u‖ + ‖F 0‖ := norm_sub_le _ _
    _ ≤ 4 * M := by linarith

end Hilbert16.AdditiveA
