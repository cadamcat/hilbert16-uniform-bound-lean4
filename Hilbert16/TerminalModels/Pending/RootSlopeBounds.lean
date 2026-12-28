import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame2
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.TerminalModels.BoxNormalizationBasic
import Hilbert16.TerminalModels.RescaledRootFields
import Hilbert16.TerminalModels.RootDerivBounds
import Hilbert16.TerminalModels.RootShellLower
/-! # State slopes of a simple-root box factor near its root -/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Metric Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- If a complex function `e` is differentiable at a real point `z`, then the function `ℝ → ℝ`
given by the imaginary part of `e` is also differentiable at `z`, with derivative `e'.im`. -/
private theorem hasDerivAt_im_of_complex {e : ℂ → ℂ} {e' : ℂ} {z : ℝ} (h : HasDerivAt e e' z) :
    HasDerivAt (fun x : ℝ => (e x).im) e'.im z := by
  have A : HasFDerivAt ((↑) : ℝ → ℂ) Complex.ofRealCLM z := Complex.ofRealCLM.hasFDerivAt
  have B :
    HasFDerivAt e ((ContinuousLinearMap.smulRight 1 e' : ℂ →L[ℂ] ℂ).restrictScalars ℝ)
      (Complex.ofRealCLM z) :=
    h.hasFDerivAt.restrictScalars ℝ
  have C : HasFDerivAt Complex.im Complex.imCLM (e (Complex.ofRealCLM z)) := Complex.imCLM.hasFDerivAt
  simpa using! (C.comp z (B.comp z A)).hasDerivAt

private theorem abs_real_deriv_eq_norm_deriv_of_eventuallyEq_zero {e : ℂ → ℂ} {z : ℝ}
    (he : DifferentiableAt ℂ e (z : ℂ))
    (h_im : (fun x : ℝ => (e (x : ℂ)).im) =ᶠ[nhds z] 0) :
    |deriv (fun x : ℝ => (e (x : ℂ)).re) z| = ‖deriv e (z : ℂ)‖ := by
  have hD : HasDerivAt e (deriv e (z : ℂ)) (z : ℂ) := he.hasDerivAt
  have h_re : HasDerivAt (fun x : ℝ => (e (x : ℂ)).re) ((deriv e (z : ℂ)).re) z :=
    hD.real_of_complex
  have h_im_deriv : HasDerivAt (fun x : ℝ => (e (x : ℂ)).im) ((deriv e (z : ℂ)).im) z :=
    hasDerivAt_im_of_complex hD
  have h_zero : HasDerivAt (fun x : ℝ => (e (x : ℂ)).im) 0 z :=
    (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq h_im
  have h_im_zero : (deriv e (z : ℂ)).im = 0 := h_im_deriv.unique h_zero
  have heq : deriv e (z : ℂ) = (((deriv e (z : ℂ)).re : ℝ) : ℂ) := by
    apply Complex.ext
    · rfl
    · rw [Complex.ofReal_im, h_im_zero]
  have hnorm : ‖deriv e (z : ℂ)‖ = |(deriv e (z : ℂ)).re| := by
    conv_lhs => rw [heq]
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [h_re.deriv, hnorm]

private theorem analyticAt_factorArgs {k n : ℕ} (β : ComplexSpace k) (Y : ComplexSpace n) (ζ : ℂ) :
    AnalyticAt ℂ (fun w : ℂ => factorArgs β Y w) ζ := by
  have hproj : ∀ i : Fin (k + n + 1), AnalyticAt ℂ (fun w : ℂ => factorArgs β Y w i) ζ := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · simp only [factorArgs, Fin.append_left]
        exact analyticAt_const
      · simp only [factorArgs, Fin.append_left, Fin.append_right]
        exact analyticAt_const
    · have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      simp only [factorArgs, Fin.append_right]
      exact analyticAt_id
  exact AnalyticAt.pi hproj

private theorem dist_factorArgs_last_le {k n : ℕ} (β : ComplexSpace k) (Y : ComplexSpace n)
    (ζ₁ ζ₂ : ℂ) :
    dist (factorArgs β Y ζ₁) (factorArgs β Y ζ₂) ≤ dist ζ₁ ζ₂ := by
  rw [dist_eq_norm, dist_eq_norm, factorArgs_sub, sub_self, sub_self]
  have hz : ‖ζ₁ - ζ₂‖ ≤ ‖ζ₁ - ζ₂‖ := le_rfl
  have h0k : ‖(0 : ComplexSpace k)‖ ≤ ‖ζ₁ - ζ₂‖ := by
    rw [norm_zero]
    exact norm_nonneg _
  have h0n : ‖(0 : ComplexSpace n)‖ ≤ ‖ζ₁ - ζ₂‖ := by
    rw [norm_zero]
    exact norm_nonneg _
  exact norm_factorArgs_le 0 0 (ζ₁ - ζ₂) h0k h0n hz

/- Proof sketch. Let `p`, `τ` be the common parameters and clock, `X =
N.profiles.value p τ 1` (common), `φ t = N.factor.value p X t`, `c = root p X`,
`ρ = N.factor.radius ≥ F.room`, `B = F.analyticBound ≥ N.factor.field.bound`,
`m = F.regularMargin`; `|zᵢ - c| < η ≤ ρ / 16` and
`η ≤ m ρ² / (1024 B)` (`boxScaleTolerance`). Let
`Φ ζ = N.factor.field.value (complex arguments with last coordinate ζ)`
(as `factorArgs` in RootShellLower/RootDerivBounds). By `N.room` at `x₀` the
argument of `x₀` is in the sup-norm ball of radius `ρ`, so for
`ζ ∈ ball (c : ℂ) (ρ / 2)` the argument lies in `ball center (2ρ) ⊆ domain`:
`Φ` is analytic there with `‖Φ‖ ≤ B`, real on real points (`real_values`), and
`φ' t = (Φ' t).re` with `|φ' t| = ‖Φ' t‖` at real `t` there
(`HasDerivAt.real_of_complex`; the imaginary part of `Φ'` vanishes since `Φ`
is real on a real interval). Then `‖Φ' c‖ ≥ m`, and
`complex_deriv_margin_near_center` (`R = ρ/2`, `δ = 0`, `s = η`) gives
`‖Φ'‖ ≥ m / 2` on `ball c η`, while `cauchy_first_deriv_bound` (`r = ρ/2`)
gives `‖Φ'‖ ≤ 8B / ρ ≤ 8B / F.room` there. The mean value theorem
(`exists_deriv_eq_slope`) on the segment between `z₀` and `z₁` (inside
`ball c η`) writes the slope as `φ' ξ`. -/
/-- For a simple-root box at a tolerance below `boxScaleTolerance`, the
difference quotient of the factor between two realized states at one clock
and one parameter lies between half the root margin and a frame bound.
Source: 09-subdivision.tex:365–401. -/
theorem root_slope_bounds {Q : ScalarIdentityPiece A} {η : ℝ} {F : TerminalAnalyticFrame}
    (N : TerminalBoxForm Q η) (hfactor : N.factor.FitsFrame F)
    (hη : η ≤ boxScaleTolerance F) (root : Space a → Space N.profiles.count → ℝ)
    (hroot : ∀ x ∈ Q.region,
      let p := fun j : Fin a => x (Fin.castAdd 2 j)
      let X := N.profiles.value p (Q.coordinate x).1 1
      N.factor.value p X (root p X) = 0 ∧
      F.regularMargin ≤ |deriv (N.factor.value p X) (root p X)| ∧
      |(Q.coordinate x).2 - root p X| < η ∧
      N.factor.value p 0 (root p 0) = 0 ∧
      F.regularMargin ≤ |deriv (N.factor.value p 0) (root p 0)|)
    {x₀ x₁ : Space (a + 2)} (h₀ : x₀ ∈ Q.region) (h₁ : x₁ ∈ Q.region)
    (hp : (fun i => x₀ (Fin.castAdd 2 i)) = (fun i => x₁ (Fin.castAdd 2 i)))
    (hτ : (Q.coordinate x₀).1 = (Q.coordinate x₁).1)
    (hz : (Q.coordinate x₀).2 ≠ (Q.coordinate x₁).2) :
    F.regularMargin / 2 ≤
        |(boxFactorAt N x₁ - boxFactorAt N x₀) / ((Q.coordinate x₁).2 - (Q.coordinate x₀).2)| ∧
      |(boxFactorAt N x₁ - boxFactorAt N x₀) / ((Q.coordinate x₁).2 - (Q.coordinate x₀).2)| ≤
        8 * F.analyticBound / F.room := by
  set p : Space a := fun j : Fin a => x₀ (Fin.castAdd 2 j)
  have hp₁ : (fun j : Fin a => x₁ (Fin.castAdd 2 j)) = p := hp.symm
  set τ : ℝ := (Q.coordinate x₀).1
  have hτ₁ : (Q.coordinate x₁).1 = τ := hτ.symm
  set X : Space N.profiles.count := N.profiles.value p τ 1
  set z₀ : ℝ := (Q.coordinate x₀).2
  set z₁ : ℝ := (Q.coordinate x₁).2
  set c : ℝ := root p X
  set ρ : ℝ := N.factor.radius
  set B : ℝ := F.analyticBound
  set m : ℝ := F.regularMargin
  set β : Space N.factor.ordinaryCount := N.factor.ordinary p

  have hbf₀ : boxFactorAt N x₀ = N.factor.value p X z₀ := rfl
  have hbf₁ : boxFactorAt N x₁ = N.factor.value p X z₁ := by
    dsimp [boxFactorAt]
    rw [hp₁, hτ₁]

  have hroot₀ := hroot x₀ h₀
  dsimp only at hroot₀
  have hroot_zero : N.factor.value p X c = 0 := hroot₀.1
  have hroot_deriv : m ≤ |deriv (N.factor.value p X) c| := hroot₀.2.1
  have hz₀_c : |z₀ - c| < η := hroot₀.2.2.1
  have hroot₁ := hroot x₁ h₁
  dsimp only at hroot₁
  rw [hp₁, hτ₁] at hroot₁
  have hz₁_c : |z₁ - c| < η := hroot₁.2.2.1

  have hρ_pos : 0 < ρ := N.factor.radius_positive
  have hB_pos : 0 < B := F.analyticBound_positive
  have hm_pos : 0 < m := F.regularMargin_positive
  have hroom_pos : 0 < F.room := F.room_positive
  have hB_field : N.factor.field.bound ≤ B := hfactor.2.1
  have hroom_ρ : F.room ≤ ρ := hfactor.2.2
  have hη_room : η ≤ F.room / 16 := hη.trans (min_le_left _ _)
  have hη_lip' : η ≤ m * F.room ^ 2 / (1024 * B) := hη.trans (min_le_right _ _)
  have hη_ρ : η ≤ ρ / 16 := hη_room.trans (by linarith)

  set R : ℝ := ρ / 2
  have hR_pos : 0 < R := div_pos hρ_pos two_pos

  have hroom₀ := N.room x₀ h₀
  have hu₀ : factorArgs (complexify β) (complexify X) (z₀ : ℂ) ∈ ball N.factor.center ρ := by
    have harg : factorArgs (complexify β) (complexify X) (z₀ : ℂ) =
        complexify (N.factor.arguments p X z₀) := (complexify_factorArgs β X z₀).symm
    rw [harg]
    exact hroom₀

  set Φ : ℂ → ℂ := fun ζ => N.factor.field.value (factorArgs (complexify β) (complexify X) ζ)

  have hdom : ∀ ζ ∈ ball (c : ℂ) R, factorArgs (complexify β) (complexify X) ζ ∈ N.factor.field.domain := by
    intro ζ hζ
    have hdist_z₀ : dist ζ (z₀ : ℂ) < ρ := by
      have h1 : dist ζ (c : ℂ) < R := mem_ball.mp hζ
      have h2 : dist (c : ℂ) (z₀ : ℂ) = |z₀ - c| := by
        rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      have h3 := dist_triangle ζ (c : ℂ) (z₀ : ℂ)
      dsimp [R] at h1 ⊢
      linarith [hz₀_c, hη_ρ]
    have hdist_u₀ : dist (factorArgs (complexify β) (complexify X) ζ)
        (factorArgs (complexify β) (complexify X) (z₀ : ℂ)) < ρ :=
      (dist_factorArgs_last_le (complexify β) (complexify X) ζ (z₀ : ℂ)).trans_lt hdist_z₀
    have hdist_center : dist (factorArgs (complexify β) (complexify X) ζ) N.factor.center < 2 * ρ := by
      calc dist (factorArgs (complexify β) (complexify X) ζ) N.factor.center
        _ ≤ dist (factorArgs (complexify β) (complexify X) ζ)
              (factorArgs (complexify β) (complexify X) (z₀ : ℂ)) +
            dist (factorArgs (complexify β) (complexify X) (z₀ : ℂ)) N.factor.center :=
          dist_triangle _ _ _
        _ < ρ + ρ := add_lt_add hdist_u₀ (mem_ball.mp hu₀)
        _ = 2 * ρ := by ring
    exact N.factor.larger_room (mem_ball.mpr hdist_center)

  have hΦ_anal : AnalyticOnNhd ℂ Φ (ball (c : ℂ) R) := by
    intro ζ hζ
    have hanal_field : AnalyticAt ℂ N.factor.field.value (factorArgs (complexify β) (complexify X) ζ) :=
      N.factor.field.analytic _ (hdom ζ hζ)
    have hanal_args : AnalyticAt ℂ (fun w => factorArgs (complexify β) (complexify X) w) ζ :=
      analyticAt_factorArgs (complexify β) (complexify X) ζ
    exact hanal_field.comp hanal_args

  have hΦ_bound : ∀ z ∈ ball (c : ℂ) R, ‖Φ z‖ ≤ B := by
    intro z hz
    exact (N.factor.field.bounded _ (hdom z hz)).trans hB_field

  have h_im_ball : ∀ t ∈ Metric.ball c R, (Φ (t : ℂ)).im = 0 := by
    intro t ht
    have ht_c : (t : ℂ) ∈ ball (c : ℂ) R := by
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact mem_ball.mp ht
    have harg : factorArgs (complexify β) (complexify X) (t : ℂ) =
        complexify (N.factor.arguments p X t) := (complexify_factorArgs β X t).symm
    have hmem : complexify (N.factor.arguments p X t) ∈ N.factor.field.domain := by
      rw [← harg]
      exact hdom (t : ℂ) ht_c
    have hreal := N.factor.field.real_values (N.factor.arguments p X t) hmem
    show (N.factor.field.value (factorArgs (complexify β) (complexify X) (t : ℂ))).im = 0
    rw [harg]
    exact hreal

  have h_eventually_zero : ∀ t ∈ Metric.ball c R, (fun x : ℝ => (Φ (x : ℂ)).im) =ᶠ[nhds t] 0 := by
    intro t ht
    exact Filter.eventually_of_mem (isOpen_ball.mem_nhds ht) h_im_ball

  have h_re_eq : (fun x : ℝ => (Φ (x : ℂ)).re) = fun x => N.factor.value p X x := by
    funext x
    show (N.factor.field.value (factorArgs (complexify β) (complexify X) (x : ℂ))).re =
      N.factor.field.realValue (N.factor.arguments p X x)
    rw [← complexify_factorArgs]
    rfl

  have h_deriv_eq : ∀ t ∈ Metric.ball c R, |deriv (N.factor.value p X) t| = ‖deriv Φ (t : ℂ)‖ := by
    intro t ht
    have ht_c : (t : ℂ) ∈ ball (c : ℂ) R := by
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact mem_ball.mp ht
    have hdiff : DifferentiableAt ℂ Φ (t : ℂ) := (hΦ_anal (t : ℂ) ht_c).differentiableAt
    have h := abs_real_deriv_eq_norm_deriv_of_eventuallyEq_zero hdiff (h_eventually_zero t ht)
    rw [h_re_eq] at h
    exact h

  have hc_mem : c ∈ Metric.ball c R := mem_ball_self hR_pos
  have hcenter : m ≤ ‖deriv Φ (c : ℂ)‖ := by rwa [← h_deriv_eq c hc_mem]

  have hlip_bound : (32 * B / R ^ 2) * η ≤ m / 2 := by
    have hR2 : R ^ 2 = ρ ^ 2 / 4 := by
      dsimp [R]
      ring
    have hdiv : 32 * B / R ^ 2 = 128 * B / ρ ^ 2 := by
      rw [hR2]
      have : ρ ≠ 0 := hρ_pos.ne'
      field_simp
      ring
    rw [hdiv]
    have h128 : (0 : ℝ) ≤ 128 * B / ρ ^ 2 := by positivity
    calc (128 * B / ρ ^ 2) * η ≤ (128 * B / ρ ^ 2) * (m * F.room ^ 2 / (1024 * B)) :=
        mul_le_mul_of_nonneg_left hη_lip' h128
      _ ≤ (128 * B / ρ ^ 2) * (m * ρ ^ 2 / (1024 * B)) := by
        refine mul_le_mul_of_nonneg_left ?_ h128
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        refine mul_le_mul_of_nonneg_left ?_ hm_pos.le
        nlinarith [hroom_ρ, hroom_pos]
      _ = m / 8 := by
        have : ρ ≠ 0 := hρ_pos.ne'
        have : B ≠ 0 := hB_pos.ne'
        field_simp
        ring
      _ ≤ m / 2 := by linarith [hm_pos]

  have hmargin := complex_deriv_margin_near_center hR_pos hΦ_anal hΦ_bound hm_pos hcenter
    (ρc := (c : ℂ)) (s := η) (δ := 0) ((abs_nonneg _).trans hz₀_c.le)
    (by rw [sub_self, norm_zero])
    (by
      show η + 0 ≤ R / 4
      rw [add_zero]
      dsimp [R]
      linarith)
    (by
      rw [add_zero]
      exact hlip_bound)

  have hcauchy := cauchy_first_deriv_bound hR_pos hΦ_anal hΦ_bound

  have h_deriv_bounds : ∀ t ∈ Metric.ball c η,
      m / 2 ≤ |deriv (N.factor.value p X) t| ∧
      |deriv (N.factor.value p X) t| ≤ 8 * B / F.room := by
    intro t ht
    have ht_R : t ∈ Metric.ball c R := by
      rw [mem_ball] at ht ⊢
      dsimp [R]
      linarith [hη_ρ]
    rw [h_deriv_eq t ht_R]
    have ht_C : (t : ℂ) ∈ ball (c : ℂ) η := by
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact mem_ball.mp ht
    have hlo := hmargin (t : ℂ) ht_C
    have hhi_closed : (t : ℂ) ∈ closedBall (c : ℂ) (R / 2) := by
      rw [mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hdist : dist t c < η := mem_ball.mp ht
      rw [dist_eq_norm, Real.norm_eq_abs] at hdist
      have : η ≤ R / 2 := by
        dsimp [R]
        linarith [hη_ρ]
      linarith
    have hhi := hcauchy (t : ℂ) hhi_closed
    have hhi' : 4 * B / R ≤ 8 * B / F.room := by
      dsimp [R]
      have : ρ ≠ 0 := hρ_pos.ne'
      have heq : 4 * B / (ρ / 2) = 8 * B / ρ := by ring
      rw [heq]
      exact div_le_div_of_nonneg_left (by positivity) hroom_pos hroom_ρ
    exact ⟨hlo, hhi.trans hhi'⟩

  set g : ℝ → ℝ := fun t => N.factor.value p X t
  have hz₀_mem : z₀ ∈ Metric.ball c η := by
    rw [mem_ball, dist_eq_norm, Real.norm_eq_abs]
    exact hz₀_c
  have hz₁_mem : z₁ ∈ Metric.ball c η := by
    rw [mem_ball, dist_eq_norm, Real.norm_eq_abs]
    exact hz₁_c
  have hsub_η : uIcc z₀ z₁ ⊆ Metric.ball c η := uIcc_subset_ball_of_mem hz₀_mem hz₁_mem
  have hsub_R : Metric.ball c η ⊆ Metric.ball c R := fun t ht => by
    rw [mem_ball] at ht ⊢
    dsimp [R]
    linarith [hη_ρ]
  have hsub_all : uIcc z₀ z₁ ⊆ Metric.ball c R := hsub_η.trans hsub_R

  have hmem_domain : ∀ w ∈ Metric.ball c R,
      complexify (Fin.append (Fin.append β X) (fun _ : Fin 1 => w)) ∈ N.factor.field.domain := by
    intro w hw
    have hw_C : (w : ℂ) ∈ ball (c : ℂ) R := by
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact mem_ball.mp hw
    rw [complexify_factorArgs]
    exact hdom (w : ℂ) hw_C

  have hcont_g : ContinuousOn g (uIcc z₀ z₁) :=
    factor_value_continuousOn_state N.factor.field β X (fun w hw => hmem_domain w (hsub_all hw))
  have hdiff_g : DifferentiableOn ℝ g (interior (uIcc z₀ z₁)) :=
    (factor_value_differentiableOn_state N.factor.field β X
      (fun w hw => hmem_domain w (hsub_all hw))).mono interior_subset

  rcases lt_or_gt_of_ne hz with hlt | hgt
  · rw [uIcc_of_le hlt.le] at hcont_g hdiff_g hsub_η
    rw [interior_Icc] at hdiff_g
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope g hlt hcont_g hdiff_g
    have hξ_ball : ξ ∈ Metric.ball c η := hsub_η (Ioo_subset_Icc_self hξ)
    have ⟨hξ_lo, hξ_hi⟩ := h_deriv_bounds ξ hξ_ball
    have hslope_eq : (boxFactorAt N x₁ - boxFactorAt N x₀) / (z₁ - z₀) = deriv g ξ := by
      rw [hbf₁, hbf₀, hslope]
    rw [hslope_eq]
    exact ⟨hξ_lo, hξ_hi⟩
  · rw [uIcc_of_ge hgt.le] at hcont_g hdiff_g hsub_η
    rw [interior_Icc] at hdiff_g
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope g hgt hcont_g hdiff_g
    have hξ_ball : ξ ∈ Metric.ball c η := hsub_η (Ioo_subset_Icc_self hξ)
    have ⟨hξ_lo, hξ_hi⟩ := h_deriv_bounds ξ hξ_ball
    have hdiv_eq : (boxFactorAt N x₁ - boxFactorAt N x₀) / (z₁ - z₀) =
        (g z₀ - g z₁) / (z₀ - z₁) := by
      rw [hbf₁, hbf₀]
      have h1 : g z₁ - g z₀ = -(g z₀ - g z₁) := by ring
      have h2 : z₁ - z₀ = -(z₀ - z₁) := by ring
      rw [h1, h2, neg_div_neg_eq]
    have hslope_eq : (boxFactorAt N x₁ - boxFactorAt N x₀) / (z₁ - z₀) = deriv g ξ := by
      rw [hdiv_eq, hslope]
    rw [hslope_eq]
    exact ⟨hξ_lo, hξ_hi⟩

end Hilbert16.TerminalModels
