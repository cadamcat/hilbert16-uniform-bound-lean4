import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Hilbert16.EliminationNumerics.InverseDerivatives
/-!
# A local inverse on explicit balls

Let `f` be `C^K` (`K ≥ 2`) on a ball of radius `ρ` about `x₀`, with
`Df(x₀) = L`, `‖L⁻¹‖ ≤ l` and `‖D^j f‖ ≤ Λ` there for `1 ≤ j ≤ K`. If
`ρ l Λ ≤ 1/2`, then `f` has a `C^K` inverse on the image ball of radius
`ρ / (4 l)`, with values in the source ball, a linear displacement bound and
derivative `Dg = (Df ∘ g)⁻¹`.
-/

noncomputable section

namespace Hilbert16.EliminationNumerics

open Set Filter Metric ContinuousLinearMap
open scoped Topology NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Under the second-derivative bound, `L⁻¹ Df` stays within `1/2` of the identity. -/
theorem near_identity_of_bounds {f : E → E} {x₀ : E} {L : E ≃L[ℝ] E} {K : ℕ} (hK : 2 ≤ K)
    {ρ l Λ : ℝ} (hl : 0 ≤ l) (hL : ‖(L.symm : E →L[ℝ] E)‖ ≤ l)
    (hsmooth : ContDiffOn ℝ K f (ball x₀ ρ)) (hder : fderiv ℝ f x₀ = L)
    (hfb : ∀ j, 1 ≤ j → j ≤ K → ∀ x ∈ ball x₀ ρ, ‖iteratedFDeriv ℝ j f x‖ ≤ Λ)
    (hsmall : ρ * l * Λ ≤ 1 / 2) :
    (∀ x ∈ ball x₀ ρ, ‖fderiv ℝ f x - L‖ ≤ Λ * ρ) ∧
    ∀ x ∈ ball x₀ ρ,
      (L.symm : E →L[ℝ] E) ∘L fderiv ℝ f x ∈ closedBall (1 : E →L[ℝ] E) (1 / 2) := by
  have hfd : ContDiffOn ℝ 1 (fderiv ℝ f) (ball x₀ ρ) :=
    hsmooth.fderiv_of_isOpen isOpen_ball (by norm_cast)
  have hdiff : ∀ x ∈ ball x₀ ρ, DifferentiableAt ℝ (fderiv ℝ f) x := fun x hx =>
    (hfd.differentiableOn (by norm_num) x hx).differentiableAt (isOpen_ball.mem_nhds hx)
  have hb2 : ∀ x ∈ ball x₀ ρ, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ Λ := fun x hx => by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hfb 2 (by norm_num) hK x hx
  have hρ : ∀ x ∈ ball x₀ ρ, ‖fderiv ℝ f x - L‖ ≤ Λ * ρ := by
    intro x hx
    have hx₀ : x₀ ∈ ball x₀ ρ := mem_ball_self (pos_of_mem_ball hx)
    have h := (convex_ball x₀ ρ).norm_image_sub_le_of_norm_fderiv_le hdiff hb2 hx₀ hx
    rw [hder] at h
    have hΛ : 0 ≤ Λ := le_trans (norm_nonneg _) (hfb 1 le_rfl (by omega) x hx)
    calc ‖fderiv ℝ f x - L‖ ≤ Λ * ‖x - x₀‖ := h
      _ ≤ Λ * ρ := mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact (mem_ball.1 hx).le) hΛ
  refine ⟨hρ, fun x hx => ?_⟩
  rw [mem_closedBall, dist_eq_norm]
  have hone : (1 : E →L[ℝ] E) = (L.symm : E →L[ℝ] E) ∘L (L : E →L[ℝ] E) := by
    ext v; simp
  rw [hone, ← comp_sub]
  calc ‖(L.symm : E →L[ℝ] E) ∘L (fderiv ℝ f x - (L : E →L[ℝ] E))‖
      ≤ ‖(L.symm : E →L[ℝ] E)‖ * ‖fderiv ℝ f x - (L : E →L[ℝ] E)‖ := opNorm_comp_le _ _
    _ ≤ l * (Λ * ρ) := mul_le_mul hL (hρ x hx) (norm_nonneg _) hl
    _ = ρ * l * Λ := by ring
    _ ≤ 1 / 2 := hsmall

/-- The local inverse on explicit balls. -/
theorem local_inverse_of_bounds [CompleteSpace E] {f : E → E} {x₀ : E} {L : E ≃L[ℝ] E}
    {K : ℕ} (hK : 2 ≤ K) {ρ l₀ l Λ : ℝ} (hρ : 0 < ρ) (hl : 1 ≤ l)
    (hL₀ : ‖(L.symm : E →L[ℝ] E)‖ ≤ l₀) (hl₀ : l₀ ≤ l)
    (hsmooth : ContDiffOn ℝ K f (ball x₀ ρ)) (hder : fderiv ℝ f x₀ = L)
    (hfb : ∀ j, 1 ≤ j → j ≤ K → ∀ x ∈ ball x₀ ρ, ‖iteratedFDeriv ℝ j f x‖ ≤ Λ)
    (hsmall : ρ * l * Λ ≤ 1 / 2) :
    ∃ g : E → E,
      ContDiffOn ℝ K g (ball (f x₀) (ρ / (4 * l))) ∧
      (∀ y ∈ ball (f x₀) (ρ / (4 * l)), g y ∈ ball x₀ ρ) ∧
      (∀ y ∈ ball (f x₀) (ρ / (4 * l)), f (g y) = y) ∧
      (∀ x ∈ ball x₀ ρ, f x ∈ ball (f x₀) (ρ / (4 * l)) → g (f x) = x) ∧
      InjOn f (ball x₀ ρ) ∧
      (∀ y ∈ ball (f x₀) (ρ / (4 * l)), ‖g y - x₀‖ ≤ 2 * l₀ * ‖y - f x₀‖) ∧
      (∀ y ∈ ball (f x₀) (ρ / (4 * l)), fderiv ℝ g y = inverse (fderiv ℝ f (g y))) ∧
      (∀ y ∈ ball (f x₀) (ρ / (4 * l)), AnalyticAt ℝ f (g y) → AnalyticAt ℝ g y) := by
  have hl0 : 0 ≤ l := by linarith
  have hl₀0 : 0 ≤ l₀ := le_trans (norm_nonneg _) hL₀
  obtain ⟨hnearL, hnear⟩ := near_identity_of_bounds hK hl0 (hL₀.trans hl₀) hsmooth hder hfb
    hsmall
  have hΛ : 0 ≤ Λ := le_trans (norm_nonneg _) (hfb 1 le_rfl (by omega) x₀ (mem_ball_self hρ))
  have hdiff : ∀ x ∈ ball x₀ ρ, DifferentiableAt ℝ f x := fun x hx =>
    (hsmooth.differentiableOn (by norm_cast; omega) x hx).differentiableAt
      (isOpen_ball.mem_nhds hx)
  set c : ℝ≥0 := (Λ * ρ).toNNReal with hcdef
  have hcc : (c : ℝ) = Λ * ρ := Real.coe_toNNReal _ (mul_nonneg hΛ hρ.le)
  have happrox : ApproximatesLinearOn f (L : E →L[ℝ] E) (ball x₀ ρ) c := by
    intro x hx y hy
    have h := (convex_ball x₀ ρ).norm_image_sub_le_of_norm_fderiv_le' hdiff hnearL hy hx
    rw [hcc]
    simpa using h
  -- The inverse of `Df` at points of the ball.
  have hinv : ∀ x ∈ ball x₀ ρ, (fderiv ℝ f x).IsInvertible := by
    intro x hx
    have hb := hnear x hx
    rw [mem_closedBall, dist_eq_norm] at hb
    have h1 : ((L.symm : E →L[ℝ] E) ∘L fderiv ℝ f x).IsInvertible :=
      isInvertible_of_norm_sub_one_lt (by linarith)
    have h2 : fderiv ℝ f x = (L : E →L[ℝ] E) ∘L ((L.symm : E →L[ℝ] E) ∘L fderiv ℝ f x) := by
      ext v; simp
    rw [h2]
    exact ContinuousLinearMap.IsInvertible.comp ⟨L, rfl⟩ h1
  -- The displacement estimate on the source ball.
  have hdisp : ∀ x ∈ ball x₀ ρ, ‖x - x₀‖ ≤ 2 * l₀ * ‖f x - f x₀‖ := by
    intro x hx
    have hx₀ : x₀ ∈ ball x₀ ρ := mem_ball_self hρ
    have ha := happrox x hx x₀ hx₀
    have h1 : ‖x - x₀‖ ≤ l₀ * ‖(L : E →L[ℝ] E) (x - x₀)‖ := by
      calc ‖x - x₀‖ = ‖(L.symm : E →L[ℝ] E) ((L : E →L[ℝ] E) (x - x₀))‖ := by simp
        _ ≤ ‖(L.symm : E →L[ℝ] E)‖ * ‖(L : E →L[ℝ] E) (x - x₀)‖ := le_opNorm _ _
        _ ≤ l₀ * ‖(L : E →L[ℝ] E) (x - x₀)‖ := mul_le_mul_of_nonneg_right hL₀ (norm_nonneg _)
    have h2 : ‖(L : E →L[ℝ] E) (x - x₀)‖ ≤ ‖f x - f x₀‖ + Λ * ρ * ‖x - x₀‖ := by
      have := norm_sub_le (f x - f x₀) (f x - f x₀ - (L : E →L[ℝ] E) (x - x₀))
      rw [sub_sub_cancel] at this
      have hc' : ‖f x - f x₀ - (L : E →L[ℝ] E) (x - x₀)‖ ≤ Λ * ρ * ‖x - x₀‖ := by
        rw [← hcc]; exact ha
      linarith
    have h3 : l₀ * (Λ * ρ) ≤ 1 / 2 := by
      calc l₀ * (Λ * ρ) ≤ l * (Λ * ρ) := mul_le_mul_of_nonneg_right hl₀ (by positivity)
        _ = ρ * l * Λ := by ring
        _ ≤ 1 / 2 := hsmall
    have h4 : 0 ≤ ‖x - x₀‖ := norm_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left h2 hl₀0]
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- A trivial space: every map is the identity.
    refine ⟨fun _ => x₀, contDiffOn_const, fun _ _ => mem_ball_self hρ,
      fun y _ => Subsingleton.elim _ _, fun x _ _ => Subsingleton.elim _ _,
      fun x _ y _ _ => Subsingleton.elim _ _, fun y _ => by simp [Subsingleton.elim y (f x₀)],
      fun y _ => Subsingleton.elim _ _, fun y _ _ => analyticAt_const⟩
  · -- The nontrivial case.
    have hNpos : 0 < ‖(L.symm : E →L[ℝ] E)‖ := by
      rw [norm_pos_iff]
      intro h0
      obtain ⟨v, hv⟩ := exists_ne (0 : E)
      apply hv
      have : (L.symm : E →L[ℝ] E) v = 0 := by rw [h0]; rfl
      simpa using congrArg L this
    have hcN : (c : ℝ) < ((‖(L.symm : E →L[ℝ] E)‖₊)⁻¹ : ℝ≥0) := by
      rw [NNReal.coe_inv, coe_nnnorm, hcc]
      have h1 : Λ * ρ ≤ 1 / (2 * l) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have h2 : 1 / (2 * l) < 1 / l := by
        apply one_div_lt_one_div_of_lt (by positivity); linarith
      have h3 : 1 / l ≤ ‖(L.symm : E →L[ℝ] E)‖⁻¹ := by
        rw [one_div]; exact inv_anti₀ hNpos (hL₀.trans hl₀)
      linarith
    have hc : Subsingleton E ∨ c < (‖(L.symm : E →L[ℝ] E)‖₊)⁻¹ := Or.inr (by exact_mod_cast hcN)
    set e := happrox.toOpenPartialHomeomorph f (ball x₀ ρ) hc isOpen_ball with hedef
    have he : (e : E → E) = f := rfl
    have hsrc : e.source = ball x₀ ρ := rfl
    have htgt : ball (f x₀) (ρ / (4 * l)) ⊆ e.target := by
      have hsub := happrox.closedBall_subset_target hc isOpen_ball (b := x₀) (ε := ρ / 2)
        (by positivity) (closedBall_subset_ball (by linarith))
      refine (ball_subset_closedBall).trans ((closedBall_subset_closedBall ?_).trans hsub)
      rw [NNReal.coe_inv, coe_nnnorm, hcc]
      have h1 : Λ * ρ ≤ 1 / (2 * l) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have h3 : 1 / l ≤ ‖(L.symm : E →L[ℝ] E)‖⁻¹ := by
        rw [one_div]; exact inv_anti₀ hNpos (hL₀.trans hl₀)
      have h4 : 1 / (2 * l) ≤ ‖(L.symm : E →L[ℝ] E)‖⁻¹ - Λ * ρ := by
        have : 1 / l = 2 * (1 / (2 * l)) := by field_simp
        linarith
      calc ρ / (4 * l) = 1 / (2 * l) * (ρ / 2) := by field_simp; ring
        _ ≤ (‖(L.symm : E →L[ℝ] E)‖⁻¹ - Λ * ρ) * (ρ / 2) :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
    have hmaps : ∀ y ∈ ball (f x₀) (ρ / (4 * l)), e.symm y ∈ ball x₀ ρ := fun y hy =>
      hsrc ▸ e.map_target (htgt hy)
    have hright : ∀ y ∈ ball (f x₀) (ρ / (4 * l)), f (e.symm y) = y := fun y hy =>
      e.right_inv (htgt hy)
    have hderiv : ∀ y ∈ ball (f x₀) (ρ / (4 * l)),
        ∃ f₀' : E ≃L[ℝ] E, (f₀' : E →L[ℝ] E) = fderiv ℝ f (e.symm y) ∧
          HasFDerivAt e (f₀' : E →L[ℝ] E) (e.symm y) := by
      intro y hy
      obtain ⟨f₀', hf₀'⟩ := hinv _ (hmaps y hy)
      refine ⟨f₀', hf₀', ?_⟩
      rw [hf₀', he]
      exact (hdiff _ (hmaps y hy)).hasFDerivAt
    refine ⟨e.symm, ?_, hmaps, hright, ?_, ?_, ?_, ?_, ?_⟩
    · intro y hy
      obtain ⟨f₀', -, hf₀'⟩ := hderiv y hy
      have hcd : ContDiffAt ℝ K e (e.symm y) := by
        rw [he]
        exact hsmooth.contDiffAt (isOpen_ball.mem_nhds (hmaps y hy))
      exact (e.contDiffAt_symm (htgt hy) hf₀' hcd).contDiffWithinAt
    · intro x hx _
      exact e.left_inv (hsrc ▸ hx)
    · exact hsrc ▸ e.injOn
    · intro y hy
      have h := hdisp _ (hmaps y hy)
      rwa [hright y hy] at h
    · intro y hy
      obtain ⟨f₀', hcoe, hf₀'⟩ := hderiv y hy
      rw [(e.hasFDerivAt_symm (htgt hy) hf₀').fderiv, ← hcoe, inverse_equiv]
    · intro y hy han
      obtain ⟨f₀', hcoe, hf₀'⟩ := hderiv y hy
      exact e.analyticAt_symm (htgt hy) han (hf₀'.fderiv)

end Hilbert16.EliminationNumerics
