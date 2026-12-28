import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalModels.AnnulusDerivIdent
import Hilbert16.TerminalModels.Pending.HolomorphicLipschitz
import Hilbert16.TerminalModels.RootDerivBounds
/-! # The annulus error is linear in the generators

For a bounded analytic factor normalized to one at zero profile, with the
profile arguments in the factor ball, the factor error and the logarithmic
state derivative are bounded by a fixed multiple of the largest generator
(Cauchy bounds on the larger ball).
Source: 09-subdivision.tex:233–254.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Metric Hilbert16.Blueprint

/-- The factor arguments at state zero, as a function of the complex profile
arguments. -/
def profileArgs {k n : ℕ} (β : ComplexSpace k) (Y : ComplexSpace n) : ComplexSpace (k + n + 1) :=
  Fin.append (Fin.append β Y) (fun _ : Fin 1 => (0 : ℂ))

theorem profileArgs_sub {k n : ℕ} (β : ComplexSpace k) (Y Y' : ComplexSpace n) :
    profileArgs β Y - profileArgs β Y' = Fin.append (Fin.append 0 (Y - Y')) (fun _ : Fin 1 => (0 : ℂ)) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp [profileArgs, Fin.append_left]
    · simp [profileArgs, Fin.append_left, Fin.append_right]
  · simp [profileArgs, Fin.append_right]

theorem norm_profileArgs_sub {k n : ℕ} (β : ComplexSpace k) (Y Y' : ComplexSpace n) :
    ‖profileArgs β Y - profileArgs β Y'‖ = ‖Y - Y'‖ := by
  rw [profileArgs_sub]
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · simp [Fin.append_left]
      · simpa [Fin.append_left, Fin.append_right] using norm_le_pi_norm (Y - Y') j
    · simp [Fin.append_right]
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
    have h := norm_le_pi_norm (Fin.append (Fin.append (0 : ComplexSpace k) (Y - Y'))
      (fun _ : Fin 1 => (0 : ℂ))) (Fin.castAdd 1 (Fin.natAdd k j))
    simpa [Fin.append_left, Fin.append_right] using h

theorem profileArgs_analytic {k n : ℕ} (β : ComplexSpace k) (Y : ComplexSpace n) :
    AnalyticAt ℂ (fun Y : ComplexSpace n => profileArgs β Y) Y := by
  have hproj : ∀ j : Fin n, AnalyticAt ℂ (fun v : ComplexSpace n => v j) Y :=
    fun j => (ContinuousLinearMap.proj (R := ℂ) j).analyticAt Y
  refine AnalyticAt.pi fun i => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · show AnalyticAt ℂ (fun Y : ComplexSpace n => profileArgs β Y (Fin.castAdd 1 (Fin.castAdd n i))) Y
      simp only [profileArgs, Fin.append_left]
      exact analyticAt_const
    · show AnalyticAt ℂ (fun Y : ComplexSpace n => profileArgs β Y (Fin.castAdd 1 (Fin.natAdd k j))) Y
      simp only [profileArgs, Fin.append_left, Fin.append_right]
      exact hproj j
  · show AnalyticAt ℂ (fun Y : ComplexSpace n => profileArgs β Y (Fin.natAdd (k + n) i)) Y
    simp only [profileArgs, Fin.append_right]
    exact analyticAt_const

theorem complexify_profileArgs {k n : ℕ} (β : Space k) (Y : Space n) :
    complexify (Fin.append (Fin.append β Y) (fun _ : Fin 1 => (0 : ℝ))) =
      profileArgs (complexify β) (complexify Y) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp [profileArgs, complexify, Fin.append_left]
    · simp [profileArgs, complexify, Fin.append_left, Fin.append_right]
  · simp [profileArgs, complexify, Fin.append_right]

theorem complexify_zero_vec (n : ℕ) : complexify (0 : Space n) = 0 := by
  funext i; simp [complexify]

theorem norm_complexify_AnnulusSmallError {n : ℕ} (X : Space n) : ‖complexify X‖ = ‖X‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
    simpa [complexify, Complex.norm_real] using norm_le_pi_norm X j
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
    simpa [complexify, Complex.norm_real] using norm_le_pi_norm (complexify X) j

/-- The annulus error bound: factor error plus logarithmic state derivative
at most a fixed multiple of the profile size. -/
theorem annulus_error_le {k n : ℕ} (E : BoundedAnalyticField (k + n + 1))
    (C : ComplexSpace (k + n + 1)) {R : ℝ} (hR : 0 < R) (hroom : ball C (2 * R) ⊆ E.domain)
    (β : Space k) (X : Space n)
    (hX : complexify (Fin.append (Fin.append β X) (fun _ : Fin 1 => (0 : ℝ))) ∈ ball C R)
    (hnorm : E.realValue (Fin.append (Fin.append β (0 : Space n)) (fun _ : Fin 1 => (0 : ℝ))) = 1)
    (hXs : ‖X‖ < R / 2) (s : Fin n → ℝ) :
    |E.realValue (Fin.append (Fin.append β X) (fun _ : Fin 1 => (0 : ℝ))) - 1| +
      |∑ j, s j * X j * fderiv ℝ (fun Y => E.realValue
        (Fin.append (Fin.append β Y) (fun _ : Fin 1 => (0 : ℝ)))) X (Pi.single j 1)| ≤
      4 * E.bound / R * (1 + ∑ j, |s j|) * ‖X‖ := by
  set cβ := complexify β
  set cX := complexify X
  let g : ComplexSpace n → ℂ := fun Y => E.value (profileArgs cβ Y)
  have hXc : profileArgs cβ cX ∈ ball C R := by
    rw [← complexify_profileArgs]; exact hX
  have hdom : ∀ Y ∈ ball cX R, profileArgs cβ Y ∈ E.domain := by
    intro Y hY
    apply hroom
    rw [mem_ball] at hY hXc ⊢
    calc dist (profileArgs cβ Y) C ≤ dist (profileArgs cβ Y) (profileArgs cβ cX) +
          dist (profileArgs cβ cX) C := dist_triangle _ _ _
      _ < R + R := by
          refine add_lt_add ?_ hXc
          rw [dist_eq_norm, norm_profileArgs_sub, ← dist_eq_norm]; exact hY
      _ = 2 * R := by ring
  have hgan : AnalyticOnNhd ℂ g (ball cX R) := fun Y hY =>
    (E.analytic _ (hdom Y hY)).comp (profileArgs_analytic cβ Y)
  have hgbd : ∀ Y ∈ ball cX R, ‖g Y‖ ≤ E.bound := fun Y hY => E.bounded _ (hdom Y hY)
  have hreal : ∀ Y : Space n, E.realValue (Fin.append (Fin.append β Y)
      (fun _ : Fin 1 => (0 : ℝ))) = (g (complexify Y)).re := by
    intro Y
    show (E.value (complexify (Fin.append (Fin.append β Y) (fun _ : Fin 1 => (0 : ℝ))))).re = _
    rw [complexify_profileArgs]
  have hcXn : ‖cX‖ = ‖X‖ := norm_complexify_AnnulusSmallError X
  have h0 : (0 : ComplexSpace n) ∈ ball cX R := by
    rw [mem_ball, dist_eq_norm, zero_sub, norm_neg, hcXn]; linarith
  have hg0 : g 0 = 1 := by
    have hre : (g 0).re = 1 := by
      rw [← complexify_zero_vec n, ← hreal]; exact hnorm
    have him : (g 0).im = 0 := by
      have h := E.real_values (Fin.append (Fin.append β (0 : Space n)) (fun _ : Fin 1 => (0 : ℝ)))
      change complexify _ ∈ E.domain → (E.value (complexify _)).im = 0 at h
      rw [complexify_profileArgs, complexify_zero_vec] at h
      exact h (hdom 0 h0)
    exact Complex.ext hre him
  -- the factor error
  have h1 : |E.realValue (Fin.append (Fin.append β X) (fun _ : Fin 1 => (0 : ℝ))) - 1| ≤
      4 * E.bound / R * ‖X‖ := by
    rw [hreal, ← Complex.one_re, ← hg0, ← Complex.sub_re]
    refine (Complex.abs_re_le_norm _).trans ?_
    have hl := norm_sub_le_of_bounded_holomorphic hR hgan.differentiableOn hgbd
      (u := cX) (v := 0) (mem_ball_self (by linarith)) (by
        rw [zero_sub, norm_neg, hcXn]; exact hXs)
    rw [norm_sub_rev, zero_sub, norm_neg, hcXn] at hl
    exact hl
  -- the partial derivatives
  have hD : ∀ j, |fderiv ℝ (fun Y => E.realValue
      (Fin.append (Fin.append β Y) (fun _ : Fin 1 => (0 : ℝ)))) X (Pi.single j 1)| ≤
      4 * E.bound / R := by
    intro j
    have hdiffOn := factor_value_differentiable_profile E β 0 (s := ball X (R / 2)) (by
      intro Y hY
      rw [complexify_profileArgs]
      apply hdom
      rw [mem_ball, dist_eq_norm] at hY ⊢
      have e : complexify Y - cX = complexify (Y - X) := by funext i; simp [complexify, cX]
      rw [e, norm_complexify_AnnulusSmallError]; linarith)
    have hdiff : DifferentiableAt ℝ (fun Y => E.realValue
        (Fin.append (Fin.append β Y) (fun _ : Fin 1 => (0 : ℝ)))) X :=
      hdiffOn.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (by linarith)))
    rw [fderiv_apply_eq_deriv_line _ X _ hdiff]
    let ej : ComplexSpace n := Pi.single j 1
    let φ : ℂ → ℂ := fun ζ => g (cX + ζ • ej)
    have hej : ‖ej‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
      by_cases hij : i = j
      · subst hij; simp [ej]
      · simp [ej, Pi.single_apply, hij]
    have hmemφ : ∀ ζ ∈ ball (0 : ℂ) R, cX + ζ • ej ∈ ball cX R := by
      intro ζ hζ
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
      rw [mem_ball, dist_zero_right] at hζ
      calc ‖ζ‖ * ‖ej‖ ≤ ‖ζ‖ * 1 := mul_le_mul_of_nonneg_left hej (norm_nonneg _)
        _ < R := by rw [mul_one]; exact hζ
    have hφan : AnalyticOnNhd ℂ φ (ball 0 R) := by
      intro ζ hζ
      have hlin : AnalyticAt ℂ (fun ζ : ℂ => cX + ζ • ej) ζ :=
        analyticAt_const.add (analyticAt_id.smul analyticAt_const)
      exact AnalyticAt.comp (f := fun ζ : ℂ => cX + ζ • ej) (hgan _ (hmemφ ζ hζ)) hlin
    have hφbd : ∀ ζ ∈ ball (0 : ℂ) R, ‖φ ζ‖ ≤ E.bound := fun ζ hζ => hgbd _ (hmemφ ζ hζ)
    have hfun : (fun t : ℝ => E.realValue (Fin.append (Fin.append β (X + t • Pi.single j 1))
        (fun _ : Fin 1 => (0 : ℝ)))) = fun t : ℝ => (φ (t : ℂ)).re := by
      funext t
      rw [hreal]
      congr 2
      funext i
      by_cases hij : i = j
      · subst hij; simp [complexify, ej, cX]
      · simp [complexify, ej, cX, Pi.single_apply, hij]
    rw [hfun]
    have hφd : HasDerivAt φ (deriv φ 0) ((0 : ℝ) : ℂ) := by
      rw [Complex.ofReal_zero]
      exact (hφan 0 (mem_ball_self hR)).differentiableAt.hasDerivAt
    rw [hφd.real_of_complex.deriv]
    refine (Complex.abs_re_le_norm _).trans ?_
    exact cauchy_first_deriv_bound hR hφan hφbd 0 (mem_closedBall_self (by linarith))
  -- the logarithmic state derivative
  have h2 : |∑ j, s j * X j * fderiv ℝ (fun Y => E.realValue
      (Fin.append (Fin.append β Y) (fun _ : Fin 1 => (0 : ℝ)))) X (Pi.single j 1)| ≤
      (∑ j, |s j|) * (4 * E.bound / R * ‖X‖) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [abs_mul, abs_mul]
    have hXj : |X j| ≤ ‖X‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm X j
    have hB : 0 ≤ 4 * E.bound / R := by have := E.bound_positive; positivity
    calc |s j| * |X j| * |fderiv ℝ _ X (Pi.single j 1)| ≤ |s j| * ‖X‖ * (4 * E.bound / R) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hXj (abs_nonneg _)) (hD j) (abs_nonneg _)
            (by positivity)
      _ = |s j| * (4 * E.bound / R * ‖X‖) := by ring
  calc _ ≤ 4 * E.bound / R * ‖X‖ + (∑ j, |s j|) * (4 * E.bound / R * ‖X‖) := add_le_add h1 h2
    _ = 4 * E.bound / R * (1 + ∑ j, |s j|) * ‖X‖ := by ring

end Hilbert16.TerminalModels
