import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalAnnuli.MixedLipschitz
/-!
# The bounded factor is Lipschitz at zero profiles

If the factor argument with profiles `X` lies in the inner ball of the factor
room and `‖X‖` is less than half its radius, the real factor differs from its
zero-profile value by at most `4 B ‖X‖ / ρ`: the Schwarz lemma on the ray
`λ ↦ (ord, λ X, 0)`.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Metric

theorem factor_lipschitz_zero {k r : ℕ} (F : BoundedAnalyticField (k + r + 1))
    (c : ComplexSpace (k + r + 1)) (ρ : ℝ) (hρ : 0 < ρ)
    (hroom : ball c (2 * ρ) ⊆ F.domain) (ord : Space k) (X : Space r)
    (hq : complexify (Fin.append (Fin.append ord X) (fun _ : Fin 1 => (0 : ℝ))) ∈ ball c ρ)
    (hX : ‖X‖ < ρ / 2) :
    |F.realValue (Fin.append (Fin.append ord X) (fun _ : Fin 1 => (0 : ℝ))) -
      F.realValue (Fin.append (Fin.append ord (0 : Space r)) (fun _ : Fin 1 => (0 : ℝ)))|
      ≤ (4 * F.bound / ρ) * ‖X‖ := by
  have hB := F.bound_positive
  by_cases hX0 : X = 0
  · subst hX0; simp
  have hXpos : 0 < ‖X‖ := norm_pos_iff.mpr hX0
  set R : ℝ := ρ / (2 * ‖X‖) with hR
  have hR1 : 1 < R := by
    rw [hR, lt_div_iff₀ (by positivity)]; linarith
  set arg : ℂ → ComplexSpace (k + r + 1) := fun lam =>
    Fin.append (Fin.append (complexify ord) (lam • complexify X)) (fun _ : Fin 1 => (0 : ℂ))
    with harg
  have harg_dist : ∀ lam : ℂ, dist (arg lam) (arg 1) ≤ ‖lam - 1‖ * ‖X‖ := by
    intro lam
    rw [dist_eq_norm]
    have heq : arg lam - arg 1 = Fin.append (Fin.append (0 : ComplexSpace k)
        ((lam - 1) • complexify X)) (fun _ : Fin 1 => (0 : ℂ)) := by
      funext idx
      refine Fin.addCases (fun m => ?_) (fun m => ?_) idx
      · refine Fin.addCases (fun m => ?_) (fun m => ?_) m
        · simp [harg]
        · simp [harg, sub_smul]
      · simp [harg]
    rw [heq]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro idx
    refine Fin.addCases (fun m => ?_) (fun m => ?_) idx
    · refine Fin.addCases (fun m => ?_) (fun m => ?_) m
      · simp; positivity
      · simp only [Fin.append_left, Fin.append_right, Pi.smul_apply, smul_eq_mul, norm_mul]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        calc ‖complexify X m‖ ≤ ‖complexify X‖ := norm_le_pi_norm _ m
          _ = ‖X‖ := norm_complexify X
    · simp; positivity
  have harg1 : arg 1 = complexify (Fin.append (Fin.append ord X) (fun _ : Fin 1 => (0 : ℝ))) := by
    funext idx
    refine Fin.addCases (fun m => ?_) (fun m => ?_) idx
    · refine Fin.addCases (fun m => ?_) (fun m => ?_) m
      · simp [harg, complexify]
      · simp [harg, complexify]
    · simp [harg, complexify]
  have hroom' : ∀ lam ∈ ball (0 : ℂ) R, arg lam ∈ F.domain := by
    intro lam hlam
    apply hroom
    rw [mem_ball] at hlam ⊢
    have h1 := harg_dist lam
    rw [harg1] at h1
    have hlam1 : ‖lam - 1‖ ≤ ‖lam‖ + 1 := by
      calc ‖lam - 1‖ ≤ ‖lam‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = ‖lam‖ + 1 := by rw [norm_one]
    rw [dist_zero_right] at hlam
    have hq' := mem_ball.mp hq
    calc dist (arg lam) c ≤ dist (arg lam) (complexify (Fin.append (Fin.append ord X)
          (fun _ : Fin 1 => (0 : ℝ)))) + dist _ c := dist_triangle _ _ _
      _ < (‖lam‖ + 1) * ‖X‖ + ρ := by
          apply add_lt_add_of_le_of_lt _ hq'
          exact h1.trans (mul_le_mul_of_nonneg_right hlam1 (norm_nonneg _))
      _ ≤ (R + 1) * ‖X‖ + ρ :=
          add_le_add (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) le_rfl
      _ = ρ / 2 + ‖X‖ + ρ := by rw [hR]; field_simp
      _ < 2 * ρ := by linarith
  have hanalytic : ∀ lam : ℂ, AnalyticAt ℂ arg lam := by
    intro lam
    refine AnalyticAt.pi fun idx => ?_
    refine Fin.addCases (fun m => ?_) (fun m => ?_) idx
    · refine Fin.addCases (fun m => ?_) (fun m => ?_) m
      · simp only [harg, Fin.append_left]; exact analyticAt_const
      · simp only [harg, Fin.append_left, Fin.append_right, Pi.smul_apply, smul_eq_mul]
        exact analyticAt_id.mul analyticAt_const
    · simp only [harg, Fin.append_right]; exact analyticAt_const
  set ψ : ℂ → ℂ := fun lam => F.value (arg lam) with hψ
  have hdiff : DifferentiableOn ℂ ψ (ball (0 : ℂ) R) := fun lam hlam =>
    (AnalyticAt.comp (g := F.value) (f := arg) (F.analytic _ (hroom' lam hlam))
      (hanalytic lam)).differentiableAt.differentiableWithinAt
  have hmaps : MapsTo ψ (ball (0 : ℂ) R) (closedBall (ψ 0) (2 * F.bound)) := by
    intro lam hlam
    rw [mem_closedBall, dist_eq_norm]
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self (by linarith)
    calc ‖ψ lam - ψ 0‖ ≤ ‖ψ lam‖ + ‖ψ 0‖ := norm_sub_le _ _
      _ ≤ F.bound + F.bound := add_le_add (F.bounded _ (hroom' lam hlam))
          (F.bounded _ (hroom' 0 h0))
      _ = 2 * F.bound := by ring
  have h1mem : (1 : ℂ) ∈ ball (0 : ℂ) R := by
    rw [mem_ball, dist_zero_right, norm_one]; exact hR1
  have hS := Complex.dist_le_div_mul_dist_of_mapsTo_ball hdiff hmaps h1mem
  rw [dist_zero_right, norm_one, mul_one, dist_eq_norm] at hS
  have hre : ∀ v : Space (k + r + 1), F.realValue v = (F.value (complexify v)).re := fun _ => rfl
  have harg0 : arg 0 = complexify (Fin.append (Fin.append ord (0 : Space r))
      (fun _ : Fin 1 => (0 : ℝ))) := by
    funext idx
    refine Fin.addCases (fun m => ?_) (fun m => ?_) idx
    · refine Fin.addCases (fun m => ?_) (fun m => ?_) m
      · simp [harg, complexify]
      · simp [harg, complexify]
    · simp [harg, complexify]
  rw [hre, hre, ← harg1, ← harg0, ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans (hS.trans (le_of_eq ?_))
  rw [hR]
  field_simp
  ring

#print axioms factor_lipschitz_zero

end Hilbert16.TerminalAnnuli
