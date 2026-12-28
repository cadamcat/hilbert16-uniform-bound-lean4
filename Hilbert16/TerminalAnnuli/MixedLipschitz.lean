import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalAnnuli.MixedSchwarz
/-!
# State Lipschitz bound for undamped mixed fields

On a closed state interval strictly inside the state disk of the spec, the
real factor is Lipschitz in the state, with constant `2B/δ` where `δ` is the
distance to the edge of the disk. The proof applies the Schwarz lemma on the
disk of radius `δ` about one of the two states.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Metric

/-- Complexification of the mixed argument chain. -/
theorem complexify_mixedArgs {e h p : ℕ} (E : Space e) (H : Space h) (z : ℝ)
    (η : Space p) :
    complexify (Fin.append (Fin.append (Fin.append E H) (fun _ : Fin 1 => z)) η) =
      Fin.append (Fin.append (Fin.append (complexify E) (complexify H))
        (fun _ : Fin 1 => ((z : ℝ) : ℂ))) (complexify η) := by
  rw [complexify_append, complexify_append, complexify_append]
  rfl

/-- The real factor is Lipschitz in the state on a closed sub-interval of
the state disk, for fixed profile and parameter arguments in their rooms. -/
theorem mixedField_state_lipschitz (S : MixedSpec)
    (E : Space S.left.count) (H : Space S.right.count) (η : Space S.ordinaryDimension)
    (hE : ‖E‖ < S.profileRadius) (hH : ‖H‖ < S.profileRadius)
    (hη : ‖η - S.parameterCenter‖ < S.parameterRadius)
    (R' : ℝ) (hR' : R' < S.stateRadius) (z₁ z₂ : ℝ)
    (h₁ : |z₁ - S.stateCenter| ≤ R') (h₂ : |z₂ - S.stateCenter| ≤ R') :
    |S.field.realValue (Fin.append (Fin.append (Fin.append E H) (fun _ : Fin 1 => z₁)) η) -
      S.field.realValue (Fin.append (Fin.append (Fin.append E H) (fun _ : Fin 1 => z₂)) η)|
      ≤ (2 * S.field.bound / (S.stateRadius - R')) * |z₁ - z₂| := by
  set δ : ℝ := S.stateRadius - R' with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  have hB : 0 ≤ S.field.bound := S.field.bound_positive.le
  set ψ : ℂ → ℂ := fun w => S.field.value (Fin.append (Fin.append
    (Fin.append (complexify E) (complexify H)) (fun _ : Fin 1 => w)) (complexify η)) with hψ
  have hEc : ‖complexify E‖ < S.profileRadius := by rw [norm_complexify]; exact hE
  have hHc : ‖complexify H‖ < S.profileRadius := by rw [norm_complexify]; exact hH
  have hηc : ‖complexify η - complexify S.parameterCenter‖ < S.parameterRadius := by
    have heq : complexify η - complexify S.parameterCenter =
        complexify (η - S.parameterCenter) := by
      funext j
      simp [complexify, Pi.sub_apply, Complex.ofReal_sub]
    rw [heq, norm_complexify]
    exact hη
  have hroom : ∀ w ∈ ball ((S.stateCenter : ℝ) : ℂ) S.stateRadius,
      Fin.append (Fin.append (Fin.append (complexify E) (complexify H))
        (fun _ : Fin 1 => w)) (complexify η) ∈ S.field.domain := by
    intro w hw
    apply S.larger_room _ _ _ _ hEc hHc _ hηc
    rw [mem_ball, dist_eq_norm] at hw
    exact hw
  have hARGS : ∀ w : ℂ, AnalyticAt ℂ (fun w : ℂ => Fin.append (Fin.append
      (Fin.append (complexify E) (complexify H)) (fun _ : Fin 1 => w)) (complexify η)) w := by
    intro w
    refine AnalyticAt.pi fun i => ?_
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
      · simp only [Fin.append_left]
        exact analyticAt_const
      · simp only [Fin.append_left, Fin.append_right]
        exact analyticAt_id
    · simp only [Fin.append_right]
      exact analyticAt_const
  have hbounded : ∀ w ∈ ball ((S.stateCenter : ℝ) : ℂ) S.stateRadius,
      ‖ψ w‖ ≤ S.field.bound := fun w hw => S.field.bounded _ (hroom w hw)
  -- the disk about `z₁` lies in the state disk
  have hsub : ball ((z₁ : ℝ) : ℂ) δ ⊆ ball ((S.stateCenter : ℝ) : ℂ) S.stateRadius := by
    intro w hw
    rw [mem_ball] at hw ⊢
    have hc : dist ((z₁ : ℝ) : ℂ) ((S.stateCenter : ℝ) : ℂ) ≤ R' := by
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact h₁
    calc dist w ((S.stateCenter : ℝ) : ℂ)
        ≤ dist w ((z₁ : ℝ) : ℂ) + dist ((z₁ : ℝ) : ℂ) ((S.stateCenter : ℝ) : ℂ) :=
          dist_triangle _ _ _
      _ < δ + R' := add_lt_add_of_lt_of_le hw hc
      _ = S.stateRadius := by rw [hδ]; ring
  have hz₁mem : ((z₁ : ℝ) : ℂ) ∈ ball ((S.stateCenter : ℝ) : ℂ) S.stateRadius :=
    hsub (mem_ball_self hδpos)
  have hz₂mem : ((z₂ : ℝ) : ℂ) ∈ ball ((S.stateCenter : ℝ) : ℂ) S.stateRadius := by
    rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hreal : ∀ z : ℝ, S.field.realValue
      (Fin.append (Fin.append (Fin.append E H) (fun _ : Fin 1 => z)) η) = (ψ (z : ℂ)).re := by
    intro z
    show (S.field.value (complexify _)).re = _
    rw [complexify_mixedArgs]
  rw [hreal, hreal, ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  have hdist : ‖ψ ((z₁ : ℝ) : ℂ) - ψ ((z₂ : ℝ) : ℂ)‖ =
      dist (ψ ((z₂ : ℝ) : ℂ)) (ψ ((z₁ : ℝ) : ℂ)) := by
    rw [dist_eq_norm, ← norm_neg, neg_sub]
  have hzdist : dist ((z₂ : ℝ) : ℂ) ((z₁ : ℝ) : ℂ) = |z₁ - z₂| := by
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  rw [hdist]
  by_cases hnear : |z₁ - z₂| < δ
  · have hdiff : DifferentiableOn ℂ ψ (ball ((z₁ : ℝ) : ℂ) δ) := by
      intro w hw
      exact (AnalyticAt.comp (g := S.field.value) (f := fun w : ℂ => Fin.append (Fin.append
        (Fin.append (complexify E) (complexify H)) (fun _ : Fin 1 => w)) (complexify η))
        (S.field.analytic _ (hroom w (hsub hw))) (hARGS w)).differentiableAt.differentiableWithinAt
    have hmaps : MapsTo ψ (ball ((z₁ : ℝ) : ℂ) δ)
        (closedBall (ψ ((z₁ : ℝ) : ℂ)) (2 * S.field.bound)) := by
      intro w hw
      rw [mem_closedBall, dist_eq_norm]
      calc ‖ψ w - ψ ((z₁ : ℝ) : ℂ)‖ ≤ ‖ψ w‖ + ‖ψ ((z₁ : ℝ) : ℂ)‖ := norm_sub_le _ _
        _ ≤ S.field.bound + S.field.bound :=
            add_le_add (hbounded w (hsub hw)) (hbounded _ hz₁mem)
        _ = 2 * S.field.bound := by ring
    have hz₂ball : ((z₂ : ℝ) : ℂ) ∈ ball ((z₁ : ℝ) : ℂ) δ := by
      rw [mem_ball, hzdist]
      exact hnear
    have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball hdiff hmaps hz₂ball
    rwa [hzdist] at h
  · rw [not_lt] at hnear
    have h2B : dist (ψ ((z₂ : ℝ) : ℂ)) (ψ ((z₁ : ℝ) : ℂ)) ≤ 2 * S.field.bound := by
      rw [dist_eq_norm]
      calc ‖ψ ((z₂ : ℝ) : ℂ) - ψ ((z₁ : ℝ) : ℂ)‖ ≤
            ‖ψ ((z₂ : ℝ) : ℂ)‖ + ‖ψ ((z₁ : ℝ) : ℂ)‖ := norm_sub_le _ _
        _ ≤ S.field.bound + S.field.bound :=
            add_le_add (hbounded _ hz₂mem) (hbounded _ hz₁mem)
        _ = 2 * S.field.bound := by ring
    refine h2B.trans ?_
    have h1 : 1 ≤ |z₁ - z₂| / δ := by
      rw [le_div_iff₀ hδpos]
      linarith
    calc 2 * S.field.bound = 2 * S.field.bound * 1 := by ring
      _ ≤ 2 * S.field.bound * (|z₁ - z₂| / δ) :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = 2 * S.field.bound / δ * |z₁ - z₂| := by ring

#print axioms complexify_mixedArgs
#print axioms mixedField_state_lipschitz

end Hilbert16.TerminalAnnuli
