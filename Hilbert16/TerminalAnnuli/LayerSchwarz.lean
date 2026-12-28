import Mathlib.Analysis.Complex.Schwarz
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.MixedField
/-!
# Schwarz bound for layer fields

The layer field vanishes when both layer blocks vanish. Scaling both blocks
by `λ` and applying the one-variable Schwarz lemma on a disk sized by the
layer amplitude gives a bound linear in that amplitude.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Filter

/-- Schwarz bound: the layer field is controlled by the layer amplitude. -/
theorem layerSchwarz_bound (S : LayerSpec) (t : ℝ)
    (ht : t ∈ Ioo (-S.base.stateSlack) (1 + S.base.stateSlack))
    (E : Space S.left.count) (H : Space S.right.count) (z : ℝ)
    (η : Space S.ordinaryDimension)
    (hE : ‖E‖ < S.profileRadius / 2) (hH : ‖H‖ < S.profileRadius / 2)
    (hz : |z - S.base.stateCenter| < S.base.stateBound)
    (hη : ‖η - S.base.parameterCenter‖ < S.base.parameterRadius) :
    |S.field.realValue (Fin.append (Fin.append (Fin.append (Fin.append (fun _ : Fin 1 => t) E) H)
      (fun _ : Fin 1 => z)) η)| ≤ (2 * S.field.bound / S.profileRadius) * (‖E‖ ⊔ ‖H‖) := by
  have hρ : 0 < S.profileRadius := S.profileRadius_positive
  have hB : 0 ≤ S.field.bound := S.field.bound_positive.le
  set s : ℝ := ‖E‖ ⊔ ‖H‖ with hs
  have hsnn : 0 ≤ s := le_trans (norm_nonneg _) (le_max_left _ _)
  have hs2 : s < S.profileRadius / 2 := max_lt hE hH
  have htC := time_near_interval S.base.stateSlack_positive ht
  have hzC : ‖((z : ℝ) : ℂ) - ((S.base.stateCenter : ℝ) : ℂ)‖ < S.base.stateBound := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hz
  have hηC : ‖complexify η - complexify S.base.parameterCenter‖ < S.base.parameterRadius := by
    have heq : complexify η - complexify S.base.parameterCenter =
        complexify (η - S.base.parameterCenter) := by
      funext j; simp [complexify, Complex.ofReal_sub]
    rw [heq, norm_complexify]; exact hη
  set ARGS : ℂ → ComplexSpace (1 + S.left.count + S.right.count + 1 + S.ordinaryDimension) :=
    fun lam => Fin.append (Fin.append (Fin.append (Fin.append (fun _ : Fin 1 => ((t : ℝ) : ℂ))
      (lam • complexify E)) (lam • complexify H)) (fun _ : Fin 1 => ((z : ℝ) : ℂ)))
      (complexify η) with hARGS
  set ψ : ℂ → ℂ := fun lam => S.field.value (ARGS lam) with hψ
  have hψ0 : ψ 0 = 0 := by
    have := S.zero_layers ((t : ℝ) : ℂ) ((z : ℝ) : ℂ) (complexify η)
    simpa [hψ, hARGS] using this
  have hARGS1 : ARGS 1 = complexify (Fin.append (Fin.append (Fin.append
      (Fin.append (fun _ : Fin 1 => t) E) H) (fun _ : Fin 1 => z)) η) := by
    simp only [hARGS, one_smul, complexify_append]
    rfl
  have hval1 : S.field.realValue (Fin.append (Fin.append (Fin.append (Fin.append
      (fun _ : Fin 1 => t) E) H) (fun _ : Fin 1 => z)) η) = (ψ 1).re := by
    simp only [hψ]; rw [hARGS1]; rfl
  rw [hval1]
  have hre : |(ψ 1).re| ≤ ‖ψ 1‖ := Complex.abs_re_le_norm _
  by_cases hs0 : s = 0
  · have hE0 : E = 0 := norm_eq_zero.mp (le_antisymm (hs0 ▸ le_max_left _ _) (norm_nonneg _))
    have hH0 : H = 0 := norm_eq_zero.mp (le_antisymm (hs0 ▸ le_max_right _ _) (norm_nonneg _))
    have hc0 : ∀ n, complexify (0 : Space n) = 0 := fun n => by funext; simp [complexify]
    have h1 : ψ 1 = ψ 0 := by
      simp only [hψ, hARGS, hE0, hH0, hc0, smul_zero]
    rw [h1, hψ0, hs0]
    simp
  have hspos : 0 < s := lt_of_le_of_ne hsnn (Ne.symm hs0)
  set R : ℝ := S.profileRadius / (2 * s) with hR
  have h2s : (0 : ℝ) < 2 * s := by linarith
  have hR1 : 1 < R := by rw [hR, lt_div_iff₀ h2s]; linarith
  have hRs : R * s = S.profileRadius / 2 := by rw [hR]; field_simp
  have hroom : ∀ lam ∈ Metric.ball (0 : ℂ) R, ARGS lam ∈ S.field.domain := by
    intro lam hlam
    rw [Metric.mem_ball, dist_zero_right] at hlam
    have hls : ‖lam‖ * s < S.profileRadius / 2 := by
      have := mul_lt_mul_of_pos_right hlam hspos; rwa [hRs] at this
    refine S.larger_room _ _ _ _ _ htC ?_ ?_ hzC hηC
    · rw [norm_smul, norm_complexify]
      have := mul_le_mul_of_nonneg_left (le_max_left ‖E‖ ‖H‖) (norm_nonneg lam)
      linarith
    · rw [norm_smul, norm_complexify]
      have := mul_le_mul_of_nonneg_left (le_max_right ‖E‖ ‖H‖) (norm_nonneg lam)
      linarith
  have hARGSan : ∀ lam : ℂ, AnalyticAt ℂ ARGS lam := by
    intro lam
    refine AnalyticAt.pi fun i => ?_
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
      · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
        · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
          · simp only [hARGS, Fin.append_left]; exact analyticAt_const
          · simp only [hARGS, Fin.append_left, Fin.append_right, Pi.smul_apply, smul_eq_mul]
            exact analyticAt_id.mul analyticAt_const
        · simp only [hARGS, Fin.append_left, Fin.append_right, Pi.smul_apply, smul_eq_mul]
          exact analyticAt_id.mul analyticAt_const
      · simp only [hARGS, Fin.append_left, Fin.append_right]; exact analyticAt_const
    · simp only [hARGS, Fin.append_right]; exact analyticAt_const
  have hdiff : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) R) := fun lam hlam =>
    ((S.field.analytic _ (hroom lam hlam)).comp (hARGSan lam)).differentiableAt.differentiableWithinAt
  have hmaps : Set.MapsTo ψ (Metric.ball (0 : ℂ) R) (Metric.closedBall (ψ 0) S.field.bound) := by
    intro lam hlam
    rw [Metric.mem_closedBall, hψ0, dist_zero_right]
    exact S.field.bounded _ (hroom lam hlam)
  have h1mem : (1 : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right, norm_one]; exact hR1
  have hSch := Complex.dist_le_div_mul_dist_of_mapsTo_ball hdiff hmaps h1mem
  rw [hψ0, dist_zero_right, dist_zero_right, norm_one, mul_one] at hSch
  have hReq : S.field.bound / R = (2 * S.field.bound / S.profileRadius) * s := by
    rw [hR]; field_simp
  exact hre.trans (hReq ▸ hSch)

#print axioms layerSchwarz_bound

end Hilbert16.TerminalAnnuli
