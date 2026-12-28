import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.FastProfiles
/-! # A linear fast-profile bound for the original additive field

The holomorphic field vanishes when both fast profiles vanish. Schwarz's
inequality on the same independent analytic room supplies the linear bound.
Source: 10-terminal.tex:973–1004.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Metric Hilbert16.Blueprint
open scoped Topology

private theorem fast_norm_complexify {n : ℕ} (x : Space n) : ‖complexify x‖ = ‖x‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
    intro j
    simpa only [complexify, Complex.norm_real, Real.norm_eq_abs] using norm_le_pi_norm x j
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (complexify x))).mpr
    intro j
    simpa only [complexify, Complex.norm_real, Real.norm_eq_abs] using
      norm_le_pi_norm (complexify x) j

private theorem fast_complexify_append {m n : ℕ} (A : Space m) (B : Space n) :
    complexify (Fin.append A B) = Fin.append (complexify A) (complexify B) := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [complexify]

/-- Vanishing of the fast-free field gives a linear bound in the fast profiles.
Source: 10-terminal.tex:973–1004. -/
theorem fast_field_value_le (S : AdditiveBSpec) (X : Space S.slow.count) (E : Space S.left.count)
    (H : Space S.right.count) (z : ℝ) (η : Space S.ordinaryDimension)
    (hX : ‖X‖ < S.profileRadius) (hE : ‖E‖ < S.profileRadius / 2)
    (hH : ‖H‖ < S.profileRadius / 2) (hz : |z - S.stateCenter| < S.stateRadius)
    (hη : ‖η - S.parameterCenter‖ < S.parameterRadius) :
    |S.field.realValue (Fin.append (Fin.append (Fin.append (Fin.append X E) H)
        (fun _ : Fin 1 => z)) η)| ≤
      (2 * S.field.bound / S.profileRadius) * (‖E‖ ⊔ ‖H‖) := by
  have hρ : 0 < S.profileRadius := S.profileRadius_positive
  set s : ℝ := ‖E‖ ⊔ ‖H‖ with hs
  have hsnn : 0 ≤ s := le_trans (norm_nonneg _) (le_max_left _ _)
  have hs2 : s < S.profileRadius / 2 := max_lt hE hH
  have hzC : ‖((z : ℝ) : ℂ) - ((S.stateCenter : ℝ) : ℂ)‖ < S.stateRadius := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hz
  have hηC : ‖complexify η - complexify S.parameterCenter‖ < S.parameterRadius := by
    have heq : complexify η - complexify S.parameterCenter =
        complexify (η - S.parameterCenter) := by
      funext j
      simp [complexify, Complex.ofReal_sub]
    rw [heq, fast_norm_complexify]
    exact hη
  have hXc : ‖complexify X‖ < S.profileRadius := by rw [fast_norm_complexify]; exact hX
  set ARGS : ℂ → ComplexSpace (S.slow.count + S.left.count + S.right.count + 1 +
      S.ordinaryDimension) :=
    fun lam => Fin.append (Fin.append (Fin.append (Fin.append (complexify X) (lam • complexify E))
      (lam • complexify H)) (fun _ : Fin 1 => ((z : ℝ) : ℂ))) (complexify η) with hARGS
  set ψ : ℂ → ℂ := fun lam => S.field.value (ARGS lam) with hψ
  have hψ0 : ψ 0 = 0 := by
    have hzero := S.zero_fast (complexify X) ((z : ℝ) : ℂ) (complexify η) hXc hzC hηC
    simpa [hψ, hARGS, zero_smul] using hzero
  have hARGS1 : ARGS 1 = complexify (Fin.append (Fin.append (Fin.append (Fin.append X E) H)
      (fun _ : Fin 1 => z)) η) := by
    simp only [hARGS, one_smul, fast_complexify_append]
    rfl
  have hval1 : S.field.realValue (Fin.append (Fin.append (Fin.append (Fin.append X E) H)
      (fun _ : Fin 1 => z)) η) = (ψ 1).re := by
    simp only [hψ]
    rw [hARGS1]
    rfl
  rw [hval1]
  have hre : |(ψ 1).re| ≤ ‖ψ 1‖ := Complex.abs_re_le_norm _
  by_cases hs0 : s = 0
  · have hE0 : E = 0 :=
      norm_eq_zero.mp (le_antisymm (hs0 ▸ le_max_left _ _) (norm_nonneg _))
    have hH0 : H = 0 :=
      norm_eq_zero.mp (le_antisymm (hs0 ▸ le_max_right _ _) (norm_nonneg _))
    have hc0 : ∀ n, complexify (0 : Space n) = 0 := fun n => by
      funext
      simp [complexify]
    have h1 : ψ 1 = ψ 0 := by
      simp only [hψ, hARGS, hE0, hH0, hc0, smul_zero]
    rw [h1, hψ0, hs0]
    simp
  · have hspos : 0 < s := lt_of_le_of_ne hsnn (Ne.symm hs0)
    set R : ℝ := S.profileRadius / (2 * s) with hR
    have h2s : (0 : ℝ) < 2 * s := by linarith
    have hR1 : 1 < R := by
      rw [hR, lt_div_iff₀ h2s]
      linarith
    have hRs : R * s = S.profileRadius / 2 := by
      rw [hR]
      field_simp
    have hroom : ∀ lam ∈ ball (0 : ℂ) R, ARGS lam ∈ S.field.domain := by
      intro lam hlam
      rw [mem_ball, dist_zero_right] at hlam
      have hls : ‖lam‖ * s < S.profileRadius / 2 := by
        have := mul_lt_mul_of_pos_right hlam hspos
        rwa [hRs] at this
      refine S.larger_room _ _ _ _ _ hXc ?_ ?_ hzC hηC
      · rw [norm_smul, fast_norm_complexify]
        have := mul_le_mul_of_nonneg_left (le_max_left ‖E‖ ‖H‖) (norm_nonneg lam)
        linarith
      · rw [norm_smul, fast_norm_complexify]
        have := mul_le_mul_of_nonneg_left (le_max_right ‖E‖ ‖H‖) (norm_nonneg lam)
        linarith
    have hARGSan : ∀ lam : ℂ, AnalyticAt ℂ ARGS lam := by
      intro lam
      refine AnalyticAt.pi fun i => ?_
      refine Fin.addCases (fun k => ?_) (fun k => ?_) i
      · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
        · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
          · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
            · simp only [hARGS, Fin.append_left]
              exact analyticAt_const
            · simp only [hARGS, Fin.append_left, Fin.append_right, Pi.smul_apply, smul_eq_mul]
              exact analyticAt_id.mul analyticAt_const
          · simp only [hARGS, Fin.append_left, Fin.append_right, Pi.smul_apply, smul_eq_mul]
            exact analyticAt_id.mul analyticAt_const
        · simp only [hARGS, Fin.append_left, Fin.append_right]
          exact analyticAt_const
      · simp only [hARGS, Fin.append_right]
        exact analyticAt_const
    have hdiff : DifferentiableOn ℂ ψ (ball (0 : ℂ) R) := fun lam hlam =>
      ((S.field.analytic _ (hroom lam hlam)).comp
        (hARGSan lam)).differentiableAt.differentiableWithinAt
    have hmaps : MapsTo ψ (ball (0 : ℂ) R) (closedBall (ψ 0) S.field.bound) := by
      intro lam hlam
      rw [mem_closedBall, hψ0, dist_zero_right]
      exact S.field.bounded _ (hroom lam hlam)
    have h1mem : (1 : ℂ) ∈ ball (0 : ℂ) R := by
      rw [mem_ball, dist_zero_right, norm_one]
      exact hR1
    have hSch := Complex.dist_le_div_mul_dist_of_mapsTo_ball hdiff hmaps h1mem
    rw [hψ0, dist_zero_right, dist_zero_right, norm_one, mul_one] at hSch
    have hReq : S.field.bound / R = (2 * S.field.bound / S.profileRadius) * s := by
      rw [hR]
      field_simp
    exact hre.trans (hReq ▸ hSch)

end Hilbert16.RawPackets.AdditiveBActionNormalization
