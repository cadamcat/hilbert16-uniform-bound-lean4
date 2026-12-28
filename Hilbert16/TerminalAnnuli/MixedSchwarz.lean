import Mathlib.Analysis.Complex.Schwarz
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.MixedField
/-!
# Schwarz bound for undamped mixed fields

The bounded factor vanishes when all fast profiles vanish
(`MixedSpec.fast_vanishing`). Scaling the fast coordinates by `λ` and
applying the one-variable Schwarz lemma on a disk sized by the fast
amplitude gives a bound linear in the fast amplitude — with the slope that
makes the profile integral small uniformly in the length.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- Fast-subspace mask: slow coordinates zeroed out. -/
def fastMask (R : MixedRateList) (v : Space R.count) : Space R.count :=
  fun j => if j ∈ R.fast then v j else 0

theorem fastMask_norm_le (R : MixedRateList) (v : Space R.count) :
    ‖fastMask R v‖ ≤ ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro j
  by_cases hj : j ∈ R.fast
  · simp only [fastMask, hj, if_true]
    exact norm_le_pi_norm _ _
  · simp only [fastMask, hj, if_false, norm_zero]
    exact norm_nonneg _

theorem fastMask_coord_le (R : MixedRateList) (v : Space R.count)
    (j : Fin R.count) (hj : j ∈ R.fast) : ‖v j‖ ≤ ‖fastMask R v‖ := by
  have heq : v j = fastMask R v j := by
    simp [fastMask, hj]
  rw [heq]
  exact norm_le_pi_norm _ _

theorem fastMask_eq_zero (R : MixedRateList) (v : Space R.count)
    (h : ‖fastMask R v‖ = 0) (j : Fin R.count) (hj : j ∈ R.fast) : v j = 0 := by
  have h0 : fastMask R v = 0 := norm_eq_zero.mp h
  have hc := congrFun h0 j
  simpa [fastMask, hj] using hc

/-- Schwarz bound: the factor is controlled by the fast amplitude. -/
theorem mixedSchwarz_bound (S : MixedSpec)
    (E : Space S.left.count) (H : Space S.right.count) (z : ℝ)
    (η : Space S.ordinaryDimension)
    (A : ℝ) (hA : 0 < A) (hA2 : A < S.profileRadius / 2)
    (hE : ‖E‖ ≤ A) (hH : ‖H‖ ≤ A)
    (hz : |z - S.stateCenter| < S.stateRadius)
    (hη : ‖η - S.parameterCenter‖ < S.parameterRadius) :
    |S.field.realValue (Fin.append (Fin.append (Fin.append E H) (fun _ : Fin 1 => z)) η)|
      ≤ (2 * S.field.bound / S.profileRadius) *
        (‖fastMask S.left E‖ ⊔ ‖fastMask S.right H‖) := by
  have hρ : 0 < S.profileRadius := S.profileRadius_positive
  have hρne : S.profileRadius ≠ 0 := hρ.ne'
  have hB : 0 ≤ S.field.bound := S.field.bound_positive.le
  have hAρ : A < S.profileRadius := by linarith [hA2, hρ]
  set s : ℝ := ‖fastMask S.left E‖ ⊔ ‖fastMask S.right H‖ with hs
  have hsnn : 0 ≤ s :=
    le_trans (norm_nonneg _) (le_max_left _ _)
  have hsA : s ≤ A := by
    apply sup_le
    · exact (fastMask_norm_le _ _).trans hE
    · exact (fastMask_norm_le _ _).trans hH
  have hzC : ‖(((z : ℝ) : ℂ) - ((S.stateCenter : ℝ) : ℂ))‖ < S.stateRadius := by
    have h1 : (((z : ℝ) : ℂ) - ((S.stateCenter : ℝ) : ℂ)) =
        (((z - S.stateCenter : ℝ)) : ℂ) := by
      simp [Complex.ofReal_sub]
    rw [h1, Complex.norm_real, Real.norm_eq_abs]
    exact hz
  have hηC : ‖complexify η - complexify S.parameterCenter‖ < S.parameterRadius := by
    have heq : complexify η - complexify S.parameterCenter =
        complexify (η - S.parameterCenter) := by
      funext j
      simp [complexify, Pi.sub_apply, Complex.ofReal_sub]
    rw [heq, norm_complexify]
    exact hη
  by_cases hs0 : s = 0
  · -- vanishing case: every fast coordinate is zero
    have hsL : ‖fastMask S.left E‖ = 0 := by
      have h1 : ‖fastMask S.left E‖ ≤ s := le_max_left _ _
      rw [hs0] at h1
      exact le_antisymm h1 (norm_nonneg _)
    have hsR : ‖fastMask S.right H‖ = 0 := by
      have h1 : ‖fastMask S.right H‖ ≤ s := le_max_right _ _
      rw [hs0] at h1
      exact le_antisymm h1 (norm_nonneg _)
    have hfastL : ∀ j ∈ S.left.fast, (complexify E) j = 0 := by
      intro j hj
      show (((E j : ℝ)) : ℂ) = 0
      rw [fastMask_eq_zero S.left E hsL j hj]
      simp
    have hfastR : ∀ j ∈ S.right.fast, (complexify H) j = 0 := by
      intro j hj
      show (((H j : ℝ)) : ℂ) = 0
      rw [fastMask_eq_zero S.right H hsR j hj]
      simp
    have nLc : ‖complexify E‖ < S.profileRadius := by
      rw [norm_complexify]
      exact lt_of_le_of_lt hE hAρ
    have nRc : ‖complexify H‖ < S.profileRadius := by
      rw [norm_complexify]
      exact lt_of_le_of_lt hH hAρ
    have hval : S.field.value (Fin.append (Fin.append (Fin.append
        (complexify E) (complexify H)) (fun _ : Fin 1 => ((z : ℝ) : ℂ)))
        (complexify η)) = 0 :=
      S.fast_vanishing _ _ _ _ nLc nRc hzC hηC hfastL hfastR
    have hEq : complexify (Fin.append (Fin.append (Fin.append E H) (fun _ : Fin 1 => z)) η)
        = Fin.append (Fin.append (Fin.append
          (complexify E) (complexify H)) (fun _ : Fin 1 => ((z : ℝ) : ℂ)))
          (complexify η) := by
      funext i
      refine Fin.addCases (fun k => ?_) (fun k => ?_) i
      · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
        · refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;>
            simp only [complexify, Fin.append_left, Fin.append_right]
        · simp only [complexify, Fin.append_left, Fin.append_right, Fin.append_right]
      · simp only [complexify, Fin.append_right, Fin.append_right, Fin.append_right]
    have hzero : S.field.realValue (Fin.append (Fin.append (Fin.append E H)
        (fun _ : Fin 1 => z)) η) = 0 := by
      have e : S.field.realValue (Fin.append (Fin.append (Fin.append E H)
          (fun _ : Fin 1 => z)) η) =
          (S.field.value (complexify (Fin.append (Fin.append (Fin.append E H)
            (fun _ : Fin 1 => z)) η))).re := rfl
      rw [e, hEq, hval, Complex.zero_re]
    rw [hzero, hs0]
    simp
  · -- ray case: scale fast coordinates by λ on a disk of radius ρ/(2s)
    have hspos : 0 < s := lt_of_le_of_ne hsnn (Ne.symm hs0)
    have hsne : s ≠ 0 := hspos.ne'
    have hsA2 : s < S.profileRadius / 2 := lt_of_le_of_lt hsA hA2
    set R : ℝ := S.profileRadius / (2 * s) with hR
    have h2s : (0 : ℝ) < 2 * s := by linarith [hspos]
    have hR1 : 1 < R := by
      rw [hR, lt_div_iff₀ h2s]
      linarith [hsA2]
    have hRs : R * s = S.profileRadius / 2 := by
      rw [hR]
      field_simp
    have hEj : ∀ j ∈ S.left.fast, ‖(((E j : ℝ)) : ℂ)‖ ≤ s := by
      intro j hj
      have h1 : ‖E j‖ ≤ s :=
        (fastMask_coord_le S.left E j hj).trans (le_max_left _ _)
      rw [Complex.norm_real]
      simpa [Real.norm_eq_abs] using h1
    have hHj : ∀ j ∈ S.right.fast, ‖(((H j : ℝ)) : ℂ)‖ ≤ s := by
      intro j hj
      have h1 : ‖H j‖ ≤ s :=
        (fastMask_coord_le S.right H j hj).trans (le_max_right _ _)
      rw [Complex.norm_real]
      simpa [Real.norm_eq_abs] using h1
    -- the ray, fast coordinates scaled
    set EL : ℂ → ComplexSpace S.left.count := fun lam j =>
      if j ∈ S.left.fast then lam * ((E j : ℝ) : ℂ) else ((E j : ℝ) : ℂ) with hEL
    set HR : ℂ → ComplexSpace S.right.count := fun lam j =>
      if j ∈ S.right.fast then lam * ((H j : ℝ) : ℂ) else ((H j : ℝ) : ℂ) with hHR
    set ARGS : ℂ → ComplexSpace
        (S.left.count + S.right.count + 1 + S.ordinaryDimension) := fun lam =>
      Fin.append (Fin.append (Fin.append (EL lam) (HR lam))
        (fun _ : Fin 1 => ((z : ℝ) : ℂ))) (complexify η) with hARGS_eq
    set ψ : ℂ → ℂ := fun lam => S.field.value (ARGS lam) with hψ_eq
    -- the ray stays in the analytic room on the disk
    have hroom : ∀ lam ∈ Metric.ball (0 : ℂ) R, ARGS lam ∈ S.field.domain := by
      intro lam hlam
      rw [Metric.mem_ball, dist_zero_right] at hlam
      apply S.larger_room
      · apply (pi_norm_lt_iff hρ).mpr
        intro j
        by_cases hj : j ∈ S.left.fast
        · have e1 : EL lam j = lam * ((E j : ℝ) : ℂ) := by simp [hEL, hj]
          rw [e1]
          have h2 : ‖lam * ((E j : ℝ) : ℂ)‖ ≤ ‖lam‖ * s := by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hEj j hj) (norm_nonneg _)
          have h3 : ‖lam‖ * s < S.profileRadius / 2 := by
            have hlt : ‖lam‖ * s < R * s :=
              mul_lt_mul_of_pos_right hlam hspos
            rwa [hRs] at hlt
          linarith [h2, h3, hρ]
        · have e1 : EL lam j = ((E j : ℝ) : ℂ) := by simp [hEL, hj]
          rw [e1, Complex.norm_real, Real.norm_eq_abs]
          have h1 : |E j| ≤ A := by
            have h2 := (norm_le_pi_norm E j).trans hE
            simpa [Real.norm_eq_abs] using h2
          linarith [h1, hA2, hρ]
      · apply (pi_norm_lt_iff hρ).mpr
        intro j
        by_cases hj : j ∈ S.right.fast
        · have e1 : HR lam j = lam * ((H j : ℝ) : ℂ) := by simp [hHR, hj]
          rw [e1]
          have h2 : ‖lam * ((H j : ℝ) : ℂ)‖ ≤ ‖lam‖ * s := by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hHj j hj) (norm_nonneg _)
          have h3 : ‖lam‖ * s < S.profileRadius / 2 := by
            have hlt : ‖lam‖ * s < R * s :=
              mul_lt_mul_of_pos_right hlam hspos
            rwa [hRs] at hlt
          linarith [h2, h3, hρ]
        · have e1 : HR lam j = ((H j : ℝ) : ℂ) := by simp [hHR, hj]
          rw [e1, Complex.norm_real, Real.norm_eq_abs]
          have h1 : |H j| ≤ A := by
            have h2 := (norm_le_pi_norm H j).trans hH
            simpa [Real.norm_eq_abs] using h2
          linarith [h1, hA2, hρ]
      · exact hzC
      · exact hηC
    -- the ray map is analytic on the disk
    have hARGS : ∀ lam : ℂ, AnalyticAt ℂ ARGS lam := by
      intro lam
      refine AnalyticAt.pi fun i => ?_
      refine Fin.addCases (fun k => ?_) (fun k => ?_) i
      · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
        · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
          · simp only [hARGS_eq, Fin.append_left]
            by_cases hk : k ∈ S.left.fast
            · simp only [hEL, hk, if_true]
              exact (analyticAt_id.mul analyticAt_const)
            · simp only [hEL, hk, if_false]
              exact analyticAt_const
          · simp only [hARGS_eq, Fin.append_left, Fin.append_right]
            by_cases hk : k ∈ S.right.fast
            · simp only [hHR, hk, if_true]
              exact (analyticAt_id.mul analyticAt_const)
            · simp only [hHR, hk, if_false]
              exact analyticAt_const
        · simp only [hARGS_eq, Fin.append_left, Fin.append_right, Fin.append_right]
          exact analyticAt_const
      · simp only [hARGS_eq, Fin.append_right, Fin.append_right, Fin.append_right]
        exact analyticAt_const
    have hψ : AnalyticOnNhd ℂ ψ (Metric.ball (0 : ℂ) R) := by
      intro lam hlam
      exact ((S.field.analytic _ (hroom lam hlam)).comp (hARGS lam))
    have hdiff : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) R) :=
      hψ.differentiableOn
    -- vanishing at the origin
    have hψ0 : ψ 0 = 0 := by
      have zL : ∀ j ∈ S.left.fast, EL 0 j = 0 := by
        intro j hj
        simp [hEL, hj]
      have zR : ∀ j ∈ S.right.fast, HR 0 j = 0 := by
        intro j hj
        simp [hHR, hj]
      have hEρ' : ∀ j, ‖(E j : ℝ)‖ < S.profileRadius := fun j =>
        lt_of_le_of_lt (norm_le_pi_norm _ _)
          (lt_of_le_of_lt hE (by linarith [hA2, hρ]))
      have hHρ' : ∀ j, ‖(H j : ℝ)‖ < S.profileRadius := fun j =>
        lt_of_le_of_lt (norm_le_pi_norm _ _)
          (lt_of_le_of_lt hH (by linarith [hA2, hρ]))
      have nL0 : ‖EL 0‖ < S.profileRadius := by
        apply (pi_norm_lt_iff hρ).mpr
        intro j
        by_cases hj : j ∈ S.left.fast
        · rw [zL j hj]
          simpa using hρ
        · have e1 : EL 0 j = ((E j : ℝ) : ℂ) := by simp [hEL, hj]
          rw [e1, Complex.norm_real]
          exact hEρ' j
      have nR0 : ‖HR 0‖ < S.profileRadius := by
        apply (pi_norm_lt_iff hρ).mpr
        intro j
        by_cases hj : j ∈ S.right.fast
        · rw [zR j hj]
          simpa using hρ
        · have e1 : HR 0 j = ((H j : ℝ) : ℂ) := by simp [hHR, hj]
          rw [e1, Complex.norm_real]
          exact hHρ' j
      have hval0 := S.fast_vanishing (EL 0) (HR 0) ((z : ℝ) : ℂ) (complexify η)
        nL0 nR0 hzC hηC zL zR
      show S.field.value (ARGS 0) = 0
      exact hval0
    -- Schwarz on the disk
    have hmaps : Set.MapsTo ψ (Metric.ball (0 : ℂ) R)
        (Metric.closedBall (ψ 0) S.field.bound) := by
      intro lam hlam
      rw [Metric.mem_closedBall, hψ0, dist_zero_right]
      exact S.field.bounded _ (hroom lam hlam)
    have h1mem : (1 : ℂ) ∈ Metric.ball (0 : ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right, norm_one]
      exact hR1
    have hSch := Complex.dist_le_div_mul_dist_of_mapsTo_ball hdiff hmaps h1mem
    rw [hψ0, dist_zero_right, dist_zero_right, norm_one, mul_one] at hSch
    -- conclude at λ = 1
    have eEL1 : EL 1 = complexify E := by
      funext j
      by_cases hk : j ∈ S.left.fast
      · simp only [hEL, hk, ite_true, one_mul, complexify]
      · simp only [hEL, hk, ite_false, complexify]
    have eHR1 : HR 1 = complexify H := by
      funext j
      by_cases hj : j ∈ S.right.fast
      · simp only [hHR, hj, ite_true, one_mul, complexify]
      · simp only [hHR, hj, ite_false, complexify]
    have hz1 : (fun _ : Fin 1 => ((z : ℝ) : ℂ)) = complexify (fun _ : Fin 1 => z) := rfl
    have hARGS1 : ARGS 1 = complexify (Fin.append (Fin.append (Fin.append E H)
        (fun _ : Fin 1 => z)) η) := by
      simp only [hARGS_eq]
      rw [eEL1, eHR1, hz1, ← complexify_append, ← complexify_append,
        ← complexify_append]
    have hval1 : S.field.realValue (Fin.append (Fin.append (Fin.append E H)
        (fun _ : Fin 1 => z)) η) = (ψ 1).re := by
      rw [hψ_eq]
      simp only []
      rw [hARGS1]
      rfl
    rw [hval1]
    have hre : |(ψ 1).re| ≤ ‖ψ 1‖ := Complex.abs_re_le_norm _
    have hReq : S.field.bound / R = (2 * S.field.bound / S.profileRadius) * s := by
      rw [hR]
      field_simp
    have hfin : ‖ψ 1‖ ≤ (2 * S.field.bound / S.profileRadius) * s := by
      rw [← hReq]
      exact hSch
    exact hre.trans hfin

#print axioms mixedSchwarz_bound
