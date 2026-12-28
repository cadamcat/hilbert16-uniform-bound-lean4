import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.PowerAnnuli.Additive.BKernel.Pending.EndBounds
import Hilbert16.PowerAnnuli.Additive.BKernel.Pending.ProfileBounds
import Hilbert16.PowerAnnuli.PowerAdmitKernel
import Hilbert16.PowerAnnuli.PowerLayout
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.TerminalModels.AdditiveActionCoordinate
set_option autoImplicit false

noncomputable section

namespace Hilbert16.RawPackets

open Set Hilbert16.Blueprint Hilbert16.PowerAnnuli

open Hilbert16.Blueprint.Elimination Metric

private theorem source_norm_complexify {n : ℕ} (x : Space n) : ‖complexify x‖ = ‖x‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
    intro j
    simpa only [complexify, Complex.norm_real, Real.norm_eq_abs] using norm_le_pi_norm x j
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (complexify x))).mpr
    intro j
    simpa only [complexify, Complex.norm_real, Real.norm_eq_abs] using
      norm_le_pi_norm (complexify x) j

private theorem source_complexify_append {m n : ℕ} (A : Space m) (B : Space n) :
    complexify (Fin.append A B) = Fin.append (complexify A) (complexify B) := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [complexify]

private theorem source_fast_value_le (S : AdditiveBSpec) (X : Space S.slow.count)
    (E : Space S.left.count) (H : Space S.right.count) (z : ℝ) (η : Space S.ordinaryDimension)
    (hX : ‖X‖ < S.profileRadius) (hE : ‖E‖ < S.profileRadius / 2)
    (hH : ‖H‖ < S.profileRadius / 2) (hz : |z - S.stateCenter| < S.stateRadius)
    (hη : ‖η - S.parameterCenter‖ < S.parameterRadius) :
    |S.field.realValue (Fin.append (Fin.append (Fin.append (Fin.append X E) H)
        (fun _ : Fin 1 => z)) η)| ≤
      (2 * S.field.bound / S.profileRadius) * (‖E‖ ⊔ ‖H‖) := by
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
    rw [heq, source_norm_complexify]
    exact hη
  have hXc : ‖complexify X‖ < S.profileRadius := by rw [source_norm_complexify]; exact hX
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
    simp only [hARGS, one_smul, source_complexify_append]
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
      · rw [norm_smul, source_norm_complexify]
        have := mul_le_mul_of_nonneg_left (le_max_left ‖E‖ ‖H‖) (norm_nonneg lam)
        linarith
      · rw [norm_smul, source_norm_complexify]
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

private theorem source_barrier_deriv (L C t : ℝ) :
    HasDerivAt
      (fun s => 4 * C * (1 - Real.exp (-(L * s) / 4)) +
        4 * C * (Real.exp (-(L * (1 - s)) / 4) - Real.exp (-L / 4)))
      (L * C * (Real.exp (-(L * t) / 4) + Real.exp (-(L * (1 - t)) / 4))) t := by
  have hmul : HasDerivAt (fun s : ℝ => L * s) (L * (1 : ℝ)) t :=
    (hasDerivAt_id t).const_mul L
  have hneg : HasDerivAt (fun s : ℝ => -(L * s)) (-(L * (1 : ℝ))) t := hmul.neg
  have hdiv : HasDerivAt (fun s : ℝ => -(L * s) / 4) ((-(L * (1 : ℝ))) / 4) t :=
    hneg.div_const 4
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-(L * s) / 4))
      (Real.exp (-(L * t) / 4) * ((-(L * (1 : ℝ))) / 4)) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-(L * t) / 4)).comp t hdiv
  have hsub : HasDerivAt (fun s : ℝ => 1 - Real.exp (-(L * s) / 4))
      ((0 : ℝ) - Real.exp (-(L * t) / 4) * ((-(L * (1 : ℝ))) / 4)) t :=
    (hasDerivAt_const t (1 : ℝ)).sub hexp
  have hA : HasDerivAt (fun s : ℝ => 4 * C * (1 - Real.exp (-(L * s) / 4)))
      (4 * C * ((0 : ℝ) - Real.exp (-(L * t) / 4) * ((-(L * (1 : ℝ))) / 4))) t :=
    hsub.const_mul (4 * C)
  have hid : HasDerivAt (fun s : ℝ => 1 - s) ((0 : ℝ) - 1) t :=
    (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
  have hL : HasDerivAt (fun s : ℝ => L * (1 - s)) (L * ((0 : ℝ) - 1)) t :=
    hid.const_mul L
  have hN : HasDerivAt (fun s : ℝ => -(L * (1 - s))) (-(L * ((0 : ℝ) - 1))) t := hL.neg
  have hD : HasDerivAt (fun s : ℝ => -(L * (1 - s)) / 4)
      ((-(L * ((0 : ℝ) - 1))) / 4) t := hN.div_const 4
  have hE : HasDerivAt (fun s : ℝ => Real.exp (-(L * (1 - s)) / 4))
      (Real.exp (-(L * (1 - t)) / 4) * ((-(L * ((0 : ℝ) - 1))) / 4)) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-(L * (1 - t)) / 4)).comp t hD
  have hS : HasDerivAt
      (fun s : ℝ => Real.exp (-(L * (1 - s)) / 4) - Real.exp (-L / 4))
      (Real.exp (-(L * (1 - t)) / 4) * ((-(L * ((0 : ℝ) - 1))) / 4)) t :=
    hE.sub_const _
  have hB : HasDerivAt
      (fun s : ℝ => 4 * C * (Real.exp (-(L * (1 - s)) / 4) - Real.exp (-L / 4)))
      (4 * C * (Real.exp (-(L * (1 - t)) / 4) * ((-(L * ((0 : ℝ) - 1))) / 4))) t :=
    hS.const_mul (4 * C)
  convert hA.add hB using 1
  ring

private theorem source_displacement_le (b : ℝ) (y y' Ψ Ψ' : ℝ → ℝ)
    (hy : ∀ t ∈ Icc (0 : ℝ) b, HasDerivAt y (y' t) t)
    (hΨ : ∀ t ∈ Icc (0 : ℝ) b, HasDerivAt Ψ (Ψ' t) t)
    (hb : ∀ t ∈ Icc (0 : ℝ) b, |y' t| ≤ Ψ' t) :
    ∀ t ∈ Icc (0 : ℝ) b, |y t - y 0| ≤ Ψ t - Ψ 0 := by
  have hyc : ContinuousOn y (Icc 0 b) := fun t ht => (hy t ht).continuousAt.continuousWithinAt
  have hΨc : ContinuousOn Ψ (Icc 0 b) := fun t ht => (hΨ t ht).continuousAt.continuousWithinAt
  have hB : ContinuousOn (fun t => Ψ t - Ψ 0) (Icc 0 b) := hΨc.sub continuousOn_const
  have hB' : ∀ t ∈ Ico (0 : ℝ) b, HasDerivWithinAt (fun t => Ψ t - Ψ 0) (Ψ' t) (Ici t) t :=
    fun t ht => ((hΨ t (Ico_subset_Icc_self ht)).sub_const (Ψ 0)).hasDerivWithinAt
  have hup := image_le_of_deriv_right_le_deriv_boundary (f := fun t => y t - y 0)
    (f' := y') (hyc.sub continuousOn_const)
    (fun t ht => ((hy t (Ico_subset_Icc_self ht)).sub_const (y 0)).hasDerivWithinAt)
    (by simp) hB hB'
    (fun t ht => (le_abs_self _).trans (hb t (Ico_subset_Icc_self ht)))
  have hdown := image_le_of_deriv_right_le_deriv_boundary (f := fun t => -(y t - y 0))
    (f' := fun t => -y' t) (hyc.sub continuousOn_const).neg
    (fun t ht => ((hy t (Ico_subset_Icc_self ht)).sub_const (y 0)).neg.hasDerivWithinAt)
    (by simp) hB hB'
    (fun t ht => (neg_le_abs _).trans (hb t (Ico_subset_Icc_self ht)))
  intro t ht
  exact abs_le.mpr ⟨by linarith [hdown ht], hup ht⟩

private theorem source_exp_amp {S : AdditiveBSpec} (M : AddBRoom S) :
    Real.exp (addBPowerMass (additiveBRoomData S)) * M.amp ≤
      S.profileRadius / (64 * (1 + |(additiveBRoomData S).boundRatio|)) ∧
    Real.exp (addBPowerMass (additiveBRoomData S)) * M.amp ≤
      S.stateRadius / (64 * (1 + |(additiveBRoomData S).boundRatio|)) := by
  let D := additiveBRoomData S
  have hbudexp : Real.exp (addBPowerMass D) * addBBudget D =
      1 / (64 * (1 + |D.boundRatio|)) := by
    unfold addBBudget
    field_simp
  have hminP : min (min (1 : ℝ) S.profileRadius) S.stateRadius ≤ S.profileRadius :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hminS : min (min (1 : ℝ) S.profileRadius) S.stateRadius ≤ S.stateRadius :=
    min_le_right _ _
  refine ⟨?_, ?_⟩
  · calc
      Real.exp (addBPowerMass D) * M.amp ≤
          Real.exp (addBPowerMass D) *
            (addBBudget D * min (min 1 S.profileRadius) S.stateRadius) :=
        mul_le_mul_of_nonneg_left M.amp_le (Real.exp_pos _).le
      _ = (Real.exp (addBPowerMass D) * addBBudget D) *
            min (min 1 S.profileRadius) S.stateRadius := by ring
      _ = (1 / (64 * (1 + |D.boundRatio|))) *
            min (min 1 S.profileRadius) S.stateRadius := by rw [hbudexp]
      _ ≤ (1 / (64 * (1 + |D.boundRatio|))) * S.profileRadius :=
        mul_le_mul_of_nonneg_left hminP (by positivity)
      _ = S.profileRadius / (64 * (1 + |D.boundRatio|)) := by ring
  · calc
      Real.exp (addBPowerMass D) * M.amp ≤
          Real.exp (addBPowerMass D) *
            (addBBudget D * min (min 1 S.profileRadius) S.stateRadius) :=
        mul_le_mul_of_nonneg_left M.amp_le (Real.exp_pos _).le
      _ = (Real.exp (addBPowerMass D) * addBBudget D) *
            min (min 1 S.profileRadius) S.stateRadius := by ring
      _ = (1 / (64 * (1 + |D.boundRatio|))) *
            min (min 1 S.profileRadius) S.stateRadius := by rw [hbudexp]
      _ ≤ (1 / (64 * (1 + |D.boundRatio|))) * S.stateRadius :=
        mul_le_mul_of_nonneg_left hminS (by positivity)
      _ = S.stateRadius / (64 * (1 + |D.boundRatio|)) := by ring

private theorem source_eight {S : AdditiveBSpec} (M : AddBRoom S) :
    8 * ((2 * S.field.bound / S.profileRadius) *
      Real.exp (addBPowerMass (additiveBRoomData S)) * M.amp) ≤
      S.stateRadius / 4 := by
  obtain ⟨hexpP, -⟩ := source_exp_amp M
  have hρ : 0 < S.profileRadius := S.profileRadius_positive
  have hRs : 0 < S.stateRadius := S.stateRadius_positive
  have hBnd : 0 < S.field.bound := S.field.bound_positive
  let C : ℝ := (2 * S.field.bound / S.profileRadius) *
    Real.exp (addBPowerMass (additiveBRoomData S)) * M.amp
  have hratio : |(additiveBRoomData S).boundRatio| =
      S.field.bound / S.stateRadius := by
    have hnn : 0 ≤ S.field.bound / S.stateRadius :=
      div_nonneg S.field.bound_positive.le S.stateRadius_positive.le
    change |S.field.bound / S.stateRadius| = S.field.bound / S.stateRadius
    exact abs_of_nonneg hnn
  have hstep : 16 * (S.field.bound / S.profileRadius) *
      (Real.exp (addBPowerMass (additiveBRoomData S)) * M.amp) ≤
      16 * (S.field.bound / S.profileRadius) *
        (S.profileRadius / (64 * (1 + |(additiveBRoomData S).boundRatio|))) :=
    mul_le_mul_of_nonneg_left hexpP (by positivity)
  have heq1 : 8 * C = 16 * (S.field.bound / S.profileRadius) *
      (Real.exp (addBPowerMass (additiveBRoomData S)) * M.amp) := by
    dsimp [C]
    ring
  have heq2 : 16 * (S.field.bound / S.profileRadius) *
      (S.profileRadius / (64 * (1 + |(additiveBRoomData S).boundRatio|))) =
      S.field.bound / (4 * (1 + |(additiveBRoomData S).boundRatio|)) := by
    field_simp [hρ.ne']
    ring
  have hfrac : S.field.bound / (1 + S.field.bound / S.stateRadius) ≤ S.stateRadius := by
    have hdenpos : 0 < S.stateRadius + S.field.bound := by linarith [hRs, hBnd]
    have heq : S.field.bound / (1 + S.field.bound / S.stateRadius) =
        S.field.bound * S.stateRadius / (S.stateRadius + S.field.bound) := by
      field_simp [hRs.ne', hdenpos.ne']
    rw [heq, div_le_iff₀ hdenpos]
    nlinarith
  have hlast : S.field.bound / (4 * (1 + S.field.bound / S.stateRadius)) ≤
      S.stateRadius / 4 := by
    have heq : S.field.bound / (4 * (1 + S.field.bound / S.stateRadius)) =
        (S.field.bound / (1 + S.field.bound / S.stateRadius)) / 4 := by
      rw [div_div, mul_comm]
    rw [heq]
    exact div_le_div_of_nonneg_right hfrac (by norm_num)
  calc
    8 * C = 16 * (S.field.bound / S.profileRadius) *
        (Real.exp (addBPowerMass (additiveBRoomData S)) * M.amp) := heq1
    _ ≤ 16 * (S.field.bound / S.profileRadius) *
        (S.profileRadius / (64 * (1 + |(additiveBRoomData S).boundRatio|))) := hstep
    _ = S.field.bound / (4 * (1 + |(additiveBRoomData S).boundRatio|)) := heq2
    _ = S.field.bound / (4 * (1 + S.field.bound / S.stateRadius)) := by rw [hratio]
    _ ≤ S.stateRadius / 4 := hlast

private theorem source_mem_box {S : AdditiveBSpec} (M : AddBRoom S) {x : Space (bDim S)}
    (hx : x ∈ M.domain) :
    M.thr < addBInner S x ∧
      4 * addBInner S x < addBOuter S x ∧
      |addBDelta S x| < M.amp ∧
      ‖addBChi S x‖ < M.amp ∧
      ‖addBLeftAmp S x‖ < M.amp ∧
      ‖addBRightAmp S x‖ < M.amp ∧
      |addBState S x - S.stateCenter| < M.inRad ∧
      ‖addBParam S x - S.parameterCenter‖ < M.pSlack := by
  unfold AddBRoom.domain admitBox at hx
  simp only [mem_inter_iff, mem_setOf] at hx
  exact hx

private theorem source_profile_lt {S : AdditiveBSpec} (M : AddBRoom S) {x : Space (bDim S)}
    (hx : x ∈ M.domain) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖addBSlow S x t‖ < S.profileRadius / 2 ∧
      ‖addBLeft S x t‖ < S.profileRadius / 2 ∧
      ‖addBRight S x t‖ < S.profileRadius / 2 := by
  obtain ⟨hexpP, -⟩ := source_exp_amp M
  obtain ⟨-, -, -, hχ, he, hd, -, -⟩ := source_mem_box M hx
  obtain ⟨hwq, hwp, hslow, hleft, hright⟩ := M.profile_bounds hx ht
  have hmass : 0 ≤ addBPowerMass (additiveBRoomData S) := addBPowerMass_nonneg _
  have hone : (1 : ℝ) ≤ Real.exp (addBPowerMass (additiveBRoomData S)) := Real.one_le_exp hmass
  have hden : (64 : ℝ) ≤ 64 * (1 + |(additiveBRoomData S).boundRatio|) := by
    have : (1 : ℝ) ≤ 1 + |(additiveBRoomData S).boundRatio| := by
      linarith [abs_nonneg (additiveBRoomData S).boundRatio]
    nlinarith
  have hexp64 : Real.exp (addBPowerMass (additiveBRoomData S)) * M.amp ≤
      S.profileRadius / 64 := by
    calc
      Real.exp (addBPowerMass (additiveBRoomData S)) * M.amp ≤
          S.profileRadius / (64 * (1 + |(additiveBRoomData S).boundRatio|)) := hexpP
      _ ≤ S.profileRadius / 64 :=
        div_le_div_of_nonneg_left S.profileRadius_positive.le (by norm_num) hden
  have hhalf : S.profileRadius / 64 ≤ S.profileRadius / 2 := by
    nlinarith [S.profileRadius_positive]
  have h64lt : S.profileRadius / 64 < S.profileRadius / 2 := by
    nlinarith [S.profileRadius_positive]
  have hslowLt : ‖addBSlow S x t‖ < S.profileRadius / 2 := by
    have hχlt : Real.exp (addBPowerMass (additiveBRoomData S)) * ‖addBChi S x‖ <
        Real.exp (addBPowerMass (additiveBRoomData S)) * M.amp :=
      mul_lt_mul_of_pos_left hχ (Real.exp_pos _)
    exact lt_of_le_of_lt hslow (lt_of_lt_of_le hχlt (hexp64.trans hhalf))
  have hleftLt : ‖addBLeft S x t‖ < S.profileRadius / 2 := by
    have hexple : Real.exp (-(addBW S x t - addBInner S x) / 4) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by nlinarith [hwq])
    have hle : ‖addBLeft S x t‖ ≤ ‖addBLeftAmp S x‖ := by
      calc
        ‖addBLeft S x t‖ ≤ ‖addBLeftAmp S x‖ *
            Real.exp (-(addBW S x t - addBInner S x) / 4) := hleft
        _ ≤ ‖addBLeftAmp S x‖ * 1 :=
          mul_le_mul_of_nonneg_left hexple (norm_nonneg _)
        _ = ‖addBLeftAmp S x‖ := by ring
    have hampHalf : M.amp ≤ S.profileRadius / 64 := by
      calc
        M.amp = 1 * M.amp := by ring
        _ ≤ Real.exp (addBPowerMass (additiveBRoomData S)) * M.amp :=
          mul_le_mul_of_nonneg_right hone M.amp_pos.le
        _ ≤ S.profileRadius / 64 := hexp64
    exact lt_of_le_of_lt hle (lt_trans he (lt_of_le_of_lt hampHalf h64lt))
  have hrightLt : ‖addBRight S x t‖ < S.profileRadius / 2 := by
    have hexple : Real.exp (-(addBEnd S x - addBW S x t) / 4) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by nlinarith [hwp])
    have hle : ‖addBRight S x t‖ ≤
        Real.exp (addBPowerMass (additiveBRoomData S)) * ‖addBRightAmp S x‖ := by
      calc
        ‖addBRight S x t‖ ≤ Real.exp (addBPowerMass (additiveBRoomData S)) *
            ‖addBRightAmp S x‖ * Real.exp (-(addBEnd S x - addBW S x t) / 4) := hright
        _ ≤ Real.exp (addBPowerMass (additiveBRoomData S)) * ‖addBRightAmp S x‖ * 1 :=
          mul_le_mul_of_nonneg_left hexple
            (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
        _ = Real.exp (addBPowerMass (additiveBRoomData S)) * ‖addBRightAmp S x‖ := by ring
    have hlt : Real.exp (addBPowerMass (additiveBRoomData S)) * ‖addBRightAmp S x‖ <
        Real.exp (addBPowerMass (additiveBRoomData S)) * M.amp :=
      mul_lt_mul_of_pos_left hd (Real.exp_pos _)
    exact lt_of_le_of_lt hle (lt_of_lt_of_le hlt (hexp64.trans hhalf))
  exact ⟨hslowLt, hleftLt, hrightLt⟩

private theorem source_components {S : AdditiveBSpec} {K : ScalarKernel (bDim S)}
    (C : AdditiveBCertificate K S)
    (hlayout : C.layout =
      additiveLayout S.slow.count S.left.count S.right.count S.ordinaryDimension)
    (x : Space (bDim S)) :
    (C.layout x).1 = addBInner S x ∧
      (C.layout x).2.1 = addBOuter S x ∧
      (C.layout x).2.2.1 = addBDelta S x ∧
      (C.layout x).2.2.2.1 = addBChi S x ∧
      (C.layout x).2.2.2.2.1 = addBLeftAmp S x ∧
      (C.layout x).2.2.2.2.2.1 = addBRightAmp S x ∧
      (C.layout x).2.2.2.2.2.2.1 = addBState S x ∧
      (C.layout x).2.2.2.2.2.2.2 = addBParam S x := by
  rw [hlayout]
  exact ⟨additiveLayout_clock _ _ _ _ x, additiveLayout_outer _ _ _ _ x,
    additiveLayout_action _ _ _ _ x, additiveLayout_slow _ _ _ _ x,
    additiveLayout_left _ _ _ _ x, additiveLayout_right _ _ _ _ x,
    additiveLayout_state _ _ _ _ x, additiveLayout_param _ _ _ _ x⟩

private theorem source_outer_eq {S : AdditiveBSpec} (M : AddBRoom S)
    {K : ScalarKernel (bDim S)} (C : AdditiveBCertificate K S)
    (hlayout : C.layout =
      additiveLayout S.slow.count S.left.count S.right.count S.ordinaryDimension)
    (hdomain : K.domain = M.domain) {x : Space (bDim S)} (hx : x ∈ K.domain) :
    C.outerEndpoint x = addBEnd S x := by
  have hxM : x ∈ M.domain := hdomain ▸ hx
  rcases hLay : C.layout x with ⟨q, Q, δ, χ, e, d, z, η⟩
  have hcomp := source_components C hlayout x
  simp only [hLay] at hcomp
  rcases hcomp with ⟨hq, hQ, hδ, -, -, -, -, -⟩
  have hep := C.endpoint x hx
  simp only [hLay] at hep
  obtain ⟨-, hq1, hδsmall, hqp, hAend, -, -, -⟩ := M.end_bounds hxM
  have hqpos : 0 < q := by
    rw [hq]
    linarith [hq1]
  have hδabs : |δ| < 1 / 32 := by
    rw [← hδ] at hδsmall
    exact hδsmall
  have hgamma : |δ * q| ≤ q / 2 := by
    have hδle : |δ| ≤ (1 : ℝ) / 32 := hδabs.le
    rw [abs_mul, abs_of_pos hqpos]
    have h1 : |δ| * q ≤ (1 / 32) * q := mul_le_mul_of_nonneg_right hδle hqpos.le
    have h2 : (1 / 32) * q ≤ q / 2 := by nlinarith
    exact h1.trans h2
  have hmono : StrictMonoOn (action q δ) (Ici q) := by
    change StrictMonoOn (Hilbert16.TerminalModels.additiveAction q (δ * q)) (Ici q)
    exact Hilbert16.TerminalModels.strictMonoOn_additiveAction q (δ * q) hqpos hgamma
  have hp1 : q < C.outerEndpoint x := hep.1
  have hA1 : action q δ (C.outerEndpoint x) = Q := hep.2
  have hp2 : q < addBEnd S x := by simpa [hq] using hqp
  have hA2 : action q δ (addBEnd S x) = Q := by simpa [hq, hδ, hQ] using hAend
  by_cases heq : C.outerEndpoint x = addBEnd S x
  · exact heq
  · rcases lt_or_gt_of_ne heq with hlt | hgt
    · have hcontr := hmono (le_of_lt hp1) (le_of_lt hp2) hlt
      rw [hA1, hA2] at hcontr
      exact absurd hcontr (lt_irrefl _)
    · have hcontr := hmono (le_of_lt hp2) (le_of_lt hp1) hgt
      rw [hA1, hA2] at hcontr
      exact absurd hcontr (lt_irrefl _)

private theorem source_formula_le {S : AdditiveBSpec} (M : AddBRoom S) {x : Space (bDim S)}
    (hx : x ∈ M.domain) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {z : ℝ}
    (hz : |z - S.stateCenter| < S.stateRadius) :
    |addBFormula S x t z| ≤
      (addBEnd S x - addBInner S x) *
        ((2 * S.field.bound / S.profileRadius) *
          (Real.exp (addBPowerMass (additiveBRoomData S)) * M.amp) *
          (Real.exp (-((addBEnd S x - addBInner S x) * t) / 4) +
            Real.exp (-((addBEnd S x - addBInner S x) * (1 - t)) / 4))) := by
  obtain ⟨hslowLt, hleftLt, hrightLt⟩ := source_profile_lt M hx ht
  obtain ⟨-, -, -, -, -, -, -, hηbox⟩ := source_mem_box M hx
  have hη : ‖addBParam S x - S.parameterCenter‖ < S.parameterRadius :=
    lt_trans hηbox M.pSlack_small
  have hslowR : ‖addBSlow S x t‖ < S.profileRadius :=
    lt_trans hslowLt (half_lt_self S.profileRadius_positive)
  have hEnd := M.end_bounds hx
  have hLpos : 0 < addBEnd S x - addBInner S x := by linarith [hEnd.2.2.2.1]
  let L : ℝ := addBEnd S x - addBInner S x
  let C : ℝ := (2 * S.field.bound / S.profileRadius) *
    Real.exp (addBPowerMass (additiveBRoomData S)) * M.amp
  have hpb := M.profile_bounds hx ht
  obtain ⟨-, -, -, -, -, -, -, hη'⟩ := source_mem_box M hx
  have hbox := source_mem_box M hx
  have hmass : 0 ≤ addBPowerMass (additiveBRoomData S) := addBPowerMass_nonneg _
  have hone : (1 : ℝ) ≤ Real.exp (addBPowerMass (additiveBRoomData S)) := Real.one_le_exp hmass
  have he1pos : 0 < Real.exp (-(addBW S x t - addBInner S x) / 4) := Real.exp_pos _
  have he2pos : 0 < Real.exp (-(addBEnd S x - addBW S x t) / 4) := Real.exp_pos _
  have hleftRaw : ‖addBLeft S x t‖ < M.amp * Real.exp (-(addBW S x t - addBInner S x) / 4) :=
    lt_of_le_of_lt hpb.2.2.2.1 (mul_lt_mul_of_pos_right hbox.2.2.2.2.1 he1pos)
  have hrightRaw : ‖addBRight S x t‖ < Real.exp (addBPowerMass (additiveBRoomData S)) * M.amp *
      Real.exp (-(addBEnd S x - addBW S x t) / 4) := by
    have h1 : Real.exp (addBPowerMass (additiveBRoomData S)) * ‖addBRightAmp S x‖ <
        Real.exp (addBPowerMass (additiveBRoomData S)) * M.amp :=
      mul_lt_mul_of_pos_left hbox.2.2.2.2.2.1 (Real.exp_pos _)
    exact lt_of_le_of_lt hpb.2.2.2.2 (mul_lt_mul_of_pos_right h1 he2pos)
  have hleftScale : M.amp * Real.exp (-(addBW S x t - addBInner S x) / 4) ≤
      Real.exp (addBPowerMass (additiveBRoomData S)) * M.amp *
        Real.exp (-(addBW S x t - addBInner S x) / 4) := by
    have := mul_le_mul_of_nonneg_right hone (mul_nonneg M.amp_pos.le he1pos.le)
    simpa [mul_assoc, one_mul] using this
  set e1 : ℝ := Real.exp (-(L * t) / 4)
  set e2 : ℝ := Real.exp (-(L * (1 - t)) / 4)
  have he1 : Real.exp (-(addBW S x t - addBInner S x) / 4) = e1 := by
    have : addBW S x t - addBInner S x = L * t := by
      dsimp [addBW, L]
      ring
    rw [this]
  have he2 : Real.exp (-(addBEnd S x - addBW S x t) / 4) = e2 := by
    have : addBEnd S x - addBW S x t = L * (1 - t) := by
      dsimp [addBW, L]
      ring
    rw [this]
  have hsle : ‖addBLeft S x t‖ ⊔ ‖addBRight S x t‖ ≤
      Real.exp (addBPowerMass (additiveBRoomData S)) * M.amp * (e1 + e2) := by
    apply max_le
    · calc
        ‖addBLeft S x t‖ ≤ M.amp * Real.exp (-(addBW S x t - addBInner S x) / 4) :=
          le_of_lt hleftRaw
        _ ≤ Real.exp (addBPowerMass (additiveBRoomData S)) * M.amp *
            Real.exp (-(addBW S x t - addBInner S x) / 4) := hleftScale
        _ = Real.exp (addBPowerMass (additiveBRoomData S)) * M.amp * e1 := by rw [he1]
        _ ≤ Real.exp (addBPowerMass (additiveBRoomData S)) * M.amp * e1 +
            Real.exp (addBPowerMass (additiveBRoomData S)) * M.amp * e2 :=
          le_add_of_nonneg_right (mul_nonneg
            (mul_nonneg (Real.exp_pos _).le M.amp_pos.le) (Real.exp_pos _).le)
        _ = Real.exp (addBPowerMass (additiveBRoomData S)) * M.amp * (e1 + e2) := by ring
    · calc
        ‖addBRight S x t‖ ≤ Real.exp (addBPowerMass (additiveBRoomData S)) * M.amp * e2 := by
          rw [← he2]
          exact le_of_lt hrightRaw
        _ ≤ Real.exp (addBPowerMass (additiveBRoomData S)) * M.amp * e1 +
            Real.exp (addBPowerMass (additiveBRoomData S)) * M.amp * e2 :=
          le_add_of_nonneg_left (mul_nonneg
            (mul_nonneg (Real.exp_pos _).le M.amp_pos.le) (Real.exp_pos _).le)
        _ = Real.exp (addBPowerMass (additiveBRoomData S)) * M.amp * (e1 + e2) := by ring
  have hfast := source_fast_value_le S (addBSlow S x t) (addBLeft S x t) (addBRight S x t) z
    (addBParam S x) hslowR hleftLt hrightLt hz hη
  have hrv : |S.field.realValue (addBArg S x t z)| ≤
      (2 * S.field.bound / S.profileRadius) *
        (Real.exp (addBPowerMass (additiveBRoomData S)) * M.amp * (e1 + e2)) := by
    calc
      |S.field.realValue (addBArg S x t z)| ≤
          (2 * S.field.bound / S.profileRadius) * (‖addBLeft S x t‖ ⊔ ‖addBRight S x t‖) := by
        simpa [addBArg] using hfast
      _ ≤ (2 * S.field.bound / S.profileRadius) *
          (Real.exp (addBPowerMass (additiveBRoomData S)) * M.amp * (e1 + e2)) :=
        mul_le_mul_of_nonneg_left hsle (div_nonneg
          (mul_nonneg (by norm_num) S.field.bound_positive.le) S.profileRadius_positive.le)
  rw [addBFormula_eq, abs_mul, abs_of_nonneg hLpos.le]
  have hmul := mul_le_mul_of_nonneg_left hrv hLpos.le
  simpa [L, C, e1, e2, mul_assoc, mul_left_comm, mul_comm] using hmul

private theorem source_field_eq {S : AdditiveBSpec} (M : AddBRoom S)
    {K : ScalarKernel (bDim S)} (C : AdditiveBCertificate K S)
    (hlayout : C.layout =
      additiveLayout S.slow.count S.left.count S.right.count S.ordinaryDimension)
    (hdomain : K.domain = M.domain) {x : Space (bDim S)} (hx : x ∈ K.domain)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    K.field (x, t, K.solution x t) = addBFormula S x t (K.solution x t) := by
  have houter := source_outer_eq M C hlayout hdomain hx
  rcases hLay : C.layout x with ⟨q, Q, δ, χ, e, d, z0, η⟩
  have hcomp := source_components C hlayout x
  simp only [hLay] at hcomp
  rcases hcomp with ⟨hq, hQ, hδ, hχ, he, hd, -, hη⟩
  have hfi := C.field_identity x t (K.solution x t) (K.solution_room x hx t ht) hx
  simp only [hLay] at hfi
  rw [hfi, houter, hq, hQ, hδ, hχ, he, hd, hη, addBFormula_eq]
  rfl

private theorem source_start_lt {S : AdditiveBSpec} (M : AddBRoom S)
    {K : ScalarKernel (bDim S)} (C : AdditiveBCertificate K S)
    (hlayout : C.layout =
      additiveLayout S.slow.count S.left.count S.right.count S.ordinaryDimension)
    (hdomain : K.domain = M.domain) {x : Space (bDim S)} (hx : x ∈ K.domain) :
    |K.solution x 0 - S.stateCenter| < S.stateRadius / 4 := by
  have hin := C.input_identity x hx
  rcases hLay : C.layout x with ⟨q, Q, δ, χ, e, d, z, η⟩
  simp only [hLay] at hin
  have hcomp := source_components C hlayout x
  simp only [hLay] at hcomp
  have hz : z = addBState S x := hcomp.2.2.2.2.2.2.1
  rw [K.solution_initial x hx, hin, hz]
  exact lt_of_lt_of_le (source_mem_box M (hdomain ▸ hx)).2.2.2.2.2.2.1 M.inRad_le

/- Identify the original endpoint with the canonical endpoint by strict action monotonicity.
Apply profile_bounds and amp_le to bound the three full profiles by profileRadius/2.
The residual Schwarz bound and the original equation bound the normalized derivative by
L*A*(exp(-L*t/4)+exp(-L*(1-t)/4)), with 8*A <= stateRadius/4.
Integrate this envelope by monotone comparison with its exponential primitive; the original
input lies within stateRadius/4, so the same original solution stays within stateRadius/2. -/
/-- The original passage on a canonical residual additive room has strict
uniform source bounds, using its original solution and full weighted profiles.
Source: 06-additive.tex:146–168; 10-terminal.tex:973–1029. -/
theorem additiveB_source_room_of_room {S : AdditiveBSpec} (M : AddBRoom S)
    {K : ScalarKernel (bDim S)} (C : AdditiveBCertificate K S)
    (hlayout : C.layout =
      additiveLayout S.slow.count S.left.count S.right.count S.ordinaryDimension)
    (hdomain : K.domain = M.domain) : AdditiveBSourceRoom C := by
  have hEight := source_eight M
  constructor
  · refine ⟨S.profileRadius / 2, half_pos S.profileRadius_positive,
      half_lt_self S.profileRadius_positive, ?_⟩
    intro x hx t ht
    have hp := source_profile_lt M (hdomain ▸ hx) ht
    have houter := source_outer_eq M C hlayout hdomain hx
    have hcomp := source_components C hlayout x
    rcases hLay : C.layout x with ⟨q, Q, δ, χ, e, d, z, η⟩
    simp only [hLay] at hcomp ⊢
    rcases hcomp with ⟨hq, hQ, hδ, hχ, he, hd, -, -⟩
    rw [houter, hq, hQ, hδ, hχ, he, hd]
    exact ⟨le_of_lt hp.1, le_of_lt hp.2.1, le_of_lt hp.2.2⟩
  · refine ⟨S.stateRadius / 2, half_pos S.stateRadius_positive,
      half_lt_self S.stateRadius_positive, ?_⟩
    intro x hx t ht
    let y : ℝ → ℝ := K.solution x
    let L : ℝ := addBEnd S x - addBInner S x
    let Cconst : ℝ := (2 * S.field.bound / S.profileRadius) *
      Real.exp (addBPowerMass (additiveBRoomData S)) * M.amp
    let Φ : ℝ → ℝ := fun s => 4 * Cconst * (1 - Real.exp (-(L * s) / 4)) +
      4 * Cconst * (Real.exp (-(L * (1 - s)) / 4) - Real.exp (-L / 4))
    let Φ' : ℝ → ℝ := fun s =>
      L * Cconst * (Real.exp (-(L * s) / 4) + Real.exp (-(L * (1 - s)) / 4))
    have hdis := source_displacement_le 1 y (fun s => K.field (x, s, y s)) Φ Φ'
      (fun s hs => K.solution_derivative x hx s hs)
      (fun s _hs => by
        simpa [Φ, Φ', L, Cconst] using source_barrier_deriv L Cconst s)
      (fun s hs => by
        have hz := C.trajectory_room x hx s hs
        have hform := source_formula_le M (hdomain ▸ hx) hs hz
        have heq := source_field_eq M C hlayout hdomain hx hs
        rw [heq]
        simpa [Φ', L, Cconst, mul_assoc, mul_left_comm, mul_comm] using hform)
    have hΦ0 : Φ 0 = 0 := by
      unfold Φ
      have hzero : -(L * (0 : ℝ)) / 4 = 0 := by ring
      have htail : -(L * (1 - 0)) / 4 = -L / 4 := by ring
      rw [hzero, htail, Real.exp_zero]
      ring
    have hCnn : 0 ≤ Cconst := by
      dsimp [Cconst]
      exact mul_nonneg (mul_nonneg (div_nonneg
        (mul_nonneg (by norm_num) S.field.bound_positive.le) S.profileRadius_positive.le)
        (Real.exp_pos _).le) M.amp_pos.le
    have hLpos : 0 < L := by
      have hEnd := M.end_bounds (hdomain ▸ hx)
      dsimp [L]
      linarith [hEnd.2.2.2.1]
    have hΦle : Φ t ≤ 8 * Cconst := by
      have he1arg : -(L * t) / 4 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hLpos.le ht.1)) (by norm_num)
      have he1 : Real.exp (-(L * t) / 4) ≤ 1 := by
        simpa [Real.exp_zero] using Real.exp_le_exp.mpr he1arg
      have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      have he2arg : -(L * (1 - t)) / 4 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hLpos.le ht')) (by norm_num)
      have he2 : Real.exp (-(L * (1 - t)) / 4) ≤ 1 := by
        simpa [Real.exp_zero] using Real.exp_le_exp.mpr he2arg
      have ha : 1 - Real.exp (-(L * t) / 4) ≤ 1 := by
        have : 0 ≤ Real.exp (-(L * t) / 4) := (Real.exp_pos _).le
        linarith
      have hb : Real.exp (-(L * (1 - t)) / 4) - Real.exp (-L / 4) ≤ 1 := by
        have : 0 ≤ Real.exp (-L / 4) := (Real.exp_pos _).le
        linarith
      have h4C : 0 ≤ 4 * Cconst := mul_nonneg (by norm_num) hCnn
      have hA : 4 * Cconst * (1 - Real.exp (-(L * t) / 4)) ≤ 4 * Cconst := by
        have h := mul_le_mul_of_nonneg_left ha h4C
        rw [mul_one] at h
        exact h
      have hB : 4 * Cconst * (Real.exp (-(L * (1 - t)) / 4) - Real.exp (-L / 4)) ≤
          4 * Cconst := by
        have h := mul_le_mul_of_nonneg_left hb h4C
        rw [mul_one] at h
        exact h
      dsimp [Φ]
      linarith
    have hmove : |y t - y 0| ≤ S.stateRadius / 4 := by
      have hdis' := hdis t ht
      rw [hΦ0, sub_zero] at hdis'
      have h8 : 8 * Cconst ≤ S.stateRadius / 4 := by simpa [Cconst] using hEight
      exact hdis'.trans (hΦle.trans h8)
    have hstart : |y 0 - S.stateCenter| < S.stateRadius / 4 :=
      source_start_lt M C hlayout hdomain hx
    have htri : |y t - S.stateCenter| ≤ |y t - y 0| + |y 0 - S.stateCenter| := by
      have hsum : (y t - y 0) + (y 0 - S.stateCenter) = y t - S.stateCenter := by ring
      have hineq := abs_add_le (y t - y 0) (y 0 - S.stateCenter)
      rw [hsum] at hineq
      exact hineq
    have hsumlt : |y t - y 0| + |y 0 - S.stateCenter| < S.stateRadius / 2 := by
      linarith
    exact le_of_lt (htri.trans_lt hsumlt)

end Hilbert16.RawPackets
