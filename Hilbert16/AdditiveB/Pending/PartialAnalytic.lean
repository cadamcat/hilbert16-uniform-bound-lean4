import Hilbert16.AdditiveB.FormalDefs
import Hilbert16.AdditiveB.FormalParts
import Hilbert16.AdditiveB.Pending.FormalArgumentsRoom
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalArguments
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalArray
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalBox
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalEntry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowArguments
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCenter
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowPartial
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowPoint
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-! # Slow partial sums of the formal series are analytic in the slow arguments -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open scoped BigOperators
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem residual_formal_arguments_mem_aux {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    {upper : Bool} {q R : ℝ} (hq : T.geometry.threshold < q) (hR : 4 * q < R)
    {ρa ηa ro ϱ o : ℝ} (hρa : 0 < ρa) (_hρaT : ρa ≤ T.profileRadius)
    (hηaT : ηa ≤ T.parameterRadius) (hroT : ro ≤ T.stateRadius)
    (hϱ : ρa * min S.profileRadius (1 / 4) < ϱ * T.profileRadius) (hηa : ηa ≤ o) (hro : ro ≤ o)
    {z w u : ℂ} {a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)}
    (hz : z ∈ T.geometry.innerRoom upper q R) (hw : w ∈ T.geometry.domain upper q R)
    (ha : a ∈ radialProfileBox S.slow (complexify S.parameterCenter) ρa ηa R)
    (hu : ‖u - (S.stateCenter : ℂ)‖ < ro) :
    additiveBFormalArguments T.geometry S upper q R ((z, w, a), u) ∈ additiveBFormalBox S ϱ o := by
  have ha_box :
      ‖fun i : Fin (S.slow.count + 1) =>
          a (Fin.castAdd S.ordinaryDimension i) *
            (if 0 < additiveSlowWeight S.slow i then
              (Real.rpow R (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)‖ < ρa ∧
      ‖(fun i : Fin S.ordinaryDimension =>
          a (Fin.natAdd (S.slow.count + 1) i)) - complexify S.parameterCenter‖ < ηa := by
    simpa only [radialProfileBox, Set.mem_ofPred_eq] using ha
  let c : ℝ := ρa / T.profileRadius
  have hc : 0 < c := by
    dsimp [c]
    exact div_pos hρa T.profileRadius_positive
  let a' : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) :=
    Fin.append
      (fun i : Fin (S.slow.count + 1) =>
        (c : ℂ)⁻¹ * a (Fin.castAdd S.ordinaryDimension i))
      (fun i : Fin S.ordinaryDimension =>
        a (Fin.natAdd (S.slow.count + 1) i))
  have hprofile_rescaled :
      ‖fun i : Fin (S.slow.count + 1) =>
          a' (Fin.castAdd S.ordinaryDimension i) *
            (if 0 < additiveSlowWeight S.slow i then
              (Real.rpow R (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)‖ <
        T.profileRadius := by
    have hnorm :
        ‖fun i : Fin (S.slow.count + 1) =>
            a' (Fin.castAdd S.ordinaryDimension i) *
              (if 0 < additiveSlowWeight S.slow i then
                (Real.rpow R (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)‖ =
          ‖fun i : Fin (S.slow.count + 1) =>
              a (Fin.castAdd S.ordinaryDimension i) *
                (if 0 < additiveSlowWeight S.slow i then
                  (Real.rpow R (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)‖ / c := by
      calc
        _ = ‖(c : ℂ)⁻¹‖ *
            ‖fun i : Fin (S.slow.count + 1) =>
              a (Fin.castAdd S.ordinaryDimension i) *
                (if 0 < additiveSlowWeight S.slow i then
                  (Real.rpow R (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)‖ := by
          rw [← norm_smul]
          congr 1
          ext i
          simp [a']
          split_ifs <;> ring
        _ = _ := by
          simp [Real.norm_eq_abs, abs_of_pos hc, div_eq_mul_inv, mul_comm]
    rw [hnorm, div_lt_iff₀ hc]
    calc
      ‖fun i : Fin (S.slow.count + 1) =>
          a (Fin.castAdd S.ordinaryDimension i) *
            (if 0 < additiveSlowWeight S.slow i then
              (Real.rpow R (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)‖ < ρa := ha_box.1
      _ = T.profileRadius * c := by
        dsimp [c]
        field_simp [T.profileRadius_positive.ne']
  have hparameter_rescaled :
      ‖(fun i : Fin S.ordinaryDimension =>
          a' (Fin.natAdd (S.slow.count + 1) i)) - complexify S.parameterCenter‖ <
        T.parameterRadius := by
    have hparameters :
        (fun i : Fin S.ordinaryDimension =>
          a' (Fin.natAdd (S.slow.count + 1) i)) =
        (fun i : Fin S.ordinaryDimension =>
          a (Fin.natAdd (S.slow.count + 1) i)) := by
      funext i
      change (Fin.append _ _) (Fin.natAdd _ i) = _
      rw [Fin.append_right]
    rw [hparameters]
    exact ha_box.2.trans_le hηaT
  have ha' : a' ∈ radialProfileBox S.slow (complexify S.parameterCenter)
      T.profileRadius T.parameterRadius R := by
    change _ < T.profileRadius ∧ _ < T.parameterRadius
    exact ⟨hprofile_rescaled, hparameter_rescaled⟩
  let x' : AdditiveBPoint S := ((z, w, a'), u)
  have hx' : x' ∈ additiveBParameterDomain T.geometry S T.profileRadius
      T.parameterRadius T.stateRadius upper q R := by
    exact ⟨hz, hw, ha', lt_of_lt_of_le hu hroT⟩
  have hroom := T.profile_room upper q R x' hq hR hx'
  have hprofiles :
      lateralSlowProfiles T.geometry S.slow upper q R (z, w, a) =
        (c : ℂ) • lateralSlowProfiles T.geometry S.slow upper q R (z, w, a') := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, lateralSlowProfiles, a', Fin.append_left]
    field_simp [Complex.ofReal_ne_zero.mpr hc.ne']
  have hprofile_norm :
      ‖lateralSlowProfiles T.geometry S.slow upper q R (z, w, a)‖ =
        c * ‖lateralSlowProfiles T.geometry S.slow upper q R (z, w, a')‖ := by
    calc
      _ = ‖(c : ℂ) • lateralSlowProfiles T.geometry S.slow upper q R (z, w, a')‖ :=
        congrArg norm hprofiles
      _ = ‖(c : ℂ)‖ * ‖lateralSlowProfiles T.geometry S.slow upper q R (z, w, a')‖ :=
        norm_smul _ _
      _ = c * ‖lateralSlowProfiles T.geometry S.slow upper q R (z, w, a')‖ := by
        simp [Real.norm_eq_abs, abs_of_pos hc]
  have hscale_bound : c * min S.profileRadius (1 / 4) < ϱ := by
    calc
      c * min S.profileRadius (1 / 4) =
          (ρa * min S.profileRadius (1 / 4)) / T.profileRadius := by
        dsimp [c]
        field_simp [T.profileRadius_positive.ne']
      _ < ϱ := (div_lt_iff₀ T.profileRadius_positive).2 hϱ
  have hprofiles_small :
      ‖lateralSlowProfiles T.geometry S.slow upper q R (z, w, a)‖ < ϱ := by
    rw [hprofile_norm]
    calc
      c * ‖lateralSlowProfiles T.geometry S.slow upper q R (z, w, a')‖ <
          c * min S.profileRadius (1 / 4) := mul_lt_mul_of_pos_left hroom hc
      _ < ϱ := hscale_bound
  have hformal_profile :
      (fun i : Fin (S.slow.count + 1) =>
        additiveBFormalArguments T.geometry S upper q R ((z, w, a), u)
          (Fin.castAdd (1 + S.ordinaryDimension) i)) =
        lateralSlowProfiles T.geometry S.slow upper q R (z, w, a) := by
    funext i
    change (Fin.append _ _) _ = _
    rw [Fin.append_left]
  let params : ComplexSpace S.ordinaryDimension :=
    fun i => a (Fin.natAdd (S.slow.count + 1) i)
  have hparams_small : ‖params - complexify S.parameterCenter‖ < o :=
    ha_box.2.trans_le hηa
  have hstate_small : ‖u - (S.stateCenter : ℂ)‖ < o := hu.trans_le hro
  have hordinary_eq :
      (fun i : Fin (1 + S.ordinaryDimension) =>
        additiveBFormalArguments T.geometry S upper q R ((z, w, a), u)
          (Fin.natAdd (S.slow.count + 1) i)) - additiveBSlowCenter S =
        Fin.append (fun _ : Fin 1 => u - (S.stateCenter : ℂ))
          (params - complexify S.parameterCenter) := by
    have hargs :
        (fun i : Fin (1 + S.ordinaryDimension) =>
          additiveBFormalArguments T.geometry S upper q R ((z, w, a), u)
            (Fin.natAdd (S.slow.count + 1) i)) =
          Fin.append (fun _ : Fin 1 => u) params := by
      funext i
      change (Fin.append _ _) (Fin.natAdd _ i) = _
      rw [Fin.append_right]
    rw [hargs, additiveBSlowCenter]
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp [Fin.append_left]
    · simp [Fin.append_right, params]
  have hordinary_norm :
      ‖Fin.append (fun _ : Fin 1 => u - (S.stateCenter : ℂ))
          (params - complexify S.parameterCenter)‖ ≤
        max ‖u - (S.stateCenter : ℂ)‖ ‖params - complexify S.parameterCenter‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left]
      exact le_max_left ‖u - (S.stateCenter : ℂ)‖ ‖params - complexify S.parameterCenter‖
    · simpa [Fin.append_right] using
        (norm_le_pi_norm (params - complexify S.parameterCenter) i).trans
          (le_max_right ‖u - (S.stateCenter : ℂ)‖
            ‖params - complexify S.parameterCenter‖)
  have hordinary_small :
      ‖(fun i : Fin (1 + S.ordinaryDimension) =>
          additiveBFormalArguments T.geometry S upper q R ((z, w, a), u)
            (Fin.natAdd (S.slow.count + 1) i)) - additiveBSlowCenter S‖ < o := by
    rw [hordinary_eq]
    exact lt_of_le_of_lt hordinary_norm (max_lt hstate_small hparams_small)
  change
    ‖fun i : Fin (S.slow.count + 1) =>
        additiveBFormalArguments T.geometry S upper q R ((z, w, a), u)
          (Fin.castAdd (1 + S.ordinaryDimension) i)‖ < ϱ ∧
      ‖(fun i : Fin (1 + S.ordinaryDimension) =>
          additiveBFormalArguments T.geometry S upper q R ((z, w, a), u)
            (Fin.natAdd (S.slow.count + 1) i)) - additiveBSlowCenter S‖ < o
  rw [hformal_profile]
  exact ⟨hprofiles_small, hordinary_small⟩

private theorem additiveBFormalArguments_slowPoint_analytic
    {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    {upper : Bool} {q R : ℝ} {z w : ℂ} (a : AdditiveBSlowArguments S) :
    AnalyticAt ℂ (fun a' => additiveBFormalArguments T.geometry S upper q R (additiveBSlowPoint S z w a')) a := by
  apply analyticAt_pi_iff.mpr
  intro i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · have h_eq : (fun a' => additiveBFormalArguments T.geometry S upper q R (additiveBSlowPoint S z w a')
        (Fin.castAdd (1 + S.ordinaryDimension) i)) =
      fun a' => a' (Fin.castAdd (1 + S.ordinaryDimension) i) *
        Complex.exp ((additiveSlowWeight S.slow i : ℂ) *
          (if 0 < additiveSlowWeight S.slow i then T.geometry.logarithm upper q R w
           else T.geometry.logarithm upper q R w - T.geometry.logarithm upper q R z)) := by
      funext a'
      dsimp [additiveBFormalArguments, additiveBSlowPoint]
      rw [Fin.append_left]
      dsimp [lateralSlowProfiles]
      rw [Fin.append_left]
    rw [h_eq]
    exact ((ContinuousLinearMap.proj (R := ℂ) (Fin.castAdd (1 + S.ordinaryDimension) i) :
      AdditiveBSlowArguments S →L[ℂ] ℂ).analyticAt a).mul analyticAt_const
  · refine Fin.addCases (fun x => ?_) (fun l => ?_) i
    · obtain rfl : x = 0 := Subsingleton.elim x 0
      have h_eq : (fun a' => additiveBFormalArguments T.geometry S upper q R (additiveBSlowPoint S z w a')
          (Fin.natAdd (S.slow.count + 1) (Fin.castAdd S.ordinaryDimension 0))) =
        fun a' => a' (Fin.natAdd (S.slow.count + 1) (Fin.castAdd S.ordinaryDimension 0)) := by
        funext a'
        dsimp [additiveBFormalArguments, additiveBSlowPoint]
        rw [Fin.append_right, Fin.append_left]
      rw [h_eq]
      exact (ContinuousLinearMap.proj (R := ℂ)
        (Fin.natAdd (S.slow.count + 1) (Fin.castAdd S.ordinaryDimension (0 : Fin 1))) :
        AdditiveBSlowArguments S →L[ℂ] ℂ).analyticAt a
    · have h_eq : (fun a' => additiveBFormalArguments T.geometry S upper q R (additiveBSlowPoint S z w a')
          (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 l))) =
        fun a' => a' (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 l)) := by
        funext a'
        dsimp [additiveBFormalArguments, additiveBSlowPoint]
        rw [Fin.append_right, Fin.append_right, Fin.append_right]
      rw [h_eq]
      exact (ContinuousLinearMap.proj (R := ℂ)
        (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 l)) :
        AdditiveBSlowArguments S →L[ℂ] ℂ).analyticAt a

private theorem additiveBFormalArguments_slowPoint_mem_box {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (F : ResidualFormalSeries S)
    {upper : Bool} {q R : ℝ} (hq : T.geometry.threshold < q) (hR : 4 * q < R)
    {ρa ηa : ℝ} (hρa : 0 < ρa) (hρaT : ρa ≤ T.profileRadius)
    (hρaF : ρa * min S.profileRadius (1 / 4) < 2 * F.profileRadius * T.profileRadius)
    (hηaT : ηa ≤ min T.parameterRadius T.stateRadius) (hηaF : ηa ≤ F.ordinaryRadius)
    {z w : ℂ} (hz : z ∈ T.geometry.innerRoom upper q R) (hw : w ∈ T.geometry.domain upper q R)
    {a : AdditiveBSlowArguments S}
    (ha : a ∈ radialProfileBox S.slow (additiveBSlowCenter S) ρa ηa R) :
    additiveBFormalArguments T.geometry S upper q R (additiveBSlowPoint S z w a) ∈
      additiveBFormalBox S (4 * F.profileRadius) (4 * F.ordinaryRadius) := by
  have ha_box :
      ‖fun i : Fin (S.slow.count + 1) =>
          a (Fin.castAdd (1 + S.ordinaryDimension) i) *
            (if 0 < additiveSlowWeight S.slow i then
              (Real.rpow R (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)‖ < ρa ∧
      ‖(fun i : Fin (1 + S.ordinaryDimension) =>
          a (Fin.natAdd (S.slow.count + 1) i)) - additiveBSlowCenter S‖ < ηa := by
    simpa only [radialProfileBox, Set.mem_ofPred_eq] using ha
  let a_ext : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) :=
    Fin.append
      (fun i => a (Fin.castAdd (1 + S.ordinaryDimension) i))
      (fun i => a (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 i)))
  let u : ℂ := a (Fin.natAdd (S.slow.count + 1) (Fin.castAdd S.ordinaryDimension (0 : Fin 1)))
  have hprof_ext :
      ‖fun i : Fin (S.slow.count + 1) =>
          a_ext (Fin.castAdd S.ordinaryDimension i) *
            (if 0 < additiveSlowWeight S.slow i then
              (Real.rpow R (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)‖ < ρa := by
    have hprof_eq :
        (fun i : Fin (S.slow.count + 1) =>
          a_ext (Fin.castAdd S.ordinaryDimension i) *
            (if 0 < additiveSlowWeight S.slow i then
              (Real.rpow R (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)) =
        fun i => a (Fin.castAdd (1 + S.ordinaryDimension) i) *
          (if 0 < additiveSlowWeight S.slow i then
            (Real.rpow R (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1) := by
      funext i
      simp [a_ext, Fin.append_left]
    rw [hprof_eq]
    exact ha_box.1
  have hparam_ext :
      ‖(fun i : Fin S.ordinaryDimension =>
          a_ext (Fin.natAdd (S.slow.count + 1) i)) - complexify S.parameterCenter‖ < ηa := by
    have hparam_le :
        ‖(fun i : Fin S.ordinaryDimension =>
            a_ext (Fin.natAdd (S.slow.count + 1) i)) - complexify S.parameterCenter‖ ≤
          ‖(fun i : Fin (1 + S.ordinaryDimension) =>
              a (Fin.natAdd (S.slow.count + 1) i)) - additiveBSlowCenter S‖ := by
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
      intro i
      have h_eq :
          ((fun i : Fin S.ordinaryDimension =>
              a_ext (Fin.natAdd (S.slow.count + 1) i)) - complexify S.parameterCenter) i =
            ((fun j : Fin (1 + S.ordinaryDimension) =>
                a (Fin.natAdd (S.slow.count + 1) j)) - additiveBSlowCenter S) (Fin.natAdd 1 i) := by
        simp [a_ext, Fin.append_right, additiveBSlowCenter]
      rw [h_eq]
      exact norm_le_pi_norm _ (Fin.natAdd 1 i)
    exact lt_of_le_of_lt hparam_le ha_box.2
  have ha_ext : a_ext ∈ radialProfileBox S.slow (complexify S.parameterCenter) ρa ηa R := by
    exact ⟨hprof_ext, hparam_ext⟩
  have hu : ‖u - (S.stateCenter : ℂ)‖ < ηa := by
    have hu_le : ‖u - (S.stateCenter : ℂ)‖ ≤
        ‖(fun i : Fin (1 + S.ordinaryDimension) =>
            a (Fin.natAdd (S.slow.count + 1) i)) - additiveBSlowCenter S‖ := by
      have h_eq : u - (S.stateCenter : ℂ) =
          ((fun j : Fin (1 + S.ordinaryDimension) =>
              a (Fin.natAdd (S.slow.count + 1) j)) - additiveBSlowCenter S)
            (Fin.castAdd S.ordinaryDimension (0 : Fin 1)) := by
        simp [u, additiveBSlowCenter, Fin.append_left]
      rw [h_eq]
      exact norm_le_pi_norm _ (Fin.castAdd S.ordinaryDimension (0 : Fin 1))
    exact lt_of_le_of_lt hu_le ha_box.2
  have ho2 : F.ordinaryRadius ≤ 2 * F.ordinaryRadius := by linarith [F.ordinaryRadius_positive]
  have hηa_o : ηa ≤ 2 * F.ordinaryRadius := hηaF.trans ho2
  have hmem := residual_formal_arguments_mem_aux (ro := ηa) (ϱ := 2 * F.profileRadius) (o := 2 * F.ordinaryRadius)
    T hq hR hρa hρaT (hηaT.trans (min_le_left _ _)) (hηaT.trans (min_le_right _ _))
    hρaF hηa_o hηa_o hz hw ha_ext hu
  have h_point : additiveBSlowPoint S z w a = ((z, w, a_ext), u) := rfl
  rw [h_point]
  change ‖fun i : Fin (S.slow.count + 1) =>
      additiveBFormalArguments T.geometry S upper q R ((z, w, a_ext), u)
        (Fin.castAdd (1 + S.ordinaryDimension) i)‖ < 4 * F.profileRadius ∧
    ‖(fun i : Fin (1 + S.ordinaryDimension) =>
        additiveBFormalArguments T.geometry S upper q R ((z, w, a_ext), u)
          (Fin.natAdd (S.slow.count + 1) i)) - additiveBSlowCenter S‖ < 4 * F.ordinaryRadius
  exact ⟨lt_trans hmem.1 (by linarith [F.profileRadius_positive]),
         lt_trans hmem.2 (by linarith [F.ordinaryRadius_positive])⟩

/- Proof sketch. For fixed `z, w` the map `a ↦ additiveBFormalArguments T.geometry S upper q R
(additiveBSlowPoint S z w a)` is linear-affine in `a` (each profile slot is the slot of `a` times the
fixed factor `exp (r_i (…))`; state and ordinary slots are copied), hence analytic, and the power
`exp (-L w) ^ j` is a constant. For `a` in the box, the image lies in the doubled formal box:
`residual_formal_arguments_mem` with `ϱ := 2 F.profileRadius`, `o := 2 F.ordinaryRadius` (the state of
`additiveBSlowPoint S z w a` is within `ηa ≤ min T.stateRadius F.ordinaryRadius`, its amplitudes in the
box of `(ρa, ηa)`), which is inside the `4`-fold box where `additiveBFormalEntry F.coefficient e j` is
analytic (`F.analytic`, `hF`). The partial sum is a finite sum of products of constants with these
compositions (`AnalyticAt.comp`, `Finset.analyticAt_sum`). -/
/-- The slow partial sums of the formal residual series are analytic on the slow box of
amplitudes in a formal fraction of the transformation's box, at every clock in the inner room and
every point of the domain. Source: `06-additive.tex:416–493`. -/
theorem additiveBSlowPartial_analytic {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (F : ResidualFormalSeries S) (hF : F.coefficient = residualFormalCoeffs S)
    (e : AdditiveBSlowEntry S) (J : ℕ) {upper : Bool} {q R : ℝ}
    (hq : T.geometry.threshold < q) (hR : 4 * q < R) {ρa ηa : ℝ} (hρa : 0 < ρa)
    (hρaT : ρa ≤ T.profileRadius)
    (hρaF : ρa * min S.profileRadius (1 / 4) < 2 * F.profileRadius * T.profileRadius)
    (hηaT : ηa ≤ min T.parameterRadius T.stateRadius) (hηaF : ηa ≤ F.ordinaryRadius)
    {z w : ℂ} (hz : z ∈ T.geometry.innerRoom upper q R) (hw : w ∈ T.geometry.domain upper q R) :
    AnalyticOnNhd ℂ (fun a => additiveBSlowPartial T (residualFormalCoeffs S) e J upper q R
        (additiveBSlowPoint S z w a))
      (radialProfileBox S.slow (additiveBSlowCenter S) ρa ηa R) := by
  intro a ha
  have h_sum :
      (fun a' => additiveBSlowPartial T (residualFormalCoeffs S) e J upper q R
          (additiveBSlowPoint S z w a')) =
      ∑ j ∈ Finset.range J,
        (fun a' => Complex.exp (-T.geometry.logarithm upper q R w) ^ j *
          additiveBFormalEntry (residualFormalCoeffs S) e j
            (additiveBFormalArguments T.geometry S upper q R (additiveBSlowPoint S z w a'))) := by
    funext a'
    simp only [additiveBSlowPartial, Finset.sum_apply]
    refine Finset.sum_congr rfl (fun j _ => rfl)
  rw [h_sum]
  apply Finset.analyticAt_sum
  intro j _
  have h_const :
      AnalyticAt ℂ (fun _ : AdditiveBSlowArguments S =>
        Complex.exp (-T.geometry.logarithm upper q R w) ^ j) a :=
    analyticAt_const
  apply h_const.mul
  have hg : AnalyticAt ℂ (fun a' =>
      additiveBFormalArguments T.geometry S upper q R (additiveBSlowPoint S z w a')) a :=
    additiveBFormalArguments_slowPoint_analytic T a
  have hF_an : AnalyticAt ℂ (additiveBFormalEntry (residualFormalCoeffs S) e j)
      (additiveBFormalArguments T.geometry S upper q R (additiveBSlowPoint S z w a)) := by
    rw [← hF]
    exact F.analytic e j _ (additiveBFormalArguments_slowPoint_mem_box T F hq hR hρa hρaT hρaF
      hηaT hηaF hz hw ha)
  exact AnalyticAt.comp (f := fun a' =>
    additiveBFormalArguments T.geometry S upper q R (additiveBSlowPoint S z w a')) hF_an hg

end Hilbert16.AdditiveB
