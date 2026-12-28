import Hilbert16.AdditiveB.LateralDefs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalArguments
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalBox
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowArguments
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCenter
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-! # Lateral arguments of small amplitudes lie in a small formal box -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open scoped BigOperators
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. The profile slots of `additiveBFormalArguments … ((z, w, a), u)` are
`lateralSlowProfiles T.geometry S.slow upper q R (z, w, a)`, linear in the profile slots of `a`
(the exponential factors do not depend on `a`). For `0 < t < T.profileRadius / ρa` let `a_t` be `a`
with its profile slots multiplied by `t`: `a_t` lies in the box of `(T.profileRadius,
T.parameterRadius, R)` (`ρa t < T.profileRadius`, the ordinary slots unchanged, `ηa ≤
T.parameterRadius`), so `((z, w, a_t), u)` is in the parameter domain (`‖u - center‖ < ro ≤
T.stateRadius`) and `T.profile_room` gives `t ‖profiles (a)‖ < min S.profileRadius (1/4)`. Let
`t → T.profileRadius / ρa`: `‖profiles (a)‖ ≤ ρa min S.profileRadius (1/4) / T.profileRadius < ϱ`
by `hϱ`. The ordinary slots of the arguments are
`u` (state) and the ordinary slots of `a`; their distance to `additiveBSlowCenter S` in the sup norm is
`max ‖u - center‖ ‖params - center‖ < max ro ηa ≤ o`. -/
/-- At a point of the parameter domain whose amplitudes lie in the box of radii `(ρa, ηa)` and
whose state is within `ro`, the lateral arguments lie in the formal box of radii `(ϱ, o)` as soon
as `ρa min (S.profileRadius, 1/4) < ϱ T.profileRadius` and `ηa, ro ≤ o`: the profiles are linear in
the amplitudes and below `min (S.profileRadius, 1/4)` on the transformation's own box.
Source: `06-additive.tex:193–245,416–430`. -/
theorem residual_formal_arguments_mem {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    {upper : Bool} {q R : ℝ} (hq : T.geometry.threshold < q) (hR : 4 * q < R)
    {ρa ηa ro ϱ o : ℝ} (hρa : 0 < ρa) (hρaT : ρa ≤ T.profileRadius)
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
    · simpa [Fin.append_left] using (le_max_left ‖u - (S.stateCenter : ℂ)‖
        ‖params - complexify S.parameterCenter‖)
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

end Hilbert16.AdditiveB
