import Hilbert16.AdditiveA.FormalGraph
import Hilbert16.AdditiveA.FormalLateral
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.LateralFormalArguments
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-! # Formal arguments of points with amplitudes in a fraction of the box -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Box inclusion: `radialProfileBox … (ε ρ) (ε η) R ⊆ radialProfileBox … ρ η R`
for `ε ≤ 1` (the defining norms are below `ε ρ ≤ ρ`, `ε η ≤ η`). For the profile bound, let
`a'` agree with `a` on the ordinary slots and equal `a / ε` on the profile slots
(`Fin.castAdd`); `a'` lies in the full box (the profile-slot norm scales by `1 / ε`), so
`L.profile_room` gives `‖lateralSlowProfiles … (z, w, a')‖ < min S.profileRadius (1/4)`.
`lateralSlowProfiles` is linear in the profile slots of the amplitude (each component is
`x.2.2 (castAdd i) * exp (…)`, the exponential not depending on the amplitude), so the
profiles at `a` are `ε` times those at `a'`. The profile part of `lateralFormalArguments` is
`lateralSlowProfiles` and its ordinary part is the ordinary part of `a` (`Fin.append_left`,
`Fin.append_right`). -/
/-- For amplitudes in the `ε`-fraction of the lateral box, the point lies in
the lateral parameter domain and its formal arguments lie in the formal room of
profile radius `ε min (profileRadius S) (1/4)` and ordinary radius `ε` times the
lateral one. -/
theorem lateral_formal_room {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {upper : Bool} {q R : ℝ}
    (hq : L.geometry.threshold < q) (hR : 4 * q < R) {x : AdditiveLateralPoint S}
    (hz : x.1 ∈ L.geometry.innerRoom upper q R) (hw : x.2.1 ∈ L.geometry.domain upper q R)
    (ha : x.2.2 ∈ radialProfileBox S.slow (complexify S.parameterCenter) (ε * L.profileRadius)
      (ε * L.parameterRadius) R) :
    x ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q R ∧
      lateralFormalArguments L.geometry S upper q R x ∈
        formalRoom S (ε * min S.profileRadius (1 / 4)) (ε * L.parameterRadius) := by
  have ha'box :
      ‖fun i : Fin (S.slow.count + 1) =>
          x.2.2 (Fin.castAdd S.ordinaryDimension i) *
            (if 0 < additiveSlowWeight S.slow i then
              (Real.rpow R (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)‖ <
        ε * L.profileRadius ∧
      ‖(fun i : Fin S.ordinaryDimension =>
          x.2.2 (Fin.natAdd (S.slow.count + 1) i)) -
        complexify S.parameterCenter‖ < ε * L.parameterRadius := by
    simpa only [radialProfileBox, Set.mem_setOf_eq] using ha
  have hprofileRadius : ε * L.profileRadius ≤ L.profileRadius := by
    nlinarith [L.profileRadius_positive]
  have hparameterRadius : ε * L.parameterRadius ≤ L.parameterRadius := by
    nlinarith [L.parameterRadius_positive]
  have haFull : x.2.2 ∈ radialProfileBox S.slow
      (complexify S.parameterCenter) L.profileRadius L.parameterRadius R := by
    change _ < L.profileRadius ∧ _ < L.parameterRadius
    exact ⟨lt_of_lt_of_le ha'box.1 hprofileRadius,
      lt_of_lt_of_le ha'box.2 hparameterRadius⟩
  let a' : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) :=
    Fin.append
      (fun i : Fin (S.slow.count + 1) =>
        (ε : ℂ)⁻¹ * x.2.2 (Fin.castAdd S.ordinaryDimension i))
      (fun i : Fin S.ordinaryDimension =>
        x.2.2 (Fin.natAdd (S.slow.count + 1) i))
  have haRescaled : a' ∈ radialProfileBox S.slow
      (complexify S.parameterCenter) L.profileRadius L.parameterRadius R := by
    change ‖fun i : Fin (S.slow.count + 1) =>
        a' (Fin.castAdd S.ordinaryDimension i) *
          (if 0 < additiveSlowWeight S.slow i then
            (Real.rpow R (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)‖ <
          L.profileRadius ∧
      ‖(fun i : Fin S.ordinaryDimension =>
          a' (Fin.natAdd (S.slow.count + 1) i)) -
        complexify S.parameterCenter‖ < L.parameterRadius
    constructor
    · have hnorm :
          ‖fun i : Fin (S.slow.count + 1) =>
              a' (Fin.castAdd S.ordinaryDimension i) *
                (if 0 < additiveSlowWeight S.slow i then
                  (Real.rpow R (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)‖ =
            ‖fun i : Fin (S.slow.count + 1) =>
                x.2.2 (Fin.castAdd S.ordinaryDimension i) *
                  (if 0 < additiveSlowWeight S.slow i then
                    (Real.rpow R (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)‖ / ε := by
          calc
            _ = ‖(ε : ℂ)⁻¹‖ *
                ‖fun i : Fin (S.slow.count + 1) =>
                  x.2.2 (Fin.castAdd S.ordinaryDimension i) *
                    (if 0 < additiveSlowWeight S.slow i then
                      (Real.rpow R (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)‖ := by
              rw [← norm_smul]
              congr 1
              ext i
              simp [a'] <;> ring_nf
            _ = _ := by
              simp [Real.norm_eq_abs, abs_of_pos hε0, div_eq_mul_inv, mul_comm]
      have hdiv :
          ‖fun i : Fin (S.slow.count + 1) =>
              x.2.2 (Fin.castAdd S.ordinaryDimension i) *
                (if 0 < additiveSlowWeight S.slow i then
                  (Real.rpow R (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)‖ / ε <
            L.profileRadius := by
        rw [div_lt_iff₀ hε0]
        simpa [mul_comm] using ha'box.1
      calc
        ‖fun i : Fin (S.slow.count + 1) =>
            a' (Fin.castAdd S.ordinaryDimension i) *
              (if 0 < additiveSlowWeight S.slow i then
                (Real.rpow R (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)‖ =
            ‖fun i : Fin (S.slow.count + 1) =>
              x.2.2 (Fin.castAdd S.ordinaryDimension i) *
                (if 0 < additiveSlowWeight S.slow i then
                  (Real.rpow R (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)‖ / ε := hnorm
        _ < L.profileRadius := hdiv
    · have hordinary :
          (fun i : Fin S.ordinaryDimension =>
            a' (Fin.natAdd (S.slow.count + 1) i)) =
          (fun i : Fin S.ordinaryDimension =>
            x.2.2 (Fin.natAdd (S.slow.count + 1) i)) := by
        funext i
        change (Fin.append _ _) (Fin.natAdd _ i) = _
        rw [Fin.append_right]
      have hordinarySub :
          (fun i : Fin S.ordinaryDimension =>
            a' (Fin.natAdd (S.slow.count + 1) i)) - complexify S.parameterCenter =
          (fun i : Fin S.ordinaryDimension =>
            x.2.2 (Fin.natAdd (S.slow.count + 1) i)) -
              complexify S.parameterCenter := by
        exact congrArg (fun f : Fin S.ordinaryDimension → ℂ =>
          f - complexify S.parameterCenter) hordinary
      calc
        _ = ‖(fun i : Fin S.ordinaryDimension =>
            x.2.2 (Fin.natAdd (S.slow.count + 1) i)) -
              complexify S.parameterCenter‖ := congrArg norm hordinarySub
        _ < L.parameterRadius := ha'box.2.trans_le hparameterRadius
  let x' : AdditiveLateralPoint S := (x.1, x.2.1, a')
  have hx' : x' ∈ additiveAParameterDomain L.geometry S L.profileRadius
      L.parameterRadius upper q R := ⟨hz, hw, haRescaled⟩
  have hroom' := L.profile_room upper q R x' hq hR hx'
  have hprofiles : lateralSlowProfiles L.geometry S.slow upper q R x =
      (ε : ℂ) • lateralSlowProfiles L.geometry S.slow upper q R x' := by
    funext i
    simp [lateralSlowProfiles, x', a', hε0.ne', mul_assoc]
  have hprofileNorm : ‖lateralSlowProfiles L.geometry S.slow upper q R x‖ =
      ε * ‖lateralSlowProfiles L.geometry S.slow upper q R x'‖ := by
    calc
      ‖lateralSlowProfiles L.geometry S.slow upper q R x‖ =
          ‖(ε : ℂ) • lateralSlowProfiles L.geometry S.slow upper q R x'‖ :=
            congrArg norm hprofiles
      _ = ‖(ε : ℂ)‖ * ‖lateralSlowProfiles L.geometry S.slow upper q R x'‖ := norm_smul _ _
      _ = ε * ‖lateralSlowProfiles L.geometry S.slow upper q R x'‖ := by
            simp [Real.norm_eq_abs, abs_of_pos hε0]
  have hsmallProfiles :
      ‖lateralSlowProfiles L.geometry S.slow upper q R x‖ <
        ε * min S.profileRadius (1 / 4) := by
    rw [hprofileNorm]
    exact mul_lt_mul_of_pos_left hroom' hε0
  refine ⟨?_, ?_⟩
  · exact ⟨hz, hw, haFull⟩
  · change
      ‖fun i : Fin (S.slow.count + 1) =>
          lateralFormalArguments L.geometry S upper q R x
            (Fin.castAdd S.ordinaryDimension i)‖ <
        ε * min S.profileRadius (1 / 4) ∧
      ‖(fun i : Fin S.ordinaryDimension =>
          lateralFormalArguments L.geometry S upper q R x
            (Fin.natAdd (S.slow.count + 1) i)) -
        complexify S.parameterCenter‖ < ε * L.parameterRadius
    constructor
    · have hformalProfile :
          (fun i : Fin (S.slow.count + 1) =>
            lateralFormalArguments L.geometry S upper q R x
              (Fin.castAdd S.ordinaryDimension i)) =
          lateralSlowProfiles L.geometry S.slow upper q R x := by
        funext i
        change (Fin.append _ _) (Fin.castAdd _ i) = _
        rw [Fin.append_left]
      rw [hformalProfile]
      exact hsmallProfiles
    · have hformalOrdinary :
          (fun i : Fin S.ordinaryDimension =>
            lateralFormalArguments L.geometry S upper q R x
              (Fin.natAdd (S.slow.count + 1) i)) =
          (fun i : Fin S.ordinaryDimension =>
            x.2.2 (Fin.natAdd (S.slow.count + 1) i)) := by
        funext i
        change (Fin.append _ _) (Fin.natAdd _ i) = _
        rw [Fin.append_right]
      have hformalOrdinarySub :
          (fun i : Fin S.ordinaryDimension =>
            lateralFormalArguments L.geometry S upper q R x
              (Fin.natAdd (S.slow.count + 1) i)) - complexify S.parameterCenter =
          (fun i : Fin S.ordinaryDimension =>
            x.2.2 (Fin.natAdd (S.slow.count + 1) i)) -
              complexify S.parameterCenter := by
        exact congrArg (fun f : Fin S.ordinaryDimension → ℂ =>
          f - complexify S.parameterCenter) hformalOrdinary
      calc
        _ = ‖(fun i : Fin S.ordinaryDimension =>
            x.2.2 (Fin.natAdd (S.slow.count + 1) i)) -
              complexify S.parameterCenter‖ := congrArg norm hformalOrdinarySub
        _ < ε * L.parameterRadius := ha'box.2

end Hilbert16.AdditiveA
