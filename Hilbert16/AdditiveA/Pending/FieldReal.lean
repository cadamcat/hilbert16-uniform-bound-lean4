import Hilbert16.AdditiveA.PassageDefs
import Hilbert16.AdditiveA.Pending.PrincipalEquation
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-! # The principal field is real on real arguments -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint

variable {S : AdditiveASpec}

private theorem complexify_append {m n : ℕ} (A : Space m) (B : Space n) :
    complexify (Fin.append A B) = Fin.append (complexify A) (complexify B) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [complexify, Fin.append_left, Fin.append_right]

/- Proof sketch. Rewrite the profile slot with `principalSlowProfiles_real hq hQ hw χ`; then
`principalArguments S q Q w (complexify χ) (complexify η) y = complexify X` with
`X = Fin.append (Fin.append (slowProfiles S.slow q Q w χ) (fun _ => y)) η`
(`funext i`, `Fin.addCases` twice, `Fin.append_left`, `Fin.append_right`, `complexify`).
`complexify X ∈ S.field.domain` by `S.larger_room` (`hX`, `‖(y : ℂ)‖ = |y|`, `hη`), so
`(S.field.value (complexify X)).im = 0` by `S.field.real_values`; with
`realValue X = (S.field.value (complexify X)).re` conclude by `Complex.ext`. -/
/-- On real clocks, endpoint value, amplitudes, parameters and state inside the
field rooms, the principal field value is the real field value.
Source: `06-additive.tex:28–61`. -/
theorem principalField_real {q Q w : ℝ} (hq : 0 < q) (hQ : 0 < Q) (hw : 0 < w)
    (χ : Space S.slow.count) (η : Space S.ordinaryDimension) (y : ℝ)
    (hX : ‖principalSlowProfiles S q Q w (complexify χ)‖ < S.profileRadius)
    (hy : |y| < S.stateRadius)
    (hη : ‖complexify η - complexify S.parameterCenter‖ < S.parameterRadius) :
    S.field.value (principalArguments S q Q w (complexify χ) (complexify η) y) =
      (S.field.realValue (Fin.append (Fin.append (slowProfiles S.slow q Q w χ)
        (fun _ : Fin 1 => y)) η) : ℂ) := by
  let X : Space (S.slow.count + 1 + S.ordinaryDimension) :=
    Fin.append (Fin.append (slowProfiles S.slow q Q w χ)
      (fun _ : Fin 1 => y)) η
  have hprofile : ‖complexify (slowProfiles S.slow q Q w χ)‖ < S.profileRadius := by
    simpa only [principalSlowProfiles_real hq hQ hw χ] using hX
  have hstate : ‖(y : ℂ)‖ < S.stateRadius := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hy
  have hroom := S.larger_room (complexify (slowProfiles S.slow q Q w χ))
    (y : ℂ) (complexify η) hprofile hstate hη
  have hargs :
      principalArguments S q Q w (complexify χ) (complexify η) (y : ℂ) = complexify X := by
    change Fin.append
        (Fin.append (principalSlowProfiles S q Q w (complexify χ))
          (fun _ : Fin 1 => (y : ℂ))) (complexify η) =
        complexify (Fin.append (Fin.append (slowProfiles S.slow q Q w χ)
          (fun _ : Fin 1 => y)) η)
    rw [principalSlowProfiles_real hq hQ hw χ]
    have hstateArgs : complexify (fun _ : Fin 1 => y) =
        (fun _ : Fin 1 => (y : ℂ)) := by
      funext i
      rfl
    rw [← hstateArgs, ← complexify_append, ← complexify_append]
  have hdomain : complexify X ∈ S.field.domain := by
    rw [← hargs]
    simpa only [principalArguments, principalSlowProfiles_real hq hQ hw χ] using hroom
  have himaginary : (S.field.value (complexify X)).im = 0 :=
    S.field.real_values X hdomain
  have hvalue : (S.field.realValue X : ℂ) = S.field.value (complexify X) := by
    apply Complex.ext
    · rfl
    · simp only [BoundedAnalyticField.realValue, Complex.ofReal_im]
      exact himaginary.symm
  rw [hargs]
  exact hvalue.symm

end Hilbert16.AdditiveA
