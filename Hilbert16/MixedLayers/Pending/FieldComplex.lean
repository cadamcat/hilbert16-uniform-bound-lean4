import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Pending.ProfileNorm
/-!
# The kernel field of a mixed certificate in complex form
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem mixedFieldComplexifyNorm {n : ℕ} (x : Space n) :
    ‖complexify x‖ = ‖x‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
    intro j
    simpa only [complexify, Complex.norm_real] using norm_le_pi_norm x j
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (complexify x))).mpr
    intro j
    simpa only [complexify, Complex.norm_real] using norm_le_pi_norm (complexify x) j

private theorem mixedFieldComplexifyAppend {m n : ℕ} (A : Space m) (B : Space n) :
    complexify (Fin.append A B) = Fin.append (complexify A) (complexify B) := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;>
    simp only [complexify, Fin.append_left, Fin.append_right]

private theorem mixedFieldComplexifyProfileNorm (R : MixedRateList) {L W t : ℝ}
    (hL : 0 < L) (hr : ∀ j, 0 < R.rate (W / L) j) (ht : 0 ≤ t)
    (e : Space R.count) :
    ‖complexify (mixedProfiles R L W t e)‖ ≤ ‖e‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg e)).mpr
  intro j
  simp only [complexify, mixedProfiles, Complex.norm_real, Real.norm_eq_abs]
  have he : |e j| ≤ ‖e‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm e j
  have harg : 0 ≤ R.rate (W / L) j * L * t :=
    mul_nonneg (mul_nonneg (le_of_lt (hr j)) hL.le) ht
  have hneg : -R.rate (W / L) j * L * t ≤ 0 := by
    calc
      -R.rate (W / L) j * L * t = -(R.rate (W / L) j * L * t) := by ring
      _ ≤ 0 := neg_nonpos.mpr harg
  have hexp : Real.exp (-R.rate (W / L) j * L * t) ≤ 1 :=
    (Real.exp_le_one_iff).2 hneg
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    |e j| * Real.exp (-R.rate (W / L) j * L * t) ≤
        ‖e‖ * Real.exp (-R.rate (W / L) j * L * t) :=
      mul_le_mul_of_nonneg_right he (Real.exp_nonneg _)
    _ ≤ ‖e‖ * 1 := mul_le_mul_of_nonneg_left hexp (norm_nonneg e)
    _ = ‖e‖ := by ring

/- Proof sketch. `K.solution_room` gives `(x, t, u t) ∈ K.stateDomain`; apply
`C.field_identity` and rewrite the layout with `hlay`. Admission (`(C.admitted x).mp hx`, with
`hlay`) gives `0 < L`, positive rates, `‖e‖, ‖d‖ < C.amplitude < S.profileRadius`,
`‖η - parameterCenter‖ < C.parameterSlack < S.parameterRadius`; `C.trajectory_room` gives
`|u t - stateCenter| < S.stateRadius`. The coordinatewise exponential bound and the sup norm
put the complexified profiles inside `S.field.domain` via `S.larger_room`; complexification
preserves the profile and parameter norms. The coordinatewise cast of the real
`Fin.append` point is the `Fin.append` of the complexified parts (`funext`,
`Fin.addCases`, `Fin.append_left`, `Fin.append_right`), so `S.field.real_values` gives
`(S.field.realValue X : ℂ) = S.field.value (complexify X)` (`Complex.ext`: real part by
definition, imaginary part `0`). Push the casts through `if`, `*`, `+` (`push_cast`). -/
/-- At every time of `[0,1]` the real kernel field of a mixed certificate along the actual
solution is the complex field at the complexified profiles. -/
theorem mixedKernel_field_complex (S : MixedSpec) {a : ℕ} {K : ScalarKernel a}
    (C : MixedCertificate K S) {x : Space a} (hx : x ∈ K.domain) {L W : ℝ}
    {e : Space S.left.count} {d : Space S.right.count} {z : ℝ} {η : Space S.ordinaryDimension}
    (hlay : C.layout x = (L, W, e, d, z, η)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((K.field (x, t, K.solution x t) : ℝ) : ℂ) =
      (if S.damped then -(W : ℂ) * (K.solution x t : ℂ) else 0) +
        (L : ℂ) * S.field.value (Fin.append (Fin.append (Fin.append
          (complexify (mixedProfiles S.left L W t e))
          (complexify (mixedProfiles S.right L W (1 - t) d)))
            (fun _ : Fin 1 => (K.solution x t : ℂ))) (complexify η)) := by
  have hstate := K.solution_room x hx t ht
  have hfield := C.field_identity x t (K.solution x t) hstate hx
  simp only [hlay] at hfield
  have hadm := (C.admitted x).mp hx
  rcases hadm with ⟨hL, hW, _, hrl, hrr, _, _, he, hd, hz, hη⟩
  have hlayL : (C.layout x).1 = L :=
    congrArg (fun q : MixedArguments S.left.count S.right.count S.ordinaryDimension => q.1) hlay
  have hlayW : (C.layout x).2.1 = W :=
    congrArg (fun q : MixedArguments S.left.count S.right.count S.ordinaryDimension => q.2.1) hlay
  have hlayE : (C.layout x).2.2.1 = e :=
    congrArg (fun q : MixedArguments S.left.count S.right.count S.ordinaryDimension => q.2.2.1) hlay
  have hlayD : (C.layout x).2.2.2.1 = d :=
    congrArg (fun q : MixedArguments S.left.count S.right.count S.ordinaryDimension => q.2.2.2.1) hlay
  have hlayη : (C.layout x).2.2.2.2.2 = η :=
    congrArg (fun q : MixedArguments S.left.count S.right.count S.ordinaryDimension => q.2.2.2.2.2) hlay
  have hL' : 0 < L := by rw [← hlayL]; exact hL
  have hrl' : ∀ j, 0 < S.left.rate (W / L) j := by
    intro j
    rw [← hlayW, ← hlayL]
    exact hrl j
  have hrr' : ∀ j, 0 < S.right.rate (W / L) j := by
    intro j
    rw [← hlayW, ← hlayL]
    exact hrr j
  have he' : ‖e‖ < C.amplitude := by rw [← hlayE]; exact he
  have hd' : ‖d‖ < C.amplitude := by rw [← hlayD]; exact hd
  have hηbound : ‖η - S.parameterCenter‖ < C.parameterSlack := by
    rw [← hlayη]
    exact hη
  have hEt := mixedFieldComplexifyProfileNorm S.left hL' hrl' ht.1 e
  have hHt := mixedFieldComplexifyProfileNorm S.right hL' hrr' (sub_nonneg.mpr ht.2) d
  have hE : ‖complexify (mixedProfiles S.left L W t e)‖ < S.profileRadius := by
    exact lt_of_le_of_lt hEt (lt_trans he' C.amplitude_small)
  have hH : ‖complexify (mixedProfiles S.right L W (1 - t) d)‖ < S.profileRadius := by
    exact lt_of_le_of_lt hHt (lt_trans hd' C.amplitude_small)
  have hstate' : ‖(K.solution x t : ℂ) - (S.stateCenter : ℂ)‖ < S.stateRadius := by
    simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using
      C.trajectory_room x hx t ht
  have hη' : ‖complexify η - complexify S.parameterCenter‖ < S.parameterRadius := by
    have hsub : complexify (η - S.parameterCenter) =
        complexify η - complexify S.parameterCenter := by
      funext j
      simp [complexify]
    rw [← hsub]
    rw [mixedFieldComplexifyNorm]
    exact lt_trans hηbound C.parameterSlack_small
  have hstateAppend : complexify (fun _ : Fin 1 => K.solution x t) =
      (fun _ : Fin 1 => (K.solution x t : ℂ)) := by
    funext i
    rfl
  have hargs : complexify (Fin.append (Fin.append (Fin.append
        (mixedProfiles S.left L W t e) (mixedProfiles S.right L W (1 - t) d))
          (fun _ : Fin 1 => K.solution x t)) η) =
      Fin.append (Fin.append (Fin.append
        (complexify (mixedProfiles S.left L W t e))
        (complexify (mixedProfiles S.right L W (1 - t) d)))
            (fun _ : Fin 1 => (K.solution x t : ℂ))) (complexify η) := by
    simp only [mixedFieldComplexifyAppend, hstateAppend]
  have hdomain := S.larger_room
    (complexify (mixedProfiles S.left L W t e))
    (complexify (mixedProfiles S.right L W (1 - t) d))
    (K.solution x t : ℂ) (complexify η) hE hH hstate' hη'
  have hdomainReal : complexify (Fin.append (Fin.append (Fin.append
      (mixedProfiles S.left L W t e) (mixedProfiles S.right L W (1 - t) d))
        (fun _ : Fin 1 => K.solution x t)) η) ∈ S.field.domain := by
    change complexify (Fin.append (Fin.append (Fin.append
      (mixedProfiles S.left L W t e) (mixedProfiles S.right L W (1 - t) d))
        (fun _ : Fin 1 => K.solution x t)) η) ∈ S.field.domain
    rw [hargs]
    exact hdomain
  have hreal := S.field.real_values
    (Fin.append (Fin.append (Fin.append
      (mixedProfiles S.left L W t e) (mixedProfiles S.right L W (1 - t) d))
        (fun _ : Fin 1 => K.solution x t)) η) hdomainReal
  have hreal' : (S.field.value (complexify (Fin.append (Fin.append (Fin.append
      (mixedProfiles S.left L W t e) (mixedProfiles S.right L W (1 - t) d))
        (fun _ : Fin 1 => K.solution x t)) η))).im = 0 := hreal
  have hvalue :
      (S.field.realValue (Fin.append (Fin.append (Fin.append
        (mixedProfiles S.left L W t e) (mixedProfiles S.right L W (1 - t) d))
          (fun _ : Fin 1 => K.solution x t)) η) : ℂ) =
        S.field.value (Fin.append (Fin.append (Fin.append
          (complexify (mixedProfiles S.left L W t e))
          (complexify (mixedProfiles S.right L W (1 - t) d)))
            (fun _ : Fin 1 => (K.solution x t : ℂ))) (complexify η)) := by
    rw [← hargs]
    apply Complex.ext
    · rfl
    · simp only [BoundedAnalyticField.realValue, Complex.ofReal_im]
      exact hreal'.symm
  rw [hfield]
  push_cast
  rw [hvalue]
  split_ifs <;> push_cast <;> ring

end Hilbert16.MixedLayers
