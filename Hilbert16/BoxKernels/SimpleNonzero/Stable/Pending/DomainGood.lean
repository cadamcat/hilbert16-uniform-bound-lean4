import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.AdditiveKernel.Room
import Hilbert16.BoxKernels.SimpleNonzero.AdditiveRoom
import Hilbert16.BoxKernels.SimpleNonzero.Form
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Center
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Pending.ActionRoom
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Pending.ProfileBound
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.TerminalModels.BoundedActionField
import Hilbert16.TerminalModels.ComplexActionField
import Hilbert16.TerminalModels.ComplexActionProfiles
import Hilbert16.TerminalModels.ComplexActionTime
import Hilbert16.TerminalModels.StableRealField
noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.TerminalAnnuli Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε}

/- Proof sketch. Let `ρ = stParamR Fm hlam ≤ 1/64`, `E = addExpSum (nonzeroSlow N hlam)`,
`R = Fm.radius`. Each coordinate of `stParamC x` is within `ρ` of the corresponding coordinate of
`complexify C.pt` (`norm_le_pi_norm`); unfold `StCenter.pt`, `slowActionParameter`,
`slowActionControl`, `slowActionAmplitude`, `slowActionOrdinary` (indices: `δ` at
`Fin.natAdd (k + (r+1)) 0`, `M` at `Fin.natAdd (k + (r+1)) 1` of the parameter block, which is
`Fin.natAdd 2` of `x`). So `‖δ‖ < 1/32 + 1/64 < 1/16` (`C.hδ0`), `‖M - M0‖ < 1/16`, and the
time `t'` of `slowComplexActionArgument rev x` (`t` or `1 - t`) is within `1/32` of `[0, 1]`
(use `1 - s`). `complex_action_room C.hM0` gives the profile domain and the bounds; with
`complex_action_profile_bound` and `nzExp_abs_le`, every profile factor has norm `≤ exp E`.
First conjunct: `slowComplexActionDomain` = profile domain ∧ the source argument in
`Fm.remA.domain`; apply `Fm.remA_room x₀ hx₀` with `x₀` from `C.hω0`: the ordinary block is
within `ρ + R/2 ≤ R/4 + R/2 < R` of `complexify` of the realized block (`ρ ≤ R/(4 exp E) ≤ R/4`,
`norm_complexify_sub`); the profile block `amp_j * factor_j` has norm
`≤ (‖χ0‖ + ρ) exp E ≤ R/4 + R/4 < R` (`C.hχ0`, `pi_norm_lt_iff`); the state has norm `< R/2`.
Second: `‖actionOrientation rev‖ = 1`, coefficient `≤ 16`, `‖Fm.remA.value _‖ ≤ Fm.remA.bound`
(`Fm.remA.bounded`); `norm_mul`, `mul_le_mul`. -/
/-- The complex room of an explicit stable spec lies in the domain of the
holomorphic forcing, where the forcing is bounded by `16` times the bound of
the remainder. -/
theorem stDom_good (Fm : SimpleNonzeroForm N) (hlam : N.clockPower ≠ 0) (rev : Bool)
    (C : StCenter Fm hlam) {x : ComplexSpace (2 + StDim N)} (hx : x ∈ stDom Fm hlam C.pt) :
    x ∈ slowComplexActionDomain rev (nzExp N hlam) Fm.remA ∧
      ‖slowComplexActionForcing rev (nzExp N hlam) Fm.remA x‖ ≤ 16 * Fm.remA.bound := by
  change (∃ s ∈ Icc (0 : ℝ) 1,
      ‖slowActionTime (a := N.factor.ordinaryCount) (n := N.profiles.count + 1) x - (s : ℂ)‖ <
        1 / 32) ∧
      ‖slowActionState (a := N.factor.ordinaryCount) (n := N.profiles.count + 1) x‖ < Fm.radius / 2 ∧
      ‖stParamC x - complexify C.pt‖ < stParamR Fm hlam at hx
  rcases hx with ⟨htime, hstate, hparam⟩
  let ρ := stParamR Fm hlam
  let E := addExpSum (nonzeroSlow N hlam)
  let r := nzExp N hlam
  have hρpos : 0 < ρ := stParamR_pos Fm hlam
  have hρ64 : ρ ≤ 1 / 64 := min_le_left _ _
  have hρradius : ρ ≤ Fm.radius / (4 * Real.exp E) := min_le_right _ _
  have hδ : ‖slowActionControl x 0 - (C.δ0 : ℂ)‖ < ρ := by
    have hc := (norm_le_pi_norm (stParamC x - complexify C.pt)
      (Fin.natAdd (N.factor.ordinaryCount + (N.profiles.count + 1)) (0 : Fin 2))).trans_lt hparam
    simpa [ρ, complexify, stParamC, StCenter.pt, slowActionParameter, slowActionControl] using hc
  have hM : ‖slowActionControl x 1 - (C.M0 : ℂ)‖ < ρ := by
    have hc := (norm_le_pi_norm (stParamC x - complexify C.pt)
      (Fin.natAdd (N.factor.ordinaryCount + (N.profiles.count + 1)) (1 : Fin 2))).trans_lt hparam
    simpa [ρ, complexify, stParamC, StCenter.pt, slowActionParameter, slowActionControl] using hc
  have hOrdCoord (j : Fin N.factor.ordinaryCount) :
      ‖slowActionOrdinary x j - (C.ω0 j : ℂ)‖ < ρ := by
    have hc := (norm_le_pi_norm (stParamC x - complexify C.pt)
      (Fin.castAdd 2 (Fin.castAdd (N.profiles.count + 1) j))).trans_lt hparam
    simpa [ρ, complexify, stParamC, StCenter.pt, slowActionParameter, slowActionOrdinary] using hc
  have hAmpCoord (j : Fin (N.profiles.count + 1)) :
      ‖slowActionAmplitude x j - (C.χ0 j : ℂ)‖ < ρ := by
    have hc := (norm_le_pi_norm (stParamC x - complexify C.pt)
      (Fin.castAdd 2 (Fin.natAdd N.factor.ordinaryCount j))).trans_lt hparam
    simpa [ρ, complexify, stParamC, StCenter.pt, slowActionParameter, slowActionAmplitude] using hc
  have hOrd : ‖slowActionOrdinary x - complexify C.ω0‖ < ρ := by
    rw [pi_norm_lt_iff hρpos]
    intro j
    simpa [complexify] using hOrdCoord j
  have hAmpDiff : ‖slowActionAmplitude x - complexify C.χ0‖ < ρ := by
    rw [pi_norm_lt_iff hρpos]
    intro j
    simpa [complexify] using hAmpCoord j
  have hAmp : ‖slowActionAmplitude x‖ ≤ ‖C.χ0‖ + ρ := by
    have heq : slowActionAmplitude x =
        (slowActionAmplitude x - complexify C.χ0) + complexify C.χ0 := by
      ext j
      simp
    rw [heq]
    calc
      ‖(slowActionAmplitude x - complexify C.χ0) + complexify C.χ0‖ ≤
          ‖slowActionAmplitude x - complexify C.χ0‖ + ‖complexify C.χ0‖ := norm_add_le _ _
      _ = ‖slowActionAmplitude x - complexify C.χ0‖ + ‖C.χ0‖ := by
        rw [Hilbert16.TerminalModels.norm_complexify]
      _ ≤ ρ + ‖C.χ0‖ := add_le_add hAmpDiff.le le_rfl
      _ = ‖C.χ0‖ + ρ := by ring
  have hδsmall : ‖slowActionControl x 0‖ < 1 / 16 := by
    have hcenter : ‖(C.δ0 : ℂ)‖ ≤ 1 / 32 := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using C.hδ0
    have heq : slowActionControl x 0 =
        (slowActionControl x 0 - (C.δ0 : ℂ)) + (C.δ0 : ℂ) := by ring
    rw [heq]
    calc
      ‖(slowActionControl x 0 - (C.δ0 : ℂ)) + (C.δ0 : ℂ)‖ ≤
          ‖slowActionControl x 0 - (C.δ0 : ℂ)‖ + ‖(C.δ0 : ℂ)‖ := norm_add_le _ _
      _ < ρ + 1 / 32 := add_lt_add_of_lt_of_le hδ hcenter
      _ ≤ 1 / 64 + 1 / 32 := add_le_add hρ64 le_rfl
      _ < 1 / 16 := by norm_num
  have htimeArg : ∃ s ∈ Icc (0 : ℝ) 1,
      ‖(if rev then 1 - slowActionTime x else slowActionTime x) - (s : ℂ)‖ < 1 / 32 := by
    rcases htime with ⟨s, hs, hts⟩
    cases rev
    · exact ⟨s, hs, by simpa only [Bool.false_eq_true, ite_false] using hts⟩
    · refine ⟨1 - s, ?_, ?_⟩
      · constructor <;> simp only [mem_Icc] at hs ⊢ <;> linarith
      · have heq : (1 : ℂ) - slowActionTime x - ((1 - s : ℝ) : ℂ) =
            - (slowActionTime x - (s : ℂ)) := by push_cast; ring
        have htsRev : ‖(1 : ℂ) - slowActionTime x - ((1 - s : ℝ) : ℂ)‖ < 1 / 32 := by
          rw [heq, norm_neg]
          exact hts
        simpa using htsRev
  have hMsmall : ‖slowActionControl x 1 - (C.M0 : ℂ)‖ < 1 / 16 := by
    exact lt_of_lt_of_le hM (by linarith [hρ64])
  have hroom := complex_action_room (M0 := C.M0) C.hM0 hδsmall hMsmall htimeArg
  have hE0 : 0 ≤ E := addExpSum_nonneg (nonzeroSlow N hlam)
  have hexpPos : 0 < Real.exp E := Real.exp_pos E
  have hexpOne : 1 ≤ Real.exp E := Real.one_le_exp hE0
  have hρexp : ρ * Real.exp E ≤ Fm.radius / 4 := by
    calc
      ρ * Real.exp E ≤ (Fm.radius / (4 * Real.exp E)) * Real.exp E :=
        mul_le_mul_of_nonneg_right hρradius hexpPos.le
      _ = Fm.radius / 4 := by field_simp
  have hρradius4 : ρ ≤ Fm.radius / 4 := by
    calc
      ρ = ρ * 1 := by ring
      _ ≤ ρ * Real.exp E := mul_le_mul_of_nonneg_left hexpOne hρpos.le
      _ ≤ Fm.radius / 4 := hρexp
  have hprofileBound : (‖C.χ0‖ + ρ) * Real.exp E ≤ Fm.radius / 2 := by
    calc
      (‖C.χ0‖ + ρ) * Real.exp E = ‖C.χ0‖ * Real.exp E + ρ * Real.exp E := by ring
      _ ≤ Fm.radius / 4 + Fm.radius / 4 := add_le_add C.hχ0 hρexp
      _ = Fm.radius / 2 := by ring
  have hfactor (j : Fin (N.profiles.count + 1)) :
      ‖(if r j ≤ 0 then complexActionStartProfile (r j)
            (slowComplexActionArgument rev x) else
          complexActionEndProfile (r j) (slowComplexActionArgument rev x))‖ ≤
        Real.exp |r j| := by
    have hb := complex_action_profile_bound (w := slowComplexActionArgument rev x)
      hroom.1 hroom.2.2.1 hroom.2.2.2 (r j)
    split_ifs with he
    · exact hb.1 he
    · exact hb.2 (lt_of_not_ge he)
  have hprofileNorm : ‖slowComplexActionProfiles rev r x‖ ≤
      (‖C.χ0‖ + ρ) * Real.exp E := by
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (‖C.χ0‖ + ρ) * Real.exp E)).2
    intro j
    change ‖slowActionAmplitude x j *
      (if r j ≤ 0 then complexActionStartProfile (r j) (slowComplexActionArgument rev x) else
        complexActionEndProfile (r j) (slowComplexActionArgument rev x))‖ ≤ _
    rw [norm_mul]
    have hfactorE : ‖(if r j ≤ 0 then complexActionStartProfile (r j)
          (slowComplexActionArgument rev x) else
        complexActionEndProfile (r j) (slowComplexActionArgument rev x))‖ ≤ Real.exp E :=
      (hfactor j).trans (Real.exp_le_exp.mpr (nzExp_abs_le hlam j))
    calc
      ‖slowActionAmplitude x j‖ *
          ‖(if r j ≤ 0 then complexActionStartProfile (r j) (slowComplexActionArgument rev x) else
            complexActionEndProfile (r j) (slowComplexActionArgument rev x))‖ ≤
          ‖slowActionAmplitude x‖ *
            ‖(if r j ≤ 0 then complexActionStartProfile (r j) (slowComplexActionArgument rev x) else
              complexActionEndProfile (r j) (slowComplexActionArgument rev x))‖ :=
        mul_le_mul_of_nonneg_right (norm_le_pi_norm (slowActionAmplitude x) j) (norm_nonneg _)
      _ ≤ (‖C.χ0‖ + ρ) *
          ‖(if r j ≤ 0 then complexActionStartProfile (r j) (slowComplexActionArgument rev x) else
            complexActionEndProfile (r j) (slowComplexActionArgument rev x))‖ :=
        mul_le_mul_of_nonneg_right hAmp (norm_nonneg _)
      _ ≤ (‖C.χ0‖ + ρ) * Real.exp E :=
        mul_le_mul_of_nonneg_left hfactorE (by positivity)
  have hprofileSmall : ‖slowComplexActionProfiles rev r x‖ < Fm.radius := by
    calc
      ‖slowComplexActionProfiles rev r x‖ ≤ (‖C.χ0‖ + ρ) * Real.exp E := hprofileNorm
      _ ≤ Fm.radius / 2 := hprofileBound
      _ < Fm.radius := by linarith [Fm.radius_positive]
  rcases C.hω0 with ⟨x₀, hx₀, hω0⟩
  let w := slowComplexSourceArgument rev r x
  have hω0C : ‖complexify C.ω0 -
      complexify (N.factor.ordinary (fun i => x₀ (Fin.castAdd 2 i)))‖ < Fm.radius / 2 := by
    have heq : complexify C.ω0 -
        complexify (N.factor.ordinary (fun i => x₀ (Fin.castAdd 2 i))) =
          complexify (C.ω0 - N.factor.ordinary (fun i => x₀ (Fin.castAdd 2 i))) := by
      ext j
      simp [complexify]
    rw [heq, Hilbert16.TerminalModels.norm_complexify]
    exact hω0
  have hordinary : ‖argOrdC w -
      complexify (N.factor.ordinary (fun i => x₀ (Fin.castAdd 2 i)))‖ < Fm.radius := by
    have harg : argOrdC w = slowActionOrdinary x := by
      funext j
      simp [w, slowComplexSourceArgument, slowActionOrdinary, argOrdC]
    rw [harg]
    have heq : slowActionOrdinary x -
        complexify (N.factor.ordinary (fun i => x₀ (Fin.castAdd 2 i))) =
          (slowActionOrdinary x - complexify C.ω0) +
            (complexify C.ω0 - complexify (N.factor.ordinary (fun i => x₀ (Fin.castAdd 2 i)))) := by
      abel
    rw [heq]
    calc
      ‖(slowActionOrdinary x - complexify C.ω0) +
          (complexify C.ω0 - complexify (N.factor.ordinary (fun i => x₀ (Fin.castAdd 2 i))))‖ ≤
          ‖slowActionOrdinary x - complexify C.ω0‖ +
            ‖complexify C.ω0 - complexify (N.factor.ordinary (fun i => x₀ (Fin.castAdd 2 i)))‖ :=
        norm_add_le _ _
      _ < ρ + Fm.radius / 2 := add_lt_add hOrd hω0C
      _ ≤ Fm.radius / 4 + Fm.radius / 2 := add_le_add hρradius4 le_rfl
      _ < Fm.radius := by linarith [Fm.radius_positive]
  have hstateSmall : ‖w (Fin.last (N.factor.ordinaryCount + (N.profiles.count + 1)))‖ < Fm.radius := by
    have heq : w (Fin.last (N.factor.ordinaryCount + (N.profiles.count + 1))) =
        slowActionState x := by
      have hl : (Fin.last (N.factor.ordinaryCount + (N.profiles.count + 1)) :
          Fin (N.factor.ordinaryCount + (N.profiles.count + 1) + 1)) =
          Fin.natAdd (N.factor.ordinaryCount + (N.profiles.count + 1)) (0 : Fin 1) := rfl
      rw [hl]
      simp [w, slowComplexSourceArgument, slowActionState, Fin.append_right]
    rw [heq]
    exact lt_trans hstate (by linarith [Fm.radius_positive])
  have hsource : w ∈ Fm.remA.domain := by
    apply Fm.remA_room x₀ hx₀
    · exact hordinary
    · have harg : argProfC w = slowComplexActionProfiles rev r x := by
        funext j
        simp [w, slowComplexSourceArgument, argProfC]
      rw [harg]
      exact hprofileSmall
    · exact hstateSmall
  have hdom : x ∈ slowComplexActionDomain rev r Fm.remA := by
    change slowComplexActionArgument rev x ∈ complexActionProfileDomain ∧
      slowComplexSourceArgument rev r x ∈ Fm.remA.domain
    exact ⟨hroom.1, hsource⟩
  refine ⟨hdom, ?_⟩
  rw [slowComplexActionForcing]
  have horientation : ‖(actionOrientation rev : ℂ)‖ = 1 := by
    cases rev <;> simp [actionOrientation, Complex.norm_real]
  have hcoeff : ‖complexActionForcingCoefficient (slowComplexActionArgument rev x)‖ ≤ 16 :=
    hroom.2.1
  have hvalue : ‖Fm.remA.value (slowComplexSourceArgument rev (nzExp N hlam) x)‖ ≤
      Fm.remA.bound := Fm.remA.bounded _ hsource
  rw [norm_mul, norm_mul, horientation]
  calc
    1 * ‖complexActionForcingCoefficient (slowComplexActionArgument rev x)‖ *
        ‖Fm.remA.value (slowComplexSourceArgument rev (nzExp N hlam) x)‖ =
        ‖complexActionForcingCoefficient (slowComplexActionArgument rev x)‖ *
          ‖Fm.remA.value (slowComplexSourceArgument rev (nzExp N hlam) x)‖ := by ring
    _ ≤ 16 * ‖Fm.remA.value (slowComplexSourceArgument rev (nzExp N hlam) x)‖ :=
        mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
    _ ≤ 16 * Fm.remA.bound := mul_le_mul_of_nonneg_left hvalue (by norm_num)

end Hilbert16.BoxKernels
