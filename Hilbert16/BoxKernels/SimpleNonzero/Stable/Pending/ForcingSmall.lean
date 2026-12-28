import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.AdditiveKernel.Room
import Hilbert16.BoxKernels.SimpleNonzero.AdditiveRoom
import Hilbert16.BoxKernels.SimpleNonzero.Form
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Center
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Pending.ActionRoom
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Pending.DomainGood
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Pending.ProfileBound
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Spec
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.TerminalModels.BoundedActionField
import Hilbert16.TerminalModels.ComplexActionField
import Hilbert16.TerminalModels.ComplexActionProfiles
import Hilbert16.TerminalModels.ComplexActionTime
import Hilbert16.TerminalModels.StableKernel
import Hilbert16.TerminalModels.StableRealField
noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.TerminalAnnuli Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε}

private theorem complexify_append {m n : ℕ} (u : Space m) (v : Space n) :
    complexify (Fin.append u v) = Fin.append (complexify u) (complexify v) := by
  ext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    simp only [complexify, Fin.append_left, Fin.append_right]

private theorem complexify_const1 (c : ℝ) :
    complexify (fun _ : Fin 1 => c) = fun _ : Fin 1 => (c : ℂ) := by
  ext i
  simp [complexify]

/-- Schwarz bound for the additive remainder in the profile block. -/
private theorem remA_profile_small (Fm : SimpleNonzeroForm N) {x : Space (a + 2)} (hx : x ∈ Fm.supp)
    {w : ComplexSpace (N.factor.ordinaryCount + (N.profiles.count + 1) + 1)}
    (hω : ‖argOrdC w - complexify (N.factor.ordinary (fun i => x (Fin.castAdd 2 i)))‖ < Fm.radius)
    (hY : ‖argProfC w‖ ≤ Fm.radius / 2) (hv : ‖w (Fin.last _)‖ < Fm.radius) :
    ‖Fm.remA.value w‖ ≤ 2 * Fm.remA.bound * ‖argProfC w‖ / Fm.radius := by
  by_cases hY0 : argProfC w = 0
  · have hmem : w ∈ Fm.remA.domain :=
      Fm.remA_room x hx w hω (by simpa [hY0, norm_zero] using Fm.radius_positive) hv
    rw [Fm.remA_zero w hmem hY0, norm_zero, hY0, norm_zero, mul_zero, zero_div]
  have hYpos : 0 < ‖argProfC w‖ := by
    have hne : ‖argProfC w‖ ≠ 0 := by simpa [norm_eq_zero] using hY0
    exact lt_of_le_of_ne (norm_nonneg _) hne.symm
  set Y := argProfC w with hYeq
  set rad : ℝ := Fm.radius / ‖Y‖
  have hrad1 : 1 < rad := by
    dsimp only [rad]
    rw [lt_div_iff₀ hYpos]
    calc
      (1 : ℝ) * ‖Y‖ = ‖Y‖ := by ring
      _ ≤ Fm.radius / 2 := hY
      _ < Fm.radius := by linarith [Fm.radius_positive]
  let ℓ : ℂ → ComplexSpace (N.factor.ordinaryCount + (N.profiles.count + 1) + 1) :=
    fun lam => Fin.append (Fin.append (argOrdC w) (lam • Y))
      (fun _ : Fin 1 => w (Fin.last _))
  have hℓord (lam : ℂ) : argOrdC (ℓ lam) = argOrdC w := by
    funext i
    simp [ℓ, argOrdC]
  have hℓprof (lam : ℂ) : argProfC (ℓ lam) = lam • Y := by
    funext i
    simp [ℓ, argProfC]
  have hℓlast (lam : ℂ) : ℓ lam (Fin.last _) = w (Fin.last _) := by
    simp [ℓ, Fin.append_right_eq_snoc]
  have hmemLam : ∀ lam ∈ Metric.ball (0 : ℂ) rad, ℓ lam ∈ Fm.remA.domain := by
    intro lam hlam
    rw [Metric.mem_ball, dist_zero_right] at hlam
    apply Fm.remA_room x hx
    · rw [hℓord]
      exact hω
    · rw [hℓprof, norm_smul]
      calc
        ‖lam‖ * ‖Y‖ < rad * ‖Y‖ := mul_lt_mul_of_pos_right hlam hYpos
        _ = Fm.radius := by dsimp only [rad]; exact div_mul_cancel₀ _ hYpos.ne'
    · rw [hℓlast]
      exact hv
  have hℓan : ∀ lam : ℂ, AnalyticAt ℂ ℓ lam := by
    intro lam
    refine AnalyticAt.pi fun j => ?_
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp only [Fin.append_left]
        exact analyticAt_const
      · simp only [Fin.append_left, Fin.append_right, Pi.smul_apply, smul_eq_mul]
        exact analyticAt_id.mul analyticAt_const
    · simp only [Fin.append_right]
      exact analyticAt_const
  set φ : ℂ → ℂ := fun lam => Fm.remA.value (ℓ lam) with hφdef
  have h0ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) rad :=
    Metric.mem_ball_self (div_pos Fm.radius_positive hYpos)
  have hφ0 : φ 0 = 0 :=
    Fm.remA_zero (ℓ 0) (hmemLam 0 h0ball) (by rw [hℓprof, zero_smul])
  have hℓ1 : ℓ 1 = w := by
    ext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [ℓ, one_smul, Fin.append_left, argOrdC]
      · simp only [ℓ, one_smul, Fin.append_left, Fin.append_right]
        rw [hYeq]
        rfl
    · simp only [ℓ, Fin.append_right]
      fin_cases i
      rfl
  have hdiff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) rad) := by
    intro lam hlam
    exact ((Fm.remA.analytic _ (hmemLam lam hlam)).comp
      (hℓan lam)).differentiableAt.differentiableWithinAt
  have hmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) rad)
      (Metric.closedBall (φ 0) (2 * Fm.remA.bound)) := by
    intro lam hlam
    rw [Metric.mem_closedBall, dist_eq_norm, hφ0, sub_zero]
    exact (Fm.remA.bounded _ (hmemLam lam hlam)).trans
      (by linarith [Fm.remA.bound_positive])
  have h1mem : (1 : ℂ) ∈ Metric.ball (0 : ℂ) rad := by
    rw [Metric.mem_ball, dist_zero_right, norm_one]
    exact hrad1
  have hSch := Complex.dist_le_div_mul_dist_of_mapsTo_ball hdiff hmaps h1mem
  rw [hφ0, dist_zero_right, dist_zero_right, norm_one, mul_one] at hSch
  calc
    ‖Fm.remA.value w‖ = ‖φ 1‖ := by
      have hφ1 : φ 1 = Fm.remA.value (ℓ 1) := congrFun hφdef 1
      rw [hφ1, hℓ1]
    _ ≤ (2 * Fm.remA.bound) / rad := hSch
    _ = 2 * Fm.remA.bound * ‖Y‖ / Fm.radius := by
      dsimp only [rad]
      field_simp

/- Proof sketch (template: `stDom_good`, Stable/Pending/DomainGood.lean). The real value is the real
part of `slowComplexActionForcing rev (nzExp N hlam) Fm.remA` at the complexified argument
(`stableSlowArgument_room` puts it in `stDom`, `stDom_good` in the forcing domain), so its absolute value
is at most `‖actionOrientation rev‖ * ‖coefficient‖ * ‖Fm.remA.value (source)‖ ≤ 16 * ‖remA.value‖`
(`complex_action_room`; `Complex.abs_re_le_norm`). The source argument has ordinary block within `R`
of a realized block (as in `stDom_good`), state `|v| < R/2 < R`, and profile block
`χ_j · factor_j` with `‖factor_j‖ ≤ exp E` (`complex_action_profile_bound`, `nzExp_abs_le`), so its
norm is `≤ ‖stChi η‖ * exp E ≤ R/2` (`hχ`; the amplitudes of `slowComplexActionProfiles` are the
complexified `stChi η`). `remA_small` then gives `‖remA.value‖ ≤ 2 bound (‖stChi η‖ exp E) / R`. -/
/-- The real forcing of an explicit stable spec is small at small profile amplitudes. -/
theorem st_forcing_small (Fm : SimpleNonzeroForm N) (hlam : N.clockPower ≠ 0) (rev : Bool)
    (C : StCenter Fm hlam) {η : Space (StDim N)} (hη : ‖η - C.pt‖ < stParamR Fm hlam)
    (hχ : ‖stChi η‖ * Real.exp (addExpSum (nonzeroSlow N hlam)) ≤ Fm.radius / 2)
    {t v : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hv : |v| < Fm.radius / 2) :
    |(nzStableSpec Fm hlam rev C).field.realValue (stableSlowArgument η t v)| ≤
      32 * Fm.remA.bound * (‖stChi η‖ * Real.exp (addExpSum (nonzeroSlow N hlam))) /
        Fm.radius := by
  let ρ := stParamR Fm hlam
  let E := addExpSum (nonzeroSlow N hlam)
  let r := nzExp N hlam
  set x : ComplexSpace (2 + StDim N) :=
    Fin.append (Fin.append (fun _ : Fin 1 => (t : ℂ)) (fun _ : Fin 1 => (v : ℂ))) (complexify η)
  have hxeq : complexify (stableSlowArgument η t v) = x := by
    simp only [x, stableSlowArgument_nested, complexify_append, complexify_const1]
  have e1 : slowActionTime (a := N.factor.ordinaryCount) (n := N.profiles.count + 1) x = (t : ℂ) :=
    rfl
  have e2 : slowActionState (a := N.factor.ordinaryCount) (n := N.profiles.count + 1) x = (v : ℂ) :=
    rfl
  have e3 : stParamC (N := N) x = complexify η := by
    funext l
    simp only [x, stParamC]
    exact Fin.append_right _ _ l
  have hρpos : 0 < ρ := stParamR_pos Fm hlam
  have hρ64 : ρ ≤ 1 / 64 := min_le_left _ _
  have hρradius : ρ ≤ Fm.radius / (4 * Real.exp E) := min_le_right _ _
  have hparam : ‖stParamC x - complexify C.pt‖ < ρ := by
    rw [e3, Hilbert16.TerminalModels.norm_complexify_sub]
    exact hη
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
  have hOrd : ‖slowActionOrdinary x - complexify C.ω0‖ < ρ := by
    rw [pi_norm_lt_iff hρpos]
    intro j
    simpa [complexify] using hOrdCoord j
  have htime : ∃ s ∈ Icc (0 : ℝ) 1,
      ‖slowActionTime (a := N.factor.ordinaryCount) (n := N.profiles.count + 1) x - (s : ℂ)‖ <
        1 / 32 :=
    ⟨t, ht, by rw [e1, sub_self, norm_zero]; norm_num⟩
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
  have hMsmall : ‖slowActionControl x 1 - (C.M0 : ℂ)‖ < 1 / 16 :=
    lt_of_lt_of_le hM (by linarith [hρ64])
  have hroom := complex_action_room (M0 := C.M0) C.hM0 hδsmall hMsmall htimeArg
  have hroomS : slowComplexActionArgument rev x ∈ complexActionProfileDomain ∧
      ‖complexActionForcingCoefficient (slowComplexActionArgument rev x)‖ ≤ 16 ∧
      (1 / 2 : ℝ) ≤ ‖complexActionTime (slowComplexActionArgument rev x)‖ ∧
      ‖complexActionEndRatio (slowComplexActionArgument rev x)‖ ≤ 2 := by
    simpa [slowComplexActionArgument] using hroom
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
  have hAmpEq : slowActionAmplitude (a := N.factor.ordinaryCount) (n := N.profiles.count + 1) x =
      complexify (stChi η) := by
    ext j
    have hidx : slowActionAmplitude (a := N.factor.ordinaryCount) (n := N.profiles.count + 1) x j =
        stParamC x (Fin.castAdd 2 (Fin.natAdd N.factor.ordinaryCount j)) := by
      simp [slowActionAmplitude, stParamC]
    rw [hidx, e3]
    simp [stChi, complexify]
  have hfactor (j : Fin (N.profiles.count + 1)) :
      ‖(if r j ≤ 0 then complexActionStartProfile (r j) (slowComplexActionArgument rev x) else
          complexActionEndProfile (r j) (slowComplexActionArgument rev x))‖ ≤
        Real.exp |r j| := by
    have hb := complex_action_profile_bound (w := slowComplexActionArgument rev x)
      hroomS.1 hroomS.2.2.1 hroomS.2.2.2 (r j)
    split_ifs with he
    · exact hb.1 he
    · exact hb.2 (lt_of_not_ge he)
  have hprofileNorm : ‖slowComplexActionProfiles rev r x‖ ≤ ‖stChi η‖ * Real.exp E := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) hexpPos.le)).2
    intro j
    change ‖slowActionAmplitude x j *
      (if r j ≤ 0 then complexActionStartProfile (r j) (slowComplexActionArgument rev x) else
        complexActionEndProfile (r j) (slowComplexActionArgument rev x))‖ ≤ _
    rw [norm_mul, hAmpEq]
    have hfactorE : ‖(if r j ≤ 0 then complexActionStartProfile (r j)
          (slowComplexActionArgument rev x) else
        complexActionEndProfile (r j) (slowComplexActionArgument rev x))‖ ≤ Real.exp E :=
      (hfactor j).trans (Real.exp_le_exp.mpr (nzExp_abs_le hlam j))
    calc
      ‖complexify (stChi η) j‖ *
          ‖(if r j ≤ 0 then complexActionStartProfile (r j) (slowComplexActionArgument rev x) else
            complexActionEndProfile (r j) (slowComplexActionArgument rev x))‖ =
          ‖stChi η j‖ *
            ‖(if r j ≤ 0 then complexActionStartProfile (r j) (slowComplexActionArgument rev x) else
              complexActionEndProfile (r j) (slowComplexActionArgument rev x))‖ := by
        simp [complexify, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ‖stChi η‖ *
          ‖(if r j ≤ 0 then complexActionStartProfile (r j) (slowComplexActionArgument rev x) else
            complexActionEndProfile (r j) (slowComplexActionArgument rev x))‖ :=
        mul_le_mul_of_nonneg_right (norm_le_pi_norm (stChi η) j) (norm_nonneg _)
      _ ≤ ‖stChi η‖ * Real.exp E :=
        mul_le_mul_of_nonneg_left hfactorE (norm_nonneg _)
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
  have hstate : ‖slowActionState (a := N.factor.ordinaryCount) (n := N.profiles.count + 1) x‖ <
      Fm.radius / 2 := by
    rw [e2]
    simpa [Complex.norm_real, Real.norm_eq_abs] using hv
  have hstateSmall : ‖w (Fin.last (N.factor.ordinaryCount + (N.profiles.count + 1)))‖ <
      Fm.radius := by
    have heq : w (Fin.last (N.factor.ordinaryCount + (N.profiles.count + 1))) =
        slowActionState (a := N.factor.ordinaryCount) (n := N.profiles.count + 1) x := by
      have hl : (Fin.last (N.factor.ordinaryCount + (N.profiles.count + 1)) :
          Fin (N.factor.ordinaryCount + (N.profiles.count + 1) + 1)) =
          Fin.natAdd (N.factor.ordinaryCount + (N.profiles.count + 1)) (0 : Fin 1) := rfl
      rw [hl]
      simp [w, slowComplexSourceArgument, slowActionState, Fin.append_right]
    rw [heq]
    exact lt_trans hstate (by linarith [Fm.radius_positive])
  have hYle : ‖argProfC w‖ ≤ ‖stChi η‖ * Real.exp E := by
    have harg : argProfC w = slowComplexActionProfiles rev r x := by
      funext j
      simp [w, slowComplexSourceArgument, argProfC]
    rw [harg]
    exact hprofileNorm
  have hYhalf : ‖argProfC w‖ ≤ Fm.radius / 2 := hYle.trans hχ
  have hvalue : ‖Fm.remA.value w‖ ≤ 2 * Fm.remA.bound * ‖argProfC w‖ / Fm.radius :=
    remA_profile_small Fm hx₀ hordinary hYhalf hstateSmall
  have hre : (nzStableSpec Fm hlam rev C).field.realValue (stableSlowArgument η t v) =
      (slowComplexActionForcing rev r Fm.remA x).re := by
    simp only [nzStableSpec, nzStableField, BoundedAnalyticField.realValue]
    show (slowComplexActionForcing rev r Fm.remA
        (complexify (stableSlowArgument η t v))).re =
      (slowComplexActionForcing rev r Fm.remA x).re
    rw [hxeq]
  have horientation : ‖(actionOrientation rev : ℂ)‖ = 1 := by
    cases rev <;> simp [actionOrientation]
  have hcoeff : ‖complexActionForcingCoefficient (slowComplexActionArgument rev x)‖ ≤ 16 :=
    hroomS.2.1
  calc
    |(nzStableSpec Fm hlam rev C).field.realValue (stableSlowArgument η t v)| =
        |(slowComplexActionForcing rev r Fm.remA x).re| :=
      congrArg (fun z : ℝ => |z|) hre
    _ ≤ ‖slowComplexActionForcing rev r Fm.remA x‖ := Complex.abs_re_le_norm _
    _ = ‖(actionOrientation rev : ℂ) *
          complexActionForcingCoefficient (slowComplexActionArgument rev x) *
          Fm.remA.value (slowComplexSourceArgument rev r x)‖ := by
      rw [slowComplexActionForcing]
    _ = ‖(actionOrientation rev : ℂ)‖ *
          ‖complexActionForcingCoefficient (slowComplexActionArgument rev x)‖ *
          ‖Fm.remA.value w‖ := by
      rw [norm_mul, norm_mul]
    _ = ‖complexActionForcingCoefficient (slowComplexActionArgument rev x)‖ *
          ‖Fm.remA.value w‖ := by
      rw [horientation, one_mul]
    _ ≤ 16 * ‖Fm.remA.value w‖ := mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
    _ ≤ 16 * (2 * Fm.remA.bound * ‖argProfC w‖ / Fm.radius) :=
      mul_le_mul_of_nonneg_left hvalue (by norm_num)
    _ = 32 * Fm.remA.bound * ‖argProfC w‖ / Fm.radius := by ring
    _ ≤ 32 * Fm.remA.bound * (‖stChi η‖ * Real.exp E) / Fm.radius := by
      have hmul : 32 * Fm.remA.bound * ‖argProfC w‖ ≤
          32 * Fm.remA.bound * (‖stChi η‖ * Real.exp E) :=
        mul_le_mul_of_nonneg_left hYle (mul_nonneg (by norm_num) Fm.remA.bound_positive.le)
      exact div_le_div_of_nonneg_right hmul Fm.radius_positive.le

end Hilbert16.BoxKernels
