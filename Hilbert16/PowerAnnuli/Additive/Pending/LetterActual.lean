import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.Additive.AdditivePoint
import Hilbert16.PowerAnnuli.Additive.AdditiveSpec
import Hilbert16.PowerAnnuli.Additive.LetterRaw
import Hilbert16.PowerAnnuli.Additive.LetterRead
import Hilbert16.PowerAnnuli.Additive.ResidualBase
import Hilbert16.PowerAnnuli.Additive.ResidualLemmas
import Hilbert16.PowerAnnuli.Additive.ResidualPath
import Hilbert16.PowerAnnuli.AnnularDiagonal
import Hilbert16.PowerAnnuli.ClassCovers
import Hilbert16.PowerAnnuli.Engines
import Hilbert16.PowerAnnuli.LogBase
import Hilbert16.PowerAnnuli.Long.LongPresentation
import Hilbert16.PowerAnnuli.PowerLayout
import Hilbert16.PowerAnnuli.Short.ShortSubarc
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.MixedField
/-!
# Residual additive letters at actual endpoints: `addLetter_actual`
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli Hilbert16.BoxKernels

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : AnnulusData P ε} {ω₀ : Space N.factor.ordinaryCount} {ρ₁ ρ₃ M C : ℝ}
variable (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)

/- Proof sketch. Put `x = Fin.append (annLetterParam L0 N V) (endpointPair (curve tL) (curve tR))`.
Readings: `rdB_ann`, `rdC_ann`, `rdO_ann`; `rdClockL_ann`/`rdStateL_ann` (and `R`) give the chart
slots `clockAt P V (curve t)`, `stateAt P V (curve t)`, i.e. `chartAlong P V curve t`, both positive
(`P.positive_clock`, `N.positive_state`), so `lgL x = log T_L`, `lvL x = log u_L` etc. and
`exp (lgL x) = T_L`. The ampSign `κ` satisfies `κ * A = |A|` (`ampSign`, `A ≠ 0` by
`N.amplitude_nonzero`), giving (1). Readings of residual data: the realized argument
`argAt N V curve t = complexify (mkArg O X 0)` with `X_j = χ_j T^{a_j} u^{b_j}`
(`ScalarProfiles.value`), and `pureMask b (argAt …) = readArgC (readIn N O χ (log T))` because the
pure profiles are `χ_j T^{a_j} = χ_j exp (a_j log T)` (`Real.rpow_def_of_pos`, `Real.rpow_zero`
for `u^0`) and the fast slots are zero. Hence (`pot_pure`, `rest_pure`, `shift_pure`, `pot_read`
with `zeroProfA`, `pureMask_zeroProfA`) `Rd.wAt V curve t = actE κ A χ O (log T)` and
`Rd.gammaAt V curve t = gamE κ A χ O (log T)` (2); `slotAt t j = (complexify X_j * s^{a_j}).re =
X_j * (s^{a_j}).re = slotE χ O (log T) (log u) j` (`Complex.re_ofReal_mul`). On the reading balls
`actRe ≥ 1/4` (`Rd.read_analytic`), so `w > 0` and
`log (w_p / w_q) = l_p - l_q + logActRe_p - logActRe_q` (`Real.log_div`, `Real.log_mul`,
`Real.log_exp`); thus `outerAt = outerE`, `deltaAt = deltaE`, `outerPow = powE`.
Residuals: `zAt tL tL = 0`; with `γ_L = γ_R` (`hγ`) and `log (w_L / w_R) = -log (w_R / w_L)`,
`zAt tL tR = log u_R - log u_L - κ D dQE` in the forward orientation, and in the reversed one
`zAt tL tR = log u_R - log u_L + κ D dQE` (with `q`, `Q` read at `tR`, `tL`). Multiplying slots by
`exp (-b_j z)` turns `exp (b_j log u_R)` into `exp (b_j log u_L)` times `exp (± κ b_j D dQE)`
(`Real.exp_add`). Componentwise equality of `addKargs` with `addPhysPoint` through
`(additiveLayout …).symm` (equality of the 8-tuples, `funext`, cases on `rev`). -/

private theorem argOrdC_argAt_eq {d a : ℕ} {A : PolynomialFieldFamily d a}
    {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusData P ε)
    (V : PolynomialVectorField) (curve : ℝ → Plane) (t : ℝ) :
    argOrdC (argAt N V curve t) = complexify (N.factor.ordinary (A.parameter V)) := by
  funext j
  simp [argAt, annArgC, argOrdC, mkArg, complexify]

private theorem argProfC_argAt_eq {d a : ℕ} {A : PolynomialFieldFamily d a}
    {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusData P ε)
    (V : PolynomialVectorField) (curve : ℝ → Plane) (t : ℝ) :
    argProfC (argAt N V curve t) = complexify (N.profiles.value (A.parameter V)
      (chartAlong P V curve t).1 (chartAlong P V curve t).2) := by
  funext j
  simp [argAt, annArgC, argProfC, mkArg, complexify]

private theorem readArgC_mem_baseBoxC {k r : ℕ} (ω₀ : Space k) (ρ : ℝ)
    (y : Space (k + r)) (hy : y ∈ ball (readCenter ω₀) ρ) :
    readArgC y ∈ Hilbert16.BoxKernels.baseBoxC (complexify ω₀) ρ := by
  have hy' : ‖y - readCenter ω₀‖ < ρ := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hy
  have hord : ‖(fun l : Fin k => y (Fin.castAdd r l)) - ω₀‖ ≤
      ‖y - readCenter ω₀‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg (y - readCenter ω₀))).2
    intro l
    have h := norm_le_pi_norm (y - readCenter ω₀) (Fin.castAdd r l)
    simpa [readCenter, Fin.append_left, Pi.sub_apply] using h
  have hprof : ‖(fun l : Fin r => y (Fin.natAdd k l))‖ ≤
      ‖y - readCenter ω₀‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg (y - readCenter ω₀))).2
    intro l
    have h := norm_le_pi_norm (y - readCenter ω₀) (Fin.natAdd k l)
    simpa [readCenter, Fin.append_right, Pi.sub_apply] using h
  have hord' : ‖argOrd (mkArg (fun l : Fin k => y (Fin.castAdd r l))
      (fun l : Fin r => y (Fin.natAdd k l)) 0) - ω₀‖ < ρ := by
    have hdiff : argOrd (mkArg (fun l : Fin k => y (Fin.castAdd r l))
        (fun l : Fin r => y (Fin.natAdd k l)) 0) - ω₀ =
        (fun l : Fin k => y (Fin.castAdd r l)) - ω₀ := by
      funext l
      simp [argOrd, mkArg]
    rw [hdiff]
    exact lt_of_le_of_lt hord hy'
  have hprof' : ‖argProf (mkArg (fun l : Fin k => y (Fin.castAdd r l))
      (fun l : Fin r => y (Fin.natAdd k l)) 0)‖ < ρ := by
    have hprofEq : argProf (mkArg (fun l : Fin k => y (Fin.castAdd r l))
        (fun l : Fin r => y (Fin.natAdd k l)) 0) =
        (fun l : Fin r => y (Fin.natAdd k l)) := by
      funext l
      simp [argProf, mkArg]
    rw [hprofEq]
    exact lt_of_le_of_lt hprof hy'
  change ‖argOrdC (complexify (mkArg (fun l : Fin k => y (Fin.castAdd r l))
      (fun l : Fin r => y (Fin.natAdd k l)) 0)) - complexify ω₀‖ < ρ ∧
    ‖argProfC (complexify (mkArg (fun l : Fin k => y (Fin.castAdd r l))
      (fun l : Fin r => y (Fin.natAdd k l)) 0))‖ < ρ
  have hordC : argOrdC (complexify (mkArg (fun l : Fin k => y (Fin.castAdd r l))
      (fun l : Fin r => y (Fin.natAdd k l)) 0)) =
      complexify (argOrd (mkArg (fun l : Fin k => y (Fin.castAdd r l))
        (fun l : Fin r => y (Fin.natAdd k l)) 0)) := by
    funext l
    simp [argOrdC, argOrd, complexify, mkArg]
  have hprofC : argProfC (complexify (mkArg (fun l : Fin k => y (Fin.castAdd r l))
      (fun l : Fin r => y (Fin.natAdd k l)) 0)) =
      complexify (argProf (mkArg (fun l : Fin k => y (Fin.castAdd r l))
        (fun l : Fin r => y (Fin.natAdd k l)) 0)) := by
    funext l
    simp [argProfC, argProf, complexify, mkArg]
  rw [hordC, hprofC]
  constructor
  · have hdiff : complexify (argOrd (mkArg (fun l : Fin k => y (Fin.castAdd r l))
        (fun l : Fin r => y (Fin.natAdd k l)) 0)) - complexify ω₀ =
        complexify (argOrd (mkArg (fun l : Fin k => y (Fin.castAdd r l))
          (fun l : Fin r => y (Fin.natAdd k l)) 0) - ω₀) := by
      funext l
      simp [complexify]
    rw [hdiff, norm_complexify]
    exact hord'
  · rw [norm_complexify]
    exact hprof'

private theorem re_ge_half_of_near_one {z : ℂ} (hz : ‖z - 1‖ ≤ 1 / 2) :
    1 / 2 ≤ z.re := by
  have h := (Complex.abs_re_le_norm (z - 1)).trans hz
  have hre : (z - 1).re = z.re - 1 := by simp
  rw [hre] at h
  have := (abs_le.mp h).1
  linarith

private theorem actualRead_act_pos {k r : ℕ}
    {f : ComplexSpace (k + r + 1) → ℂ} {a b : Fin r → ℚ} {ω₀ : Space k}
    {ρ₁ ρ₃ M C : ℝ}
    (Rd : AnnularResidual f a b (complexify ω₀) ρ₁ ρ₃ M C)
    (y : Space (k + r)) (hy : y ∈ ball (readCenter ω₀) ρ₁) :
    0 < Rd.actRe y := by
  have hbox := readArgC_mem_baseBoxC ω₀ ρ₁ y hy
  have hρ : 0 < ρ₁ := lt_of_le_of_lt dist_nonneg (Metric.mem_ball.mp hy)
  have hz := zeroProfA_mem hρ hbox
  have hpot : ‖Rd.pot (zeroProfA (readArgC y)) - 1‖ ≤ 1 / 2 := by
    rw [Rd.base_eq (readArgC y) hbox]
    exact Rd.diag_near (zeroProfA (readArgC y)) hz
  have hshift : ‖Rd.shift (readArgC y) - 1‖ ≤ 1 / 2 := Rd.shift_near _ hbox
  have hp := re_ge_half_of_near_one hpot
  have hs := re_ge_half_of_near_one hshift
  have hmul : 0 < (Rd.pot (zeroProfA (readArgC y))).re * (Rd.shift (readArgC y)).re := by
    calc
      0 < (1 / 2 : ℝ) * (1 / 2) := by norm_num
      _ ≤ (Rd.pot (zeroProfA (readArgC y))).re * (Rd.shift (readArgC y)).re :=
        mul_le_mul hp hs (by norm_num) (by linarith)
  change 0 < (Rd.pot (zeroProfA (readArgC y))).re * (Rd.shift (readArgC y)).re
  exact hmul

private theorem pureReadArg_eq {d a : ℕ} {A : PolynomialFieldFamily d a}
    {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusData P ε)
    (V : PolynomialVectorField) (curve : ℝ → Plane) (t : ℝ)
    (hT : 0 < clockAt P V (curve t)) (hU : 0 < stateAt P V (curve t)) :
    pureMask N.profiles.statePower (argAt N V curve t) =
      readArgC (readIn N (N.factor.ordinary (A.parameter V))
        (fun j => N.profiles.coefficient j (A.parameter V))
        (Real.log (clockAt P V (curve t)))) := by
  let O := N.factor.ordinary (A.parameter V)
  let χ : Space N.profiles.count := fun j => N.profiles.coefficient j (A.parameter V)
  let l := Real.log (clockAt P V (curve t))
  have hprof : maskProf N.profiles.statePower
      (argProfC (argAt N V curve t)) = complexify (pureY N χ l) := by
    rw [argProfC_argAt_eq]
    funext j
    by_cases hj : N.profiles.statePower j = 0
    · have hval : N.profiles.value (A.parameter V)
          (chartAlong P V curve t).1 (chartAlong P V curve t).2 j =
          N.profiles.coefficient j (A.parameter V) *
            Real.exp ((N.profiles.clockPower j : ℝ) * Real.log (clockAt P V (curve t)) +
              (N.profiles.statePower j : ℝ) * Real.log (stateAt P V (curve t))) := by
        change N.profiles.value (A.parameter V) (clockAt P V (curve t))
          (stateAt P V (curve t)) j = _
        exact profiles_value_eq_exp N.profiles (A.parameter V) _ _ hT hU j
      simp only [maskProf, if_pos hj]
      change (N.profiles.value (A.parameter V)
        (chartAlong P V curve t).1 (chartAlong P V curve t).2 j : ℂ) =
        (pureY N χ l j : ℂ)
      rw [congrArg (fun z : ℝ => (z : ℂ)) hval]
      simp [pureY, χ, l, hj]
    · simp only [maskProf, if_neg hj]
      change (0 : ℂ) = (pureY N χ l j : ℂ)
      simp [pureY, χ, l, hj]
  rw [pureMask_eq, hprof, argOrdC_argAt_eq]
  have hlast : argAt N V curve t (Fin.last _) = 0 := by
    change (complexify (mkArg (N.factor.ordinary (A.parameter V))
      (N.profiles.value (A.parameter V) (chartAlong P V curve t).1
        (chartAlong P V curve t).2) 0)) (Fin.last _) = 0
    rw [show (Fin.last (N.factor.ordinaryCount + N.profiles.count) :
        Fin (N.factor.ordinaryCount + N.profiles.count + 1)) =
        Fin.natAdd (N.factor.ordinaryCount + N.profiles.count) (0 : Fin 1) by rfl]
    simp [complexify, mkArg, Fin.append_right]
  rw [hlast]
  ext m
  refine Fin.addCases (fun q => ?_) (fun q => ?_) m
  · refine Fin.addCases (fun q => ?_) (fun q => ?_) q
    · simp [readArgC, readIn, pureY, O, χ, l, mkArgC, mkArg, complexify]
    · simp [readArgC, readIn, pureY, O, χ, l, mkArgC, mkArg, complexify]
  · have hq : q = (0 : Fin 1) := Subsingleton.elim _ _
    subst q
    simp [readArgC, readIn, pureY, O, χ, l, mkArgC, mkArg, complexify]

private theorem slotE_stateShift {d a : ℕ} {A : PolynomialFieldFamily d a}
    {P : ScalarIdentityPiece A} {ε : ℝ} {N : AnnulusData P ε}
    {ω₀ : Space N.factor.ordinaryCount} {ρ₁ ρ₃ M C : ℝ}
    (Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C) (Cf : Space N.profiles.count)
    (O : Space N.factor.ordinaryCount) (lg lv lv' : ℝ) (j : Fin N.profiles.count) :
    Rd.slotE Cf O lg lv' j = Rd.slotE Cf O lg lv j *
      Real.exp ((N.profiles.statePower j : ℝ) * (lv' - lv)) := by
  unfold AnnularResidual.slotE
  have he : Real.exp ((N.profiles.clockPower j : ℝ) * lg +
        (N.profiles.statePower j : ℝ) * lv') =
      Real.exp ((N.profiles.clockPower j : ℝ) * lg +
        (N.profiles.statePower j : ℝ) * lv) *
        Real.exp ((N.profiles.statePower j : ℝ) * (lv' - lv)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  ring

private theorem actualSlot_eq_slotE {d a : ℕ} {A : PolynomialFieldFamily d a}
    {P : ScalarIdentityPiece A} {ε : ℝ} {N : AnnulusData P ε}
    {ω₀ : Space N.factor.ordinaryCount} {ρ₁ ρ₃ M C : ℝ}
    (Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C) (V : PolynomialVectorField)
    (curve : ℝ → Plane) (t : ℝ)
    (hT : 0 < clockAt P V (curve t)) (hU : 0 < stateAt P V (curve t))
    (j : Fin N.profiles.count) :
    Rd.slotAt V curve t j =
      Rd.slotE (fun j => N.profiles.coefficient j (A.parameter V))
        (N.factor.ordinary (A.parameter V))
        (Real.log (clockAt P V (curve t))) (Real.log (stateAt P V (curve t))) j := by
  let O := N.factor.ordinary (A.parameter V)
  let χ : Space N.profiles.count := fun j => N.profiles.coefficient j (A.parameter V)
  let lg := Real.log (clockAt P V (curve t))
  let lv := Real.log (stateAt P V (curve t))
  let y := readIn N O χ lg
  have hmask : pureMask N.profiles.statePower (argAt N V curve t) = readArgC y := by
    simpa [y, O, χ, lg] using pureReadArg_eq N V curve t hT hU
  have hshift : Rd.shift (argAt N V curve t) = Rd.shift (readArgC y) := by
    calc
      Rd.shift (argAt N V curve t) =
          Rd.shift (pureMask N.profiles.statePower (argAt N V curve t)) :=
        Rd.shift_pure _
      _ = Rd.shift (readArgC y) := by rw [hmask]
  rw [AnnularResidual.slotAt, argProfC_argAt_eq, hshift]
  simp only [complexify]
  rw [Complex.re_ofReal_mul]
  have hval : N.profiles.value (A.parameter V)
      (chartAlong P V curve t).1 (chartAlong P V curve t).2 j =
      N.profiles.coefficient j (A.parameter V) *
        Real.exp ((N.profiles.clockPower j : ℝ) * Real.log (clockAt P V (curve t)) +
          (N.profiles.statePower j : ℝ) * Real.log (stateAt P V (curve t))) := by
    change N.profiles.value (A.parameter V) (clockAt P V (curve t))
      (stateAt P V (curve t)) j = _
    exact profiles_value_eq_exp N.profiles (A.parameter V) _ _ hT hU j
  rw [hval]
  simp only [AnnularResidual.slotE, AnnularResidual.shPowRe]
  rfl
/-- At actual endpoints in the piece and in two literal charts, with the reading
points in the reading balls and equal invariants at both ends, the weights, the
action clocks, the kernel arguments and the output of a residual additive letter
are the physical ones: the residual additive point of the passage, from the left
end as reference time, and the residual at the right end (forward) or `0`
(reversed). Source: 10-terminal.tex:486-517. -/
theorem AnnularResidual.addLetter_actual (Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C) (κ : ℝ) {D : ℕ}
    (hD : 0 < D) (rev : Bool) {V : PolynomialVectorField} (hV : V.DegreeLE d)
    {curve : ℝ → Plane} {tL tR : ℝ}
    (hL : Fin.append (A.parameter V) (planeCoordinates (curve tL)) ∈ P.region)
    (hR : Fin.append (A.parameter V) (planeCoordinates (curve tR)) ∈ P.region)
    (hdL : Fin.append (L0.param V) (planeCoordinates (curve tL)) ∈ (L0.chart i).graph.base)
    (hdR : Fin.append (L0.param V) (planeCoordinates (curve tR)) ∈ (L0.chart j).graph.base)
    (hκ : ampSign N V = κ)
    (hbL : readIn N (N.factor.ordinary (A.parameter V))
      (fun j => N.profiles.coefficient j (A.parameter V))
      (Real.log (clockAt P V (curve tL))) ∈ ball (readCenter ω₀) ρ₁)
    (hbR : readIn N (N.factor.ordinary (A.parameter V))
      (fun j => N.profiles.coefficient j (A.parameter V))
      (Real.log (clockAt P V (curve tR))) ∈ ball (readCenter ω₀) ρ₁)
    (hγ : Rd.gammaAt V curve tL = Rd.gammaAt V curve tR) :
    let x := Fin.append (annLetterParam L0 N V) (endpointPair (curve tL) (curve tR))
    (κ * rdB L0 N.profiles.count N.factor.ordinaryCount x *
        Real.exp (LongLetterData.lgL L0 (r := N.profiles.count) (k := N.factor.ordinaryCount) i x) =
          weightAt N V (curve tL) ∧
      κ * rdB L0 N.profiles.count N.factor.ordinaryCount x *
        Real.exp (LongLetterData.lgR L0 (r := N.profiles.count) (k := N.factor.ordinaryCount) j x) =
          weightAt N V (curve tR)) ∧
    (LongLetterData.lgL L0 (r := N.profiles.count) (k := N.factor.ordinaryCount) i x =
        Real.log (clockAt P V (curve tL)) ∧
      LongLetterData.lgR L0 (r := N.profiles.count) (k := N.factor.ordinaryCount) j x =
        Real.log (clockAt P V (curve tR))) ∧
    (Rd.actE κ (rdB L0 _ _ x) (rdC L0 _ _ x) (rdO L0 _ _ x)
        (LongLetterData.lgL L0 (r := N.profiles.count) (k := N.factor.ordinaryCount) i x) =
          Rd.wAt V curve tL ∧
      Rd.actE κ (rdB L0 _ _ x) (rdC L0 _ _ x) (rdO L0 _ _ x)
        (LongLetterData.lgR L0 (r := N.profiles.count) (k := N.factor.ordinaryCount) j x) =
          Rd.wAt V curve tR) ∧
    Rd.addKargs L0 i j κ D rev x =
      Rd.addPhysPoint κ D V curve (if rev then tR else tL) (if rev then tL else tR) tL ∧
    Rd.addOutput L0 i j κ D rev x = (if rev then 0 else Rd.zAt V curve tL tR) := by
  let x := Fin.append (annLetterParam L0 N V) (endpointPair (curve tL) (curve tR))
  let B := N.amplitude (A.parameter V)
  let χ : Space N.profiles.count := fun q => N.profiles.coefficient q (A.parameter V)
  let O := N.factor.ordinary (A.parameter V)
  let TL := clockAt P V (curve tL)
  let TR := clockAt P V (curve tR)
  let UL := stateAt P V (curve tL)
  let UR := stateAt P V (curve tR)
  let lL := Real.log TL
  let lR := Real.log TR
  let vL := Real.log UL
  let vR := Real.log UR
  have hTL : 0 < TL := P.positive_clock _ hL
  have hTR : 0 < TR := P.positive_clock _ hR
  have hUL : 0 < UL := N.positive_state _ hL
  have hUR : 0 < UR := N.positive_state _ hR
  have hBne : B ≠ 0 := by
    simpa [B, append_castAdd_param] using N.amplitude_nonzero _ hL
  have hκB : κ * B = |B| := by
    rw [← hκ]
    unfold ampSign
    by_cases h : 0 < N.amplitude (A.parameter V)
    · simp [B, h, abs_of_pos h]
    · have hn : N.amplitude (A.parameter V) < 0 := by
        exact lt_of_le_of_ne (le_of_not_gt h) (by simpa [B] using hBne)
      simp [B, h, abs_of_neg hn]
  have hBann : rdB L0 N.profiles.count N.factor.ordinaryCount x = B := by
    simp [x, B]
  have hCann : rdC L0 N.profiles.count N.factor.ordinaryCount x = χ := by
    simp [x, χ]
  have hOann : rdO L0 N.profiles.count N.factor.ordinaryCount x = O := by
    simp [x, O]
  have hclockL : rdClockL L0 N.profiles.count N.factor.ordinaryCount i x = TL := by
    simpa [x, TL] using
      (rdClockL_ann L0 N V hV i (curve tL) (curve tR) hL hdL)
  have hclockR : rdClockR L0 N.profiles.count N.factor.ordinaryCount j x = TR := by
    simpa [x, TR] using
      (rdClockR_ann L0 N V hV j (curve tL) (curve tR) hR hdR)
  have hstateL : rdStateL L0 N.profiles.count N.factor.ordinaryCount i x = UL := by
    simpa [x, UL] using
      (rdStateL_ann L0 N V hV i (curve tL) (curve tR) hL hdL)
  have hstateR : rdStateR L0 N.profiles.count N.factor.ordinaryCount j x = UR := by
    simpa [x, UR] using
      (rdStateR_ann L0 N V hV j (curve tL) (curve tR) hR hdR)
  have hlgL : LongLetterData.lgL L0 (r := N.profiles.count)
      (k := N.factor.ordinaryCount) i x = lL := by
    simp [LongLetterData.lgL, hclockL, lL]
  have hlgR : LongLetterData.lgR L0 (r := N.profiles.count)
      (k := N.factor.ordinaryCount) j x = lR := by
    simp [LongLetterData.lgR, hclockR, lR]
  have hlvL : LongLetterData.lvL L0 (r := N.profiles.count)
      (k := N.factor.ordinaryCount) i x = vL := by
    simp [LongLetterData.lvL, hstateL, vL]
  have hlvR : LongLetterData.lvR L0 (r := N.profiles.count)
      (k := N.factor.ordinaryCount) j x = vR := by
    simp [LongLetterData.lvR, hstateR, vR]
  have hbL' : readIn N O χ lL ∈ ball (readCenter ω₀) ρ₁ := by
    change readIn N O χ lL ∈ ball (readCenter ω₀) ρ₁
    exact hbL
  have hbR' : readIn N O χ lR ∈ ball (readCenter ω₀) ρ₁ := by
    change readIn N O χ lR ∈ ball (readCenter ω₀) ρ₁
    exact hbR
  have hActPosL : 0 < Rd.actRe (readIn N O χ lL) :=
    actualRead_act_pos Rd (readIn N O χ lL) hbL'
  have hActPosR : 0 < Rd.actRe (readIn N O χ lR) :=
    actualRead_act_pos Rd (readIn N O χ lR) hbR'
  have hmaskL : pureMask N.profiles.statePower (argAt N V curve tL) =
      readArgC (readIn N O χ lL) := by
    simpa [O, χ, lL] using pureReadArg_eq N V curve tL hTL hUL
  have hmaskR : pureMask N.profiles.statePower (argAt N V curve tR) =
      readArgC (readIn N O χ lR) := by
    simpa [O, χ, lR] using pureReadArg_eq N V curve tR hTR hUR
  have hpotL : Rd.pot (zeroProfA (argAt N V curve tL)) =
      Rd.pot (zeroProfA (readArgC (readIn N O χ lL))) := by
    calc
      _ = Rd.pot (pureMask N.profiles.statePower (zeroProfA (argAt N V curve tL))) :=
        Rd.pot_pure _
      _ = Rd.pot (zeroProfA (pureMask N.profiles.statePower (argAt N V curve tL))) := by
        rw [pureMask_zeroProfA]
      _ = _ := by rw [hmaskL]
  have hpotR : Rd.pot (zeroProfA (argAt N V curve tR)) =
      Rd.pot (zeroProfA (readArgC (readIn N O χ lR))) := by
    calc
      _ = Rd.pot (pureMask N.profiles.statePower (zeroProfA (argAt N V curve tR))) :=
        Rd.pot_pure _
      _ = Rd.pot (zeroProfA (pureMask N.profiles.statePower (argAt N V curve tR))) := by
        rw [pureMask_zeroProfA]
      _ = _ := by rw [hmaskR]
  have hrestL : Rd.rest (argAt N V curve tL) =
      Rd.rest (readArgC (readIn N O χ lL)) := by
    calc
      _ = Rd.rest (pureMask N.profiles.statePower (argAt N V curve tL)) := Rd.rest_pure _
      _ = _ := by rw [hmaskL]
  have hrestR : Rd.rest (argAt N V curve tR) =
      Rd.rest (readArgC (readIn N O χ lR)) := by
    calc
      _ = Rd.rest (pureMask N.profiles.statePower (argAt N V curve tR)) := Rd.rest_pure _
      _ = _ := by rw [hmaskR]
  have hshiftL : Rd.shift (argAt N V curve tL) =
      Rd.shift (readArgC (readIn N O χ lL)) := by
    calc
      _ = Rd.shift (pureMask N.profiles.statePower (argAt N V curve tL)) := Rd.shift_pure _
      _ = _ := by rw [hmaskL]
  have hshiftR : Rd.shift (argAt N V curve tR) =
      Rd.shift (readArgC (readIn N O χ lR)) := by
    calc
      _ = Rd.shift (pureMask N.profiles.statePower (argAt N V curve tR)) := Rd.shift_pure _
      _ = _ := by rw [hmaskR]
  have hwLread : Rd.wAt V curve tL = |B| * TL * Rd.actRe (readIn N O χ lL) := by
    change |B| * TL * (Rd.pot (zeroProfA (argAt N V curve tL))).re *
      (Rd.shift (argAt N V curve tL)).re = _
    rw [hpotL, hshiftL, AnnularResidual.actRe]
    ring
  have hwRread : Rd.wAt V curve tR = |B| * TR * Rd.actRe (readIn N O χ lR) := by
    change |B| * TR * (Rd.pot (zeroProfA (argAt N V curve tR))).re *
      (Rd.shift (argAt N V curve tR)).re = _
    rw [hpotR, hshiftR, AnnularResidual.actRe]
    ring
  have hgamLread : Rd.gammaAt V curve tL = |B| * TL *
      Rd.restRe (readIn N O χ lL) := by
    change |B| * TL * (Rd.rest (argAt N V curve tL)).re = _
    rw [hrestL, AnnularResidual.restRe]
  have hgamRread : Rd.gammaAt V curve tR = |B| * TR *
      Rd.restRe (readIn N O χ lR) := by
    change |B| * TR * (Rd.rest (argAt N V curve tR)).re = _
    rw [hrestR, AnnularResidual.restRe]
  have hactEL : Rd.actE κ B χ O lL = Rd.wAt V curve tL := by
    calc
      _ = κ * B * TL * Rd.actRe (readIn N O χ lL) := by
        change κ * B * Real.exp (Real.log TL) * _ = _
        rw [Real.exp_log hTL]
      _ = |B| * TL * Rd.actRe (readIn N O χ lL) := by rw [hκB]
      _ = _ := hwLread.symm
  have hactER : Rd.actE κ B χ O lR = Rd.wAt V curve tR := by
    calc
      _ = κ * B * TR * Rd.actRe (readIn N O χ lR) := by
        change κ * B * Real.exp (Real.log TR) * _ = _
        rw [Real.exp_log hTR]
      _ = |B| * TR * Rd.actRe (readIn N O χ lR) := by rw [hκB]
      _ = _ := hwRread.symm
  have hgamEL : Rd.gamE κ B χ O lL = Rd.gammaAt V curve tL := by
    calc
      _ = κ * B * TL * Rd.restRe (readIn N O χ lL) := by
        change κ * B * Real.exp (Real.log TL) * _ = _
        rw [Real.exp_log hTL]
      _ = |B| * TL * Rd.restRe (readIn N O χ lL) := by rw [hκB]
      _ = _ := hgamLread.symm
  have hgamER : Rd.gamE κ B χ O lR = Rd.gammaAt V curve tR := by
    calc
      _ = κ * B * TR * Rd.restRe (readIn N O χ lR) := by
        change κ * B * Real.exp (Real.log TR) * _ = _
        rw [Real.exp_log hTR]
      _ = |B| * TR * Rd.restRe (readIn N O χ lR) := by rw [hκB]
      _ = _ := hgamRread.symm
  have hcommonL : 0 < |B| * TL := mul_pos (abs_pos.mpr hBne) hTL
  have hcommonR : 0 < |B| * TR := mul_pos (abs_pos.mpr hBne) hTR
  have hdeltaL : Rd.deltaE χ O lL = Rd.deltaAt V curve tL := by
    unfold AnnularResidual.deltaE AnnularResidual.deltaAt
    rw [hwLread, hgamLread]
    field_simp [ne_of_gt hcommonL, ne_of_gt hActPosL]
    <;> ring
  have hdeltaR : Rd.deltaE χ O lR = Rd.deltaAt V curve tR := by
    unfold AnnularResidual.deltaE AnnularResidual.deltaAt
    rw [hwRread, hgamRread]
    field_simp [ne_of_gt hcommonR, ne_of_gt hActPosR]
    <;> ring
  have hratioLR : Rd.wAt V curve tR / Rd.wAt V curve tL =
      (TR / TL) * (Rd.actRe (readIn N O χ lR) / Rd.actRe (readIn N O χ lL)) := by
    rw [hwRread, hwLread]
    field_simp [ne_of_gt (abs_pos.mpr hBne), hTL.ne', hActPosL.ne']
    <;> ring
  have hratioRL : Rd.wAt V curve tL / Rd.wAt V curve tR =
      (TL / TR) * (Rd.actRe (readIn N O χ lL) / Rd.actRe (readIn N O χ lR)) := by
    rw [hwLread, hwRread]
    field_simp [ne_of_gt (abs_pos.mpr hBne), hTR.ne', hActPosR.ne']
    <;> ring
  have hlogLR : Real.log (Rd.wAt V curve tR / Rd.wAt V curve tL) =
      lR - lL + (Rd.logActRe (readIn N O χ lR) - Rd.logActRe (readIn N O χ lL)) := by
    rw [hratioLR, Real.log_mul (ne_of_gt (div_pos hTR hTL))
      (ne_of_gt (div_pos hActPosR hActPosL)), Real.log_div hTR.ne' hTL.ne',
      Real.log_div hActPosR.ne' hActPosL.ne']
    simp [lL, lR, AnnularResidual.logActRe]
  have hlogRL : Real.log (Rd.wAt V curve tL / Rd.wAt V curve tR) =
      lL - lR + (Rd.logActRe (readIn N O χ lL) - Rd.logActRe (readIn N O χ lR)) := by
    rw [hratioRL, Real.log_mul (ne_of_gt (div_pos hTL hTR))
      (ne_of_gt (div_pos hActPosL hActPosR)), Real.log_div hTL.ne' hTR.ne',
      Real.log_div hActPosL.ne' hActPosR.ne']
    simp [lL, lR, AnnularResidual.logActRe]
  have houterLR : Rd.outerE κ D B χ O lL lR = Rd.outerAt D V curve tL tR := by
    unfold AnnularResidual.outerE AnnularResidual.outerAt
    rw [hactER, hgamEL, hlogLR]
  have houterRL : Rd.outerE κ D B χ O lR lL = Rd.outerAt D V curve tR tL := by
    unfold AnnularResidual.outerE AnnularResidual.outerAt
    rw [hactEL, hgamER, hlogRL]
  have hdqLR : Rd.dQE κ D B χ O lL lR =
      Rd.outerAt D V curve tL tR - Rd.wAt V curve tL / D := by
    simp only [AnnularResidual.dQE, houterLR, hactEL]
  have hdqRL : Rd.dQE κ D B χ O lR lL =
      Rd.outerAt D V curve tR tL - Rd.wAt V curve tR / D := by
    simp only [AnnularResidual.dQE, houterRL, hactER]
  have hDpos : 0 < (D : ℝ) := Nat.cast_pos.mpr hD
  have hDne : (D : ℝ) ≠ 0 := hDpos.ne'
  have hmulLR : (D : ℝ) * Rd.dQE κ D B χ O lL lR =
      Rd.wAt V curve tR + Rd.gammaAt V curve tL *
        Real.log (Rd.wAt V curve tR / Rd.wAt V curve tL) - Rd.wAt V curve tL := by
    rw [hdqLR]
    unfold AnnularResidual.outerAt
    field_simp [hDne]
    <;> ring
  have hmulRL : (D : ℝ) * Rd.dQE κ D B χ O lR lL =
      Rd.wAt V curve tL + Rd.gammaAt V curve tR *
        Real.log (Rd.wAt V curve tL / Rd.wAt V curve tR) - Rd.wAt V curve tR := by
    rw [hdqRL]
    unfold AnnularResidual.outerAt
    field_simp [hDne]
    <;> ring
  have hWLpos : 0 < Rd.wAt V curve tL := by
    rw [hwLread]
    exact mul_pos (mul_pos (abs_pos.mpr hBne) hTL) hActPosL
  have hWRpos : 0 < Rd.wAt V curve tR := by
    rw [hwRread]
    exact mul_pos (mul_pos (abs_pos.mpr hBne) hTR) hActPosR
  have hzLL : Rd.zAt V curve tL tL = 0 := by
    unfold AnnularResidual.zAt
    simp [hWLpos.ne']
  have hzLR : Rd.zAt V curve tL tR =
      vR - vL - κ * (D : ℝ) * Rd.dQE κ D B χ O lL lR := by
    unfold AnnularResidual.zAt
    rw [hκ]
    simp only [vL, vR]
    rw [show (chartAlong P V curve tR).2 = UR by rfl,
      show (chartAlong P V curve tL).2 = UL by rfl]
    have hterm : κ * (D : ℝ) * Rd.dQE κ D B χ O lL lR =
        κ * (Rd.wAt V curve tR + Rd.gammaAt V curve tL *
          Real.log (Rd.wAt V curve tR / Rd.wAt V curve tL) - Rd.wAt V curve tL) := by
      calc
        _ = κ * ((D : ℝ) * Rd.dQE κ D B χ O lL lR) := by ring
        _ = _ := by rw [hmulLR]
    linear_combination hterm
  have hlogRecip : Real.log (Rd.wAt V curve tL / Rd.wAt V curve tR) =
      -Real.log (Rd.wAt V curve tR / Rd.wAt V curve tL) := by
    rw [Real.log_div hWLpos.ne' hWRpos.ne', Real.log_div hWRpos.ne' hWLpos.ne']
    ring
  have hnegAction : Rd.wAt V curve tR + Rd.gammaAt V curve tL *
      Real.log (Rd.wAt V curve tR / Rd.wAt V curve tL) - Rd.wAt V curve tL =
      -((D : ℝ) * Rd.dQE κ D B χ O lR lL) := by
    calc
      _ = -(Rd.wAt V curve tL + Rd.gammaAt V curve tR *
          Real.log (Rd.wAt V curve tL / Rd.wAt V curve tR) - Rd.wAt V curve tR) := by
        rw [hγ, hlogRecip]
        ring
      _ = _ := by rw [← hmulRL]
  have hzRev : Rd.zAt V curve tL tR =
      vR - vL + κ * (D : ℝ) * Rd.dQE κ D B χ O lR lL := by
    unfold AnnularResidual.zAt
    rw [hκ]
    simp only [vL, vR]
    rw [show (chartAlong P V curve tR).2 = UR by rfl,
      show (chartAlong P V curve tL).2 = UL by rfl]
    rw [hnegAction]
    ring
  have hslotL : ∀ m, Rd.slotAt V curve tL m = Rd.slotE χ O lL vL m := by
    intro m
    simpa [χ, O, lL, vL] using actualSlot_eq_slotE Rd V curve tL hTL hUL m
  have hslotR : ∀ m, Rd.slotAt V curve tR m = Rd.slotE χ O lR vR m := by
    intro m
    simpa [χ, O, lR, vR] using actualSlot_eq_slotE Rd V curve tR hTR hUR m
  have hslotShiftR (m : Fin N.profiles.count) : Rd.slotAt V curve tR m =
      Rd.slotE χ O lR vL m * Real.exp ((N.profiles.statePower m : ℝ) * (vR - vL)) := by
    calc
      _ = Rd.slotE χ O lR vR m := hslotR m
      _ = _ := slotE_stateShift Rd χ O lR vL vR m
  have hpowLR (m : Fin N.profiles.count) :
      Rd.powE κ D B χ O lL lR m = Rd.outerPow D V curve tL tR m := by
    unfold AnnularResidual.powE AnnularResidual.ratioE AnnularResidual.outerPow
    rw [houterLR, hactER]
  have hpowRL (m : Fin N.profiles.count) :
      Rd.powE κ D B χ O lR lL m = Rd.outerPow D V curve tR tL m := by
    unfold AnnularResidual.powE AnnularResidual.ratioE AnnularResidual.outerPow
    rw [houterRL, hactEL]
  have hslowLR : Rd.slowE κ D B χ O lL lR vL =
      Rd.slowAmpAt D V curve tL tR := by
    funext m
    refine Fin.lastCases ?_ (fun q => ?_) m
    · simp only [AnnularResidual.slowE, AnnularResidual.slowAmpAt, Fin.snoc_last]
      exact hdeltaL
    · simp only [AnnularResidual.slowE, AnnularResidual.slowAmpAt, Fin.snoc_castSucc]
      by_cases hb : N.profiles.statePower q = 0
      · simp only [if_pos hb]
        by_cases ha : N.profiles.clockPower q < 0
        · simp only [if_pos ha]
          exact (hslotL q).symm
        · simp only [if_neg ha]
          rw [hslotR q, hpowLR q]
          simp [AnnularResidual.slotE, hb]
      · simp [hb]
  have hslowRL : Rd.slowE κ D B χ O lR lL vL =
      Rd.slowAmpAt D V curve tR tL := by
    funext m
    refine Fin.lastCases ?_ (fun q => ?_) m
    · simp only [AnnularResidual.slowE, AnnularResidual.slowAmpAt, Fin.snoc_last]
      exact hdeltaR
    · simp only [AnnularResidual.slowE, AnnularResidual.slowAmpAt, Fin.snoc_castSucc]
      by_cases hb : N.profiles.statePower q = 0
      · simp only [if_pos hb]
        by_cases ha : N.profiles.clockPower q < 0
        · simp only [if_pos ha]
          rw [hslotR q]
          simp [AnnularResidual.slotE, hb]
        · simp only [if_neg ha]
          rw [hslotL q, hpowRL q]
      · simp [hb]
  have hleftF : Rd.leftE κ D false B χ O lL lR vL =
      Rd.leftAmpAt κ V curve tL tL := by
    funext m
    simp only [AnnularResidual.leftE, AnnularResidual.leftAmpAt]
    by_cases hs : leftSide κ N.profiles.statePower m
    · simp only [if_pos hs]
      rw [hslotL m]
      simp [hzLL]
    · simp [hs]
  have hexpF (m : Fin N.profiles.count) :
      Real.exp ((κ * (D : ℝ)) * (N.profiles.statePower m : ℝ) *
        Rd.dQE κ D B χ O lL lR) =
      Real.exp ((N.profiles.statePower m : ℝ) * (vR - vL)) *
        Real.exp (-(N.profiles.statePower m : ℝ) * Rd.zAt V curve tL tR) := by
    rw [← Real.exp_add]
    congr 1
    rw [hzLR]
    ring
  have hrightF : Rd.rightE κ D false B χ O lL lR vL =
      Rd.rightAmpAt κ D V curve tL tR tL := by
    funext m
    simp only [AnnularResidual.rightE, AnnularResidual.rightAmpAt]
    by_cases hs : rightSide κ N.profiles.statePower m
    · simp only [if_pos hs]
      simp
      rw [hslotShiftR m, hpowLR m, hexpF m]
      ring
    · simp [hs]
  have hexpR (m : Fin N.profiles.count) :
      Real.exp (-((κ * (D : ℝ)) * (N.profiles.statePower m : ℝ) *
        Rd.dQE κ D B χ O lR lL)) =
      Real.exp ((N.profiles.statePower m : ℝ) * (vR - vL)) *
        Real.exp (-(N.profiles.statePower m : ℝ) * Rd.zAt V curve tL tR) := by
    rw [← Real.exp_add]
    congr 1
    rw [hzRev]
    ring
  have hleftR : Rd.leftE κ D true B χ O lR lL vL =
      Rd.leftAmpAt κ V curve tR tL := by
    funext m
    simp only [AnnularResidual.leftE, AnnularResidual.leftAmpAt]
    by_cases hs : leftSide κ N.profiles.statePower m
    · simp only [if_pos hs]
      simp
      rw [hslotShiftR m, hexpR m]
      ring
    · simp [hs]
  have hrightR : Rd.rightE κ D true B χ O lR lL vL =
      Rd.rightAmpAt κ D V curve tR tL tL := by
    funext m
    simp only [AnnularResidual.rightE, AnnularResidual.rightAmpAt]
    by_cases hs : rightSide κ N.profiles.statePower m
    · simp only [if_pos hs]
      rw [hslotL m, hpowRL m]
      simp [hzLL]
    · simp [hs]
  have hinputF : Rd.inputE κ D false B χ O lL lR vL vR = Rd.zAt V curve tL tL := by
    simp [AnnularResidual.inputE, hzLL]
  have hinputR : Rd.inputE κ D true B χ O lR lL vL vR = Rd.zAt V curve tL tR := by
    simp [AnnularResidual.inputE, hzRev]
  have houtputF : Rd.outputE κ D false B χ O lL lR vL vR = Rd.zAt V curve tL tR := by
    simp [AnnularResidual.outputE, hzLR]
  have houtputR : Rd.outputE κ D true B χ O lR lL vL vR = 0 := by
    simp [AnnularResidual.outputE]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · calc
      κ * rdB L0 N.profiles.count N.factor.ordinaryCount x *
          Real.exp (LongLetterData.lgL L0 (r := N.profiles.count)
            (k := N.factor.ordinaryCount) i x) = κ * B * TL := by
              rw [hBann, hlgL, Real.exp_log hTL]
      _ = |B| * TL := by rw [hκB]
      _ = weightAt N V (curve tL) := by
        unfold weightAt logPowerWeight
        rw [append_castAdd_param]
        rfl
  · calc
      κ * rdB L0 N.profiles.count N.factor.ordinaryCount x *
          Real.exp (LongLetterData.lgR L0 (r := N.profiles.count)
            (k := N.factor.ordinaryCount) j x) = κ * B * TR := by
              rw [hBann, hlgR, Real.exp_log hTR]
      _ = |B| * TR := by rw [hκB]
      _ = weightAt N V (curve tR) := by
        unfold weightAt logPowerWeight
        rw [append_castAdd_param]
        rfl
  · exact hlgL
  · exact hlgR
  · simpa [hBann, hCann, hOann, hlgL, x] using hactEL
  · simpa [hBann, hCann, hOann, hlgR, x] using hactER
  · cases rev with
    | false =>
      have hIn : lgIn L0 i j (N := N) false x = lL := by
        simp [lgIn, hlgL]
      have hOut : lgOut L0 i j (N := N) false x = lR := by
        simp [lgOut, hlgR]
      have hadd : Rd.kargsE κ D false B χ O lL lR vL vR =
          Rd.addPhysPoint κ D V curve tL tR tL := by
        unfold AnnularResidual.kargsE AnnularResidual.addPhysPoint
        apply (additiveLayout (N.profiles.count + 1) N.profiles.count
          N.profiles.count N.factor.ordinaryCount).injective
        simp only [ContinuousLinearEquiv.apply_symm_apply]
        simp [O, hactEL, houterLR, hdeltaL, hslowLR, hleftF, hrightF, hinputF]
      simpa [AnnularResidual.addKargs, hBann, hCann, hOann, hIn, hOut,
        hlvL, hlvR, x] using hadd
    | true =>
      have hIn : lgIn L0 i j (N := N) true x = lR := by
        simp [lgIn, hlgR]
      have hOut : lgOut L0 i j (N := N) true x = lL := by
        simp [lgOut, hlgL]
      have hadd : Rd.kargsE κ D true B χ O lR lL vL vR =
          Rd.addPhysPoint κ D V curve tR tL tL := by
        unfold AnnularResidual.kargsE AnnularResidual.addPhysPoint
        apply (additiveLayout (N.profiles.count + 1) N.profiles.count
          N.profiles.count N.factor.ordinaryCount).injective
        simp only [ContinuousLinearEquiv.apply_symm_apply]
        simp [O, hactER, houterRL, hdeltaR, hslowRL, hleftR, hrightR, hinputR]
      simpa [AnnularResidual.addKargs, hBann, hCann, hOann, hIn, hOut,
        hlvL, hlvR, x] using hadd
  · cases rev with
    | false =>
      have hIn : lgIn L0 i j (N := N) false x = lL := by
        simp [lgIn, hlgL]
      have hOut : lgOut L0 i j (N := N) false x = lR := by
        simp [lgOut, hlgR]
      simpa [AnnularResidual.addOutput, hBann, hCann, hOann, hIn, hOut,
        hlvL, hlvR, x] using houtputF
    | true =>
      have hIn : lgIn L0 i j (N := N) true x = lR := by
        simp [lgIn, hlgR]
      have hOut : lgOut L0 i j (N := N) true x = lL := by
        simp [lgOut, hlgL]
      simpa [AnnularResidual.addOutput, hBann, hCann, hOann, hIn, hOut,
        hlvL, hlvR, x] using houtputR

end Hilbert16.PowerAnnuli
