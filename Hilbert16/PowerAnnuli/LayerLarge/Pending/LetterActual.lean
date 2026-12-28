import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.PowerNozero.Family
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
import Hilbert16.PowerAnnuli.LayerLarge.FieldDefs
import Hilbert16.PowerAnnuli.LayerLarge.LetterData
import Hilbert16.PowerAnnuli.LayerLarge.Pending.IncActual
import Hilbert16.PowerAnnuli.LayerLarge.Point
import Hilbert16.PowerAnnuli.LayerLarge.RoomDefs
import Hilbert16.PowerAnnuli.LayerLarge.Spec
import Hilbert16.PowerAnnuli.Short.ShortSubarc
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
/-!
# Residual layer letters: `lyLetter_actual`
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open Hilbert16.BoxKernels (sgnB rdB rdC rdO rdClockL rdStateL rdClockR rdStateR)

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : AnnulusData P ε}

section ActualReadings

open Hilbert16.BoxKernels (argOrdC argProfC mkArg mkArgC)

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

private theorem masked_readings {d a : ℕ} {A : PolynomialFieldFamily d a}
    {P : ScalarIdentityPiece A} {ε : ℝ} {N : AnnulusData P ε}
    {ω₀ : Space N.factor.ordinaryCount} {ρ₁ ρ₃ M C : ℝ}
    (Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C) (V : PolynomialVectorField)
    (curve : ℝ → Plane) (t : ℝ)
    (hT : 0 < clockAt P V (curve t)) (hU : 0 < stateAt P V (curve t)) :
    Rd.shift (argAt N V curve t) =
        Rd.shift (readArgC (readIn N (N.factor.ordinary (A.parameter V))
          (fun j => N.profiles.coefficient j (A.parameter V))
          (Real.log (clockAt P V (curve t))))) ∧
      Rd.pot (zeroProfA (argAt N V curve t)) =
        Rd.pot (zeroProfA (readArgC (readIn N (N.factor.ordinary (A.parameter V))
          (fun j => N.profiles.coefficient j (A.parameter V))
          (Real.log (clockAt P V (curve t)))))) ∧
      Rd.rest (argAt N V curve t) =
        Rd.rest (readArgC (readIn N (N.factor.ordinary (A.parameter V))
          (fun j => N.profiles.coefficient j (A.parameter V))
          (Real.log (clockAt P V (curve t))))) := by
  set y := readIn N (N.factor.ordinary (A.parameter V))
    (fun j => N.profiles.coefficient j (A.parameter V))
    (Real.log (clockAt P V (curve t)))
  have hmask : pureMask N.profiles.statePower (argAt N V curve t) = readArgC y := by
    simpa [y] using pureReadArg_eq N V curve t hT hU
  refine ⟨?_, ?_, ?_⟩
  · calc
      Rd.shift (argAt N V curve t) =
          Rd.shift (pureMask N.profiles.statePower (argAt N V curve t)) :=
        Rd.shift_pure _
      _ = Rd.shift (readArgC y) := by rw [hmask]
  · calc
      Rd.pot (zeroProfA (argAt N V curve t)) =
          Rd.pot (pureMask N.profiles.statePower (zeroProfA (argAt N V curve t))) :=
        Rd.pot_pure _
      _ = Rd.pot (zeroProfA (pureMask N.profiles.statePower (argAt N V curve t))) := by
          rw [pureMask_zeroProfA]
      _ = Rd.pot (zeroProfA (readArgC y)) := by rw [hmask]
  · calc
      Rd.rest (argAt N V curve t) =
          Rd.rest (pureMask N.profiles.statePower (argAt N V curve t)) :=
        Rd.rest_pure _
      _ = Rd.rest (readArgC y) := by rw [hmask]

private theorem actE_eq_wAt {d a : ℕ} {A : PolynomialFieldFamily d a}
    {P : ScalarIdentityPiece A} {ε : ℝ} {N : AnnulusData P ε}
    {ω₀ : Space N.factor.ordinaryCount} {ρ₁ ρ₃ M C : ℝ}
    (Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C) (κ : ℝ)
    (V : PolynomialVectorField) (curve : ℝ → Plane) (t : ℝ)
    (hT : 0 < clockAt P V (curve t)) (hU : 0 < stateAt P V (curve t))
    (hκ : κ * N.amplitude (A.parameter V) = |N.amplitude (A.parameter V)|) :
    Rd.actE κ (N.amplitude (A.parameter V))
        (fun j => N.profiles.coefficient j (A.parameter V))
        (N.factor.ordinary (A.parameter V))
        (Real.log (clockAt P V (curve t))) =
      Rd.wAt V curve t := by
  set B : ℝ := N.amplitude (A.parameter V)
  set χ : Space N.profiles.count := fun j => N.profiles.coefficient j (A.parameter V)
  set O : Space N.factor.ordinaryCount := N.factor.ordinary (A.parameter V)
  set l : ℝ := Real.log (clockAt P V (curve t))
  set y := readIn N O χ l
  obtain ⟨hshift, hpot, -⟩ := masked_readings Rd V curve t hT hU
  unfold AnnularResidual.actE AnnularResidual.actRe AnnularResidual.wAt
  rw [Real.exp_log hT, hκ]
  simp only [y, B, χ, O, l] at hshift hpot ⊢
  rw [hpot, hshift]
  rw [show (chartAlong P V curve t).1 = clockAt P V (curve t) from rfl]
  ring

private theorem gamE_eq_gammaAt {d a : ℕ} {A : PolynomialFieldFamily d a}
    {P : ScalarIdentityPiece A} {ε : ℝ} {N : AnnulusData P ε}
    {ω₀ : Space N.factor.ordinaryCount} {ρ₁ ρ₃ M C : ℝ}
    (Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C) (κ : ℝ)
    (V : PolynomialVectorField) (curve : ℝ → Plane) (t : ℝ)
    (hT : 0 < clockAt P V (curve t)) (hU : 0 < stateAt P V (curve t))
    (hκ : κ * N.amplitude (A.parameter V) = |N.amplitude (A.parameter V)|) :
    Rd.gamE κ (N.amplitude (A.parameter V))
        (fun j => N.profiles.coefficient j (A.parameter V))
        (N.factor.ordinary (A.parameter V))
        (Real.log (clockAt P V (curve t))) =
      Rd.gammaAt V curve t := by
  set B : ℝ := N.amplitude (A.parameter V)
  set χ : Space N.profiles.count := fun j => N.profiles.coefficient j (A.parameter V)
  set O : Space N.factor.ordinaryCount := N.factor.ordinary (A.parameter V)
  set l : ℝ := Real.log (clockAt P V (curve t))
  set y := readIn N O χ l
  obtain ⟨-, -, hrest⟩ := masked_readings Rd V curve t hT hU
  unfold AnnularResidual.gamE AnnularResidual.restRe AnnularResidual.gammaAt
  rw [Real.exp_log hT, hκ]
  simp only [y, B, χ, O, l] at hrest ⊢
  rw [hrest]
  rw [show (chartAlong P V curve t).1 = clockAt P V (curve t) from rfl]

private theorem pure_inner_slot {d a : ℕ} {A : PolynomialFieldFamily d a}
    {P : ScalarIdentityPiece A} {ε : ℝ} {N : AnnulusData P ε}
    {ω₀ : Space N.factor.ordinaryCount} {ρ₁ ρ₃ M C : ℝ}
    (Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C) (V : PolynomialVectorField)
    (curve : ℝ → Plane) (t : ℝ) (j : Fin N.profiles.count)
    (hT : 0 < clockAt P V (curve t)) (hU : 0 < stateAt P V (curve t))
    (hb : N.profiles.statePower j = 0) (lv : ℝ) :
    Rd.slotE (fun j => N.profiles.coefficient j (A.parameter V))
        (N.factor.ordinary (A.parameter V))
        (Real.log (clockAt P V (curve t))) lv j =
      Rd.slotAt V curve t j := by
  set χ : Space N.profiles.count := fun j => N.profiles.coefficient j (A.parameter V)
  set O : Space N.factor.ordinaryCount := N.factor.ordinary (A.parameter V)
  set lg : ℝ := Real.log (clockAt P V (curve t))
  have hslot := actualSlot_eq_slotE Rd V curve t hT hU j
  have hsh := slotE_stateShift Rd χ O lg lv (Real.log (stateAt P V (curve t))) j
  rw [hb, Rat.cast_zero, zero_mul, Real.exp_zero, mul_one] at hsh
  simp only [χ, O, lg] at hsh
  rw [← hsh]
  simpa [χ, O, lg] using hslot.symm

/-- A residual slot at `s`, written from the reference state at `tr`, is the
slot anchored at that reference state times `e^{κ b_j A}`. -/
private theorem anchored_slot {d a : ℕ} {A : PolynomialFieldFamily d a}
    {P : ScalarIdentityPiece A} {ε : ℝ} {N : AnnulusData P ε}
    {ω₀ : Space N.factor.ordinaryCount} {ρ₁ ρ₃ M C : ℝ}
    (Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C) (κ : ℝ)
    (V : PolynomialVectorField) (curve : ℝ → Plane) (tr s : ℝ)
    (j : Fin N.profiles.count)
    (hTs : 0 < clockAt P V (curve s)) (hUs : 0 < stateAt P V (curve s))
    (Aval : ℝ)
    (hz : Rd.zAt V curve tr s =
      Real.log (stateAt P V (curve s)) - Real.log (stateAt P V (curve tr)) - κ * Aval) :
    Rd.slotE (fun j => N.profiles.coefficient j (A.parameter V))
        (N.factor.ordinary (A.parameter V))
        (Real.log (clockAt P V (curve s))) (Real.log (stateAt P V (curve tr))) j *
      Real.exp (κ * (N.profiles.statePower j : ℝ) * Aval) =
      Rd.rslotAt V curve tr s j := by
  set χ : Space N.profiles.count := fun j => N.profiles.coefficient j (A.parameter V)
  set O : Space N.factor.ordinaryCount := N.factor.ordinary (A.parameter V)
  set lg : ℝ := Real.log (clockAt P V (curve s))
  set lv : ℝ := Real.log (stateAt P V (curve tr))
  set lv' : ℝ := Real.log (stateAt P V (curve s))
  have hslot := actualSlot_eq_slotE Rd V curve s hTs hUs j
  have hsh := slotE_stateShift Rd χ O lg lv lv' j
  unfold AnnularResidual.rslotAt
  simp only [χ, O, lg, lv, lv'] at hslot hsh ⊢
  rw [hslot, hsh]
  conv_rhs => rw [mul_assoc, ← Real.exp_add]
  congr 1
  congr 1
  rw [hz]
  simp only [lv, lv']
  ring

end ActualReadings

/- Proof sketch. Closest template: the proof of `AnnularResidual.addLetter_actual`
(Additive/Pending/LetterActual.lean); its private lemmas `argOrdC_argAt_eq`, `argProfC_argAt_eq`,
`readArgC_mem_baseBoxC`, `pureReadArg_eq`, `slotE_stateShift`, `actualSlot_eq_slotE` can be copied
into this file. Readings by `rdB_ann`, `rdC_ann`, `rdO_ann`, `rdClockL_ann`, `rdStateL_ann`,
`rdClockR_ann`, `rdStateR_ann`; the action increments by `lyInc_actual`, the actions and the
invariant as in its proof (`wE = wAt`, `gE = gammaAt` at every point of the piece). Kernel
arguments: both sides are `lyPoint` of the same spec (`kargs`, `kargRaw`, `physPoint`); compare
the five blocks. Rate: `lenE = σ (A₂ - A₁) = |A₂ - A₁| = lyLen` by `hpos`. Inner clock and
action: `TinE` is the clock at `lyIn σ t₁ t₂` (`hT₁`, `hT₂`), so `winE = wAt (lyIn …)`,
`QE = lyQ`. Input: `zAt V γ α t₁ = log u(t₁) - log u(α) - κ A₁ = y_F - κ A₁` (`zAt`, `actInc`,
`hyF`). Amplitudes: for `j` on the left side `rslotAt α t₁ j = slotAt t₁ j e^{-b_j zAt α t₁}`
and `slotAt t₁ j = slotE C O (log T₁) (log u(t₁)) j` (as `wE = wAt`: `slotAt`, `slotE`,
`shPowRe`; the profile `C_j T^{a_j} u^{b_j}` is real), and
`e^{b_j log u(t₁)} e^{-b_j (log u(t₁) - log u_L - κ A₁)} = e^{b_j log u_L} e^{κ b_j A₁}`
(`Real.exp_add`); the right side likewise at `t₂` with `zAt α t₂ = log u(t₂) - log u_L - κ A₂`
(no trim value needed); the anchoring powers agree with `QE = lyQ`. Parameter: `paramE` and
`lyParam` agree blockwise (pure slots: `b_j = 0`, so `slotE` does not depend on the state).
Output: `log u_R + y_B - log u_L - κ A₂ = zAt V γ α t₂` by `hyB`. -/
/-- At actual endpoints whose trim points have the trim clocks and whose trim
values are the logarithmic state displacements of the trims, the kernel
arguments of a residual layer letter are the residual layer point of the
passage from `t₁` to `t₂` (residual from the left end) and its output is the
residual at `t₂`. -/
theorem LyLetterData.lyLetter_actual (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    {V : PolynomialVectorField} (hV : V.DegreeLE d) {γ : ℝ → Plane} {α t₁ t₂ β : ℝ}
    (hL : Fin.append (A.parameter V) (planeCoordinates (γ α)) ∈ P.region)
    (h₁ : Fin.append (A.parameter V) (planeCoordinates (γ t₁)) ∈ P.region)
    (h₂ : Fin.append (A.parameter V) (planeCoordinates (γ t₂)) ∈ P.region)
    (hR : Fin.append (A.parameter V) (planeCoordinates (γ β)) ∈ P.region)
    (hdL : Fin.append (L0.param V) (planeCoordinates (γ α)) ∈ (L0.chart i).graph.base)
    (hdR : Fin.append (L0.param V) (planeCoordinates (γ β)) ∈ (L0.chart j).graph.base)
    (hκ : ampSign N V = sgnB G.κ)
    (hT₁ : clockAt P V (γ t₁) = G.T₁ (N.amplitude (A.parameter V)) (clockAt P V (γ α)))
    (hT₂ : clockAt P V (γ t₂) = G.T₂ (N.amplitude (A.parameter V)) (clockAt P V (γ β)))
    (hpos : 0 < G.lenE (N.amplitude (A.parameter V))
      (fun j => N.profiles.coefficient j (A.parameter V)) (N.factor.ordinary (A.parameter V))
      (clockAt P V (γ α)) (clockAt P V (γ β)))
    (hyF : G.opF.value (G.argsF L0 i (Fin.append (annLetterParam L0 N V)
      (endpointPair (γ α) (γ β)))) =
        Real.log (stateAt P V (γ t₁)) - Real.log (stateAt P V (γ α)))
    (hyB : G.opB.value (G.argsB L0 j (Fin.append (annLetterParam L0 N V)
      (endpointPair (γ α) (γ β)))) =
        Real.log (stateAt P V (γ t₂)) - Real.log (stateAt P V (γ β))) :
    G.kargs L0 i j (Fin.append (annLetterParam L0 N V) (endpointPair (γ α) (γ β))) =
        G.W.physPoint (sgnB G.κ * sgnB G.σ) G.σ G.D G.c G.hc V γ α t₁ t₂ ∧
      G.output L0 i j (Fin.append (annLetterParam L0 N V) (endpointPair (γ α) (γ β))) =
        G.W.Rd.zAt V γ α t₂ := by
  set Rd := G.W.Rd
  set x := Fin.append (annLetterParam L0 N V) (endpointPair (γ α) (γ β))
  set B : ℝ := N.amplitude (A.parameter V)
  set χ : Space N.profiles.count := fun q => N.profiles.coefficient q (A.parameter V)
  set O : Space N.factor.ordinaryCount := N.factor.ordinary (A.parameter V)
  set TL := clockAt P V (γ α)
  set TR := clockAt P V (γ β)
  set T1 := clockAt P V (γ t₁)
  set T2 := clockAt P V (γ t₂)
  set UL := stateAt P V (γ α)
  set UR := stateAt P V (γ β)
  set U1 := stateAt P V (γ t₁)
  set U2 := stateAt P V (γ t₂)
  set κ : ℝ := sgnB G.κ
  set σ : ℝ := sgnB G.σ
  have hTL : 0 < TL := P.positive_clock _ hL
  have hT1 : 0 < T1 := P.positive_clock _ h₁
  have hT2 : 0 < T2 := P.positive_clock _ h₂
  have hUL : 0 < UL := N.positive_state _ hL
  have hU1 : 0 < U1 := N.positive_state _ h₁
  have hU2 : 0 < U2 := N.positive_state _ h₂
  have hκB : κ * B = |B| := by
    rw [← hκ]
    unfold ampSign
    by_cases h : 0 < N.amplitude (A.parameter V)
    · simp [B, h, abs_of_pos h]
    · simp only [ampSign, B, h, ite_false, neg_one_mul]
      exact (abs_eq_neg_self.mpr (le_of_not_gt h)).symm
  have hBann : rdB L0 N.profiles.count N.factor.ordinaryCount x = B := by
    simp [x, B]
  have hCann : rdC L0 N.profiles.count N.factor.ordinaryCount x = χ := by
    simp [x, χ]
  have hOann : rdO L0 N.profiles.count N.factor.ordinaryCount x = O := by
    simp [x, O]
  have hclockL : rdClockL L0 N.profiles.count N.factor.ordinaryCount i x = TL := by
    simpa [x, TL] using rdClockL_ann L0 N V hV i (γ α) (γ β) hL hdL
  have hclockR : rdClockR L0 N.profiles.count N.factor.ordinaryCount j x = TR := by
    simpa [x, TR] using rdClockR_ann L0 N V hV j (γ α) (γ β) hR hdR
  have hstateL : rdStateL L0 N.profiles.count N.factor.ordinaryCount i x = UL := by
    simpa [x, UL] using rdStateL_ann L0 N V hV i (γ α) (γ β) hL hdL
  have hstateR : rdStateR L0 N.profiles.count N.factor.ordinaryCount j x = UR := by
    simpa [x, UR] using rdStateR_ann L0 N V hV j (γ α) (γ β) hR hdR
  have hyF' : G.opF.value (G.argsF L0 i x) = Real.log U1 - Real.log UL := by
    simpa [x, U1, UL] using hyF
  have hyB' : G.opB.value (G.argsB L0 j x) = Real.log U2 - Real.log UR := by
    simpa [x, U2, UR] using hyB
  have hT1eq : T1 = G.T₁ B TL := by simpa [T1, B, TL] using hT₁
  have hT2eq : T2 = G.T₂ B TR := by simpa [T2, B, TR] using hT₂
  have hwα : Rd.wAt V γ α = G.wE B χ O TL := by
    simpa [Rd, LyLetterData.wE, B, χ, O, TL, κ] using
      (actE_eq_wAt Rd κ V γ α hTL hUL hκB).symm
  have hw1 : Rd.wAt V γ t₁ = G.wE B χ O T1 := by
    simpa [Rd, LyLetterData.wE, B, χ, O, T1, κ] using
      (actE_eq_wAt Rd κ V γ t₁ hT1 hU1 hκB).symm
  have hw2 : Rd.wAt V γ t₂ = G.wE B χ O T2 := by
    simpa [Rd, LyLetterData.wE, B, χ, O, T2, κ] using
      (actE_eq_wAt Rd κ V γ t₂ hT2 hU2 hκB).symm
  have hgα : Rd.gammaAt V γ α = G.gE B χ O TL := by
    simpa [Rd, LyLetterData.gE, B, χ, O, TL, κ] using
      (gamE_eq_gammaAt Rd κ V γ α hTL hUL hκB).symm
  have hz_act (s : ℝ) : Rd.zAt V γ α s =
      Real.log (stateAt P V (γ s)) - Real.log (stateAt P V (γ α)) -
        κ * Rd.actInc V γ α s := by
    unfold AnnularResidual.zAt AnnularResidual.actInc
    rw [hκ]
    rw [show (chartAlong P V γ s).2 = stateAt P V (γ s) from rfl,
      show (chartAlong P V γ α).2 = stateAt P V (γ α) from rfl]
    ring
  have hinc₁ : G.inc₁ B χ O TL = Rd.actInc V γ α t₁ := by
    unfold LyLetterData.inc₁ LyLetterData.incE AnnularResidual.actInc
    rw [← hT1eq, hw1, hwα, hgα]
  have hinc₂ : G.inc₂ B χ O TL TR = Rd.actInc V γ α t₂ := by
    unfold LyLetterData.inc₂ LyLetterData.incE AnnularResidual.actInc
    rw [← hT2eq, hw2, hwα, hgα]
  have hlen_eq : G.lenE B χ O TL TR = Rd.lyLen V γ α t₁ t₂ := by
    unfold LyLetterData.lenE AnnularResidual.lyLen
    rw [hinc₁, hinc₂]
    have hdiff : 0 < σ * (Rd.actInc V γ α t₂ - Rd.actInc V γ α t₁) := by
      simpa [LyLetterData.lenE, hinc₁, hinc₂, σ, B, χ, O, TL, TR] using hpos
    cases hσb : G.σ
    · simp only [σ, sgnB, hσb, Bool.false_eq_true, ite_false, neg_one_mul] at hdiff ⊢
      have hneg : Rd.actInc V γ α t₂ - Rd.actInc V γ α t₁ < 0 := by linarith
      rw [abs_of_neg hneg]
    · simp only [σ, sgnB, hσb, ite_true, one_mul] at hdiff ⊢
      exact (abs_of_pos hdiff).symm
  have hwin : G.winE B χ O TL TR =
      Rd.wAt V γ (AnnularResidual.lyIn G.σ t₁ t₂) := by
    unfold LyLetterData.winE LyLetterData.TinE AnnularResidual.lyIn
    cases hσb : G.σ
    · simp only [Bool.false_eq_true, ite_false]
      rw [← hT2eq]
      exact hw2.symm
    · simp only [ite_true]
      rw [← hT1eq]
      exact hw1.symm
  have hQ : G.QE B χ O TL TR = Rd.lyQ G.σ V γ α t₁ t₂ := by
    unfold LyLetterData.QE AnnularResidual.lyQ
    rw [hwin, hlen_eq]
  have hratio1 : G.QE B χ O TL TR / G.wE B χ O (G.T₁ B TL) =
      Rd.lyQ G.σ V γ α t₁ t₂ / Rd.wAt V γ t₁ := by
    rw [hQ, ← hT1eq, hw1]
  have hratio2 : G.QE B χ O TL TR / G.wE B χ O (G.T₂ B TR) =
      Rd.lyQ G.σ V γ α t₁ t₂ / Rd.wAt V γ t₂ := by
    rw [hQ, ← hT2eq, hw2]
  have hz1 : Rd.zAt V γ α t₁ = Real.log U1 - Real.log UL - κ * G.inc₁ B χ O TL := by
    rw [hz_act, hinc₁]
  have hz2 : Rd.zAt V γ α t₂ = Real.log U2 - Real.log UL - κ * G.inc₂ B χ O TL TR := by
    rw [hz_act, hinc₂]
  have hleft : G.leftE B χ O TL UL TR =
      Rd.lyLeftAmp (κ * σ) G.σ V γ α t₁ t₂ := by
    funext m
    unfold LyLetterData.leftE AnnularResidual.lyLeftAmp
    by_cases hs : leftSide (κ * σ) N.profiles.statePower m
    · rw [ite_eq_left hs, ite_eq_left hs]
      have hanc := anchored_slot Rd κ V γ α t₁ m hT1 hU1 (G.inc₁ B χ O TL) hz1
      rw [show Real.log (G.T₁ B TL) = Real.log T1 by rw [hT1eq]]
      have hslot : G.W.Rd.slotE χ O (Real.log T1) (Real.log UL) m *
          Real.exp (sgnB G.κ * (N.profiles.statePower m : ℝ) * G.inc₁ B χ O TL) =
          Rd.rslotAt V γ α t₁ m := by
        simpa [Rd, χ, O, T1, UL, κ] using hanc
      cases hσb : G.σ
      · simp only [Bool.false_eq_true, ite_false]
        rw [hratio1, hslot, hσb]
      · simp only [ite_true, mul_one]
        exact hslot
    · rw [ite_eq_right hs, ite_eq_right hs]
  have hright : G.rightE B χ O TL UL TR =
      Rd.lyRightAmp (κ * σ) G.σ V γ α t₁ t₂ := by
    funext m
    unfold LyLetterData.rightE AnnularResidual.lyRightAmp
    by_cases hs : rightSide (κ * σ) N.profiles.statePower m
    · rw [ite_eq_left hs, ite_eq_left hs]
      have hanc := anchored_slot Rd κ V γ α t₂ m hT2 hU2 (G.inc₂ B χ O TL TR) hz2
      rw [show Real.log (G.T₂ B TR) = Real.log T2 by rw [hT2eq]]
      have hslot : G.W.Rd.slotE χ O (Real.log T2) (Real.log UL) m *
          Real.exp (sgnB G.κ * (N.profiles.statePower m : ℝ) * G.inc₂ B χ O TL TR) =
          Rd.rslotAt V γ α t₂ m := by
        simpa [Rd, χ, O, T2, UL, κ] using hanc
      cases hσb : G.σ
      · simp only [Bool.false_eq_true, ite_false, mul_one]
        exact hslot
      · simp only [ite_true]
        rw [hratio2, hslot, hσb]
    · rw [ite_eq_right hs, ite_eq_right hs]
  have hzin : G.zinE B χ O TL (Real.log U1 - Real.log UL) = Rd.zAt V γ α t₁ := by
    unfold LyLetterData.zinE
    rw [hz1]
  have hparam : G.paramE B χ O TL UL TR = Rd.lyParam G.σ V γ α t₁ t₂ := by
    unfold LyLetterData.paramE AnnularResidual.lyParam
    apply congr_arg₂ (Hilbert16.BoxKernels.mkArg O)
    · ext m
      refine Fin.lastCases ?_ (fun q => ?_) m
      · simp only [Fin.snoc_last]
        rw [show G.gE B χ O TL = Rd.gammaAt V γ α from hgα.symm, hwin]
      · simp only [Fin.snoc_castSucc]
        by_cases hb : N.profiles.statePower q = 0
        · simp only [ite_eq_left hb]
          have hTin : G.TinE B TL TR =
              clockAt P V (γ (AnnularResidual.lyIn G.σ t₁ t₂)) := by
            unfold LyLetterData.TinE AnnularResidual.lyIn
            cases hσb : G.σ
            · simp only [Bool.false_eq_true, ite_false]
              exact hT2eq.symm
            · simp only [ite_true]
              exact hT1eq.symm
          rw [show Real.log (G.TinE B TL TR) =
              Real.log (clockAt P V (γ (AnnularResidual.lyIn G.σ t₁ t₂))) by rw [hTin]]
          cases hσb : G.σ
          · simp only [AnnularResidual.lyIn, Bool.false_eq_true, ite_false]
            simpa [Rd, χ, O, UL] using
              pure_inner_slot Rd V γ t₂ q hT2 hU2 hb (Real.log UL)
          · simp only [AnnularResidual.lyIn, ite_true]
            simpa [Rd, χ, O, UL] using
              pure_inner_slot Rd V γ t₁ q hT1 hU1 hb (Real.log UL)
        · simp [hb]
    · rw [hlen_eq, hwin]
  have hout : G.outRaw B χ O TL UL TR UR (Real.log U2 - Real.log UR) = Rd.zAt V γ α t₂ := by
    unfold LyLetterData.outRaw
    rw [hz2]
    ring
  refine ⟨?_, ?_⟩
  · have hkraw : G.kargs L0 i j x =
        G.kargRaw B χ O TL UL TR (Real.log U1 - Real.log UL) := by
      simp only [LyLetterData.kargs]
      rw [hyF', hBann, hCann, hOann, hclockL, hstateL, hclockR]
    rw [hkraw]
    unfold LyLetterData.kargRaw LyRoom.physPoint
    dsimp only [lyPoint]
    congr 1
    refine Prod.ext ?_ (Prod.ext hleft (Prod.ext hright (Prod.ext hzin hparam)))
    rw [AnnularResidual.lyRate, hlen_eq]
  · have hraw : G.output L0 i j x =
        G.outRaw B χ O TL UL TR UR (Real.log U2 - Real.log UR) := by
      simp only [LyLetterData.output]
      rw [hyB', hBann, hCann, hOann, hclockL, hstateL, hclockR, hstateR]
    rw [hraw, hout]

end Hilbert16.PowerAnnuli
