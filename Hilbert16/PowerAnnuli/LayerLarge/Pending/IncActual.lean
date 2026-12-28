import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.PowerNozero.Family
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.Additive.LetterRaw
import Hilbert16.PowerAnnuli.Additive.LetterRead
import Hilbert16.PowerAnnuli.Additive.ResidualBase
import Hilbert16.PowerAnnuli.Additive.ResidualLemmas
import Hilbert16.PowerAnnuli.Additive.ResidualPath
import Hilbert16.PowerAnnuli.AnnularDiagonal
import Hilbert16.PowerAnnuli.ClassCovers
import Hilbert16.PowerAnnuli.Engines
import Hilbert16.PowerAnnuli.LayerLarge.LetterData
import Hilbert16.PowerAnnuli.LayerLarge.Point
import Hilbert16.PowerAnnuli.LayerLarge.RoomDefs
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ChartDynamics
/-!
# Residual layer letters: `lyInc_actual`
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open Hilbert16.BoxKernels (sgnB argOrdC argProfC mkArg mkArgC)

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : AnnulusData P ε}

private theorem lyInc_profiles_exp (X : ScalarProfiles a) (p : Space a) (τ u : ℝ)
    (hτ : 0 < τ) (hu : 0 < u) (j : Fin X.count) :
    X.value p τ u j = X.coefficient j p *
      Real.exp ((X.clockPower j : ℝ) * Real.log τ + (X.statePower j : ℝ) * Real.log u) := by
  simp only [ScalarProfiles.value, Real.rpow_eq_pow]
  rw [Real.rpow_def_of_pos hτ, Real.rpow_def_of_pos hu, mul_assoc, ← Real.exp_add]
  congr 2
  ring

private theorem lyInc_argOrd (V : PolynomialVectorField) (curve : ℝ → Plane) (t : ℝ) :
    argOrdC (argAt N V curve t) = complexify (N.factor.ordinary (A.parameter V)) := by
  funext j
  simp [argAt, annArgC, argOrdC, mkArg, complexify]

private theorem lyInc_argProf (V : PolynomialVectorField) (curve : ℝ → Plane) (t : ℝ) :
    argProfC (argAt N V curve t) = complexify (N.profiles.value (A.parameter V)
      (chartAlong P V curve t).1 (chartAlong P V curve t).2) := by
  funext j
  simp [argAt, annArgC, argProfC, mkArg, complexify]

private theorem lyInc_pureRead (V : PolynomialVectorField) (curve : ℝ → Plane) (t : ℝ)
    (hT : 0 < clockAt P V (curve t)) (hU : 0 < stateAt P V (curve t)) :
    pureMask N.profiles.statePower (argAt N V curve t) =
      readArgC (readIn N (N.factor.ordinary (A.parameter V))
        (fun j => N.profiles.coefficient j (A.parameter V))
        (Real.log (clockAt P V (curve t)))) := by
  let O := N.factor.ordinary (A.parameter V)
  let χ : Space N.profiles.count := fun j => N.profiles.coefficient j (A.parameter V)
  let l := Real.log (clockAt P V (curve t))
  have hprof : maskProf N.profiles.statePower (argProfC (argAt N V curve t)) =
      complexify (pureY N χ l) := by
    rw [lyInc_argProf]
    funext j
    by_cases hj : N.profiles.statePower j = 0
    · have hval : N.profiles.value (A.parameter V)
          (chartAlong P V curve t).1 (chartAlong P V curve t).2 j =
          N.profiles.coefficient j (A.parameter V) *
            Real.exp ((N.profiles.clockPower j : ℝ) * Real.log (clockAt P V (curve t)) +
              (N.profiles.statePower j : ℝ) * Real.log (stateAt P V (curve t))) := by
        change N.profiles.value (A.parameter V) (clockAt P V (curve t))
          (stateAt P V (curve t)) j = _
        exact lyInc_profiles_exp N.profiles (A.parameter V) _ _ hT hU j
      simp only [maskProf, if_pos hj]
      change (N.profiles.value (A.parameter V)
        (chartAlong P V curve t).1 (chartAlong P V curve t).2 j : ℂ) =
        (pureY N χ l j : ℂ)
      rw [congrArg (fun z : ℝ => (z : ℂ)) hval]
      simp [pureY, χ, l, hj]
    · simp only [maskProf, if_neg hj]
      change (0 : ℂ) = (pureY N χ l j : ℂ)
      simp [pureY, χ, l, hj]
  rw [pureMask_eq, hprof, lyInc_argOrd]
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

private theorem lyInc_end_eq (G : LyLetterData N) (V : PolynomialVectorField)
    (curve : ℝ → Plane) (s : ℝ)
    (hreg : Fin.append (A.parameter V) (planeCoordinates (curve s)) ∈ P.region)
    (hκ : ampSign N V = sgnB G.κ) :
    G.wE (N.amplitude (A.parameter V))
        (fun j => N.profiles.coefficient j (A.parameter V))
        (N.factor.ordinary (A.parameter V)) (clockAt P V (curve s)) =
      G.W.Rd.wAt V curve s ∧
    G.gE (N.amplitude (A.parameter V))
        (fun j => N.profiles.coefficient j (A.parameter V))
        (N.factor.ordinary (A.parameter V)) (clockAt P V (curve s)) =
      G.W.Rd.gammaAt V curve s := by
  let B := N.amplitude (A.parameter V)
  let χ : Space N.profiles.count := fun j => N.profiles.coefficient j (A.parameter V)
  let O := N.factor.ordinary (A.parameter V)
  let T := clockAt P V (curve s)
  have hT : 0 < T := P.positive_clock _ hreg
  have hU : 0 < stateAt P V (curve s) := N.positive_state _ hreg
  have hκB : sgnB G.κ * B = |B| := by
    rw [← hκ]
    unfold ampSign
    split_ifs with hpos
    · rw [one_mul, abs_of_pos hpos]
    · rw [abs_of_nonpos (le_of_not_gt hpos)]
      ring
  have hmask : pureMask N.profiles.statePower (argAt N V curve s) =
      readArgC (readIn N O χ (Real.log T)) := by
    simpa [O, χ, T] using lyInc_pureRead V curve s hT hU
  have hpot : G.W.Rd.pot (zeroProfA (argAt N V curve s)) =
      G.W.Rd.pot (zeroProfA (readArgC (readIn N O χ (Real.log T)))) := by
    calc
      _ = G.W.Rd.pot (pureMask N.profiles.statePower (zeroProfA (argAt N V curve s))) :=
        G.W.Rd.pot_pure _
      _ = G.W.Rd.pot (zeroProfA (pureMask N.profiles.statePower (argAt N V curve s))) := by
        rw [pureMask_zeroProfA]
      _ = _ := by rw [hmask]
  have hrest : G.W.Rd.rest (argAt N V curve s) =
      G.W.Rd.rest (readArgC (readIn N O χ (Real.log T))) := by
    calc
      _ = G.W.Rd.rest (pureMask N.profiles.statePower (argAt N V curve s)) :=
        G.W.Rd.rest_pure _
      _ = _ := by rw [hmask]
  have hshift : G.W.Rd.shift (argAt N V curve s) =
      G.W.Rd.shift (readArgC (readIn N O χ (Real.log T))) := by
    calc
      _ = G.W.Rd.shift (pureMask N.profiles.statePower (argAt N V curve s)) :=
        G.W.Rd.shift_pure _
      _ = _ := by rw [hmask]
  have hwread : G.W.Rd.wAt V curve s =
      |B| * T * G.W.Rd.actRe (readIn N O χ (Real.log T)) := by
    change |B| * T * (G.W.Rd.pot (zeroProfA (argAt N V curve s))).re *
        (G.W.Rd.shift (argAt N V curve s)).re = _
    rw [hpot, hshift, AnnularResidual.actRe]
    ring
  have hgread : G.W.Rd.gammaAt V curve s =
      |B| * T * G.W.Rd.restRe (readIn N O χ (Real.log T)) := by
    change |B| * T * (G.W.Rd.rest (argAt N V curve s)).re = _
    rw [hrest, AnnularResidual.restRe]
  refine ⟨?_, ?_⟩
  · calc
      G.wE B χ O T = sgnB G.κ * B * Real.exp (Real.log T) *
          G.W.Rd.actRe (readIn N O χ (Real.log T)) := rfl
      _ = sgnB G.κ * B * T * G.W.Rd.actRe (readIn N O χ (Real.log T)) := by
        rw [Real.exp_log hT]
      _ = |B| * T * G.W.Rd.actRe (readIn N O χ (Real.log T)) := by rw [hκB]
      _ = G.W.Rd.wAt V curve s := hwread.symm
  · calc
      G.gE B χ O T = sgnB G.κ * B * Real.exp (Real.log T) *
          G.W.Rd.restRe (readIn N O χ (Real.log T)) := rfl
      _ = sgnB G.κ * B * T * G.W.Rd.restRe (readIn N O χ (Real.log T)) := by
        rw [Real.exp_log hT]
      _ = |B| * T * G.W.Rd.restRe (readIn N O χ (Real.log T)) := by rw [hκB]
      _ = G.W.Rd.gammaAt V curve s := hgread.symm

/- Proof sketch. The readings carry no box condition: with `B = A`, `C`, `O` the field block,
`T = clockAt` and `κ B = |A|` (`hκ`, `ampSign`), at every point `z` of the piece
`argAt` and `readArgC (readIn N O C (log T))` have the same ordinary block and state slot `0`,
and the pure profiles agree (`pureY`: `C_j e^{a_j log T} = C_j T^{a_j}` for `b_j = 0`,
`ScalarProfiles.value`, `Real.rpow_def_of_pos`); so `pot ∘ zeroProfA`, `shift` and `rest` agree
(`pot_read`, `shift_pure`, `rest_pure`, `pureMask`: the fast profiles are masked) and
`wE B C O T = wAt V γ s`, `gE B C O T_L = gammaAt V γ α` (`actE`, `actRe`, `gamE`, `restRe`,
`wAt`, `gammaAt`; `Real.exp_log`). Then `inc₁`, `inc₂` unfold to `actInc V γ α t₁`,
`actInc V γ α t₂` (`incE`, `actInc`; the clocks by `hT₁`, `hT₂` and `rdClockL_ann`,
`rdClockR_ann`). -/
/-- At actual endpoints whose trim points have the trim clocks, the action
increments of a residual layer letter are the actual action increments from
the left end. -/
theorem LyLetterData.lyInc_actual (G : LyLetterData N)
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
    (hT₂ : clockAt P V (γ t₂) = G.T₂ (N.amplitude (A.parameter V)) (clockAt P V (γ β))) :
    G.inc₁ (N.amplitude (A.parameter V)) (fun j => N.profiles.coefficient j (A.parameter V))
        (N.factor.ordinary (A.parameter V)) (clockAt P V (γ α)) =
        G.W.Rd.actInc V γ α t₁ ∧
      G.inc₂ (N.amplitude (A.parameter V)) (fun j => N.profiles.coefficient j (A.parameter V))
        (N.factor.ordinary (A.parameter V)) (clockAt P V (γ α)) (clockAt P V (γ β)) =
        G.W.Rd.actInc V γ α t₂ := by
  have hα := lyInc_end_eq G V γ α hL hκ
  have h₁w := (lyInc_end_eq G V γ t₁ h₁ hκ).1
  have h₂w := (lyInc_end_eq G V γ t₂ h₂ hκ).1
  set B := N.amplitude (A.parameter V)
  set Cf : Space N.profiles.count := fun j => N.profiles.coefficient j (A.parameter V)
  set O := N.factor.ordinary (A.parameter V)
  set TL := clockAt P V (γ α)
  set TR := clockAt P V (γ β)
  constructor
  · calc
      G.inc₁ B Cf O TL = G.incE B Cf O TL (G.T₁ B TL) := rfl
      _ = G.incE B Cf O TL (clockAt P V (γ t₁)) := by rw [← hT₁]
      _ = G.wE B Cf O (clockAt P V (γ t₁)) - G.wE B Cf O TL +
            G.gE B Cf O TL *
              Real.log (G.wE B Cf O (clockAt P V (γ t₁)) / G.wE B Cf O TL) := rfl
      _ = G.W.Rd.wAt V γ t₁ - G.W.Rd.wAt V γ α +
            G.W.Rd.gammaAt V γ α *
              Real.log (G.W.Rd.wAt V γ t₁ / G.W.Rd.wAt V γ α) := by
          rw [h₁w, hα.1, hα.2]
      _ = G.W.Rd.actInc V γ α t₁ := rfl
  · calc
      G.inc₂ B Cf O TL TR = G.incE B Cf O TL (G.T₂ B TR) := rfl
      _ = G.incE B Cf O TL (clockAt P V (γ t₂)) := by rw [← hT₂]
      _ = G.wE B Cf O (clockAt P V (γ t₂)) - G.wE B Cf O TL +
            G.gE B Cf O TL *
              Real.log (G.wE B Cf O (clockAt P V (γ t₂)) / G.wE B Cf O TL) := rfl
      _ = G.W.Rd.wAt V γ t₂ - G.W.Rd.wAt V γ α +
            G.W.Rd.gammaAt V γ α *
              Real.log (G.W.Rd.wAt V γ t₂ / G.W.Rd.wAt V γ α) := by
          rw [h₂w, hα.1, hα.2]
      _ = G.W.Rd.actInc V γ α t₂ := rfl

end Hilbert16.PowerAnnuli
