import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.AnnulusDataDyn
import Hilbert16.TerminalAnnuli.L2Rates
import Hilbert16.TerminalAnnuli.L2Room
import Hilbert16.TerminalAnnuli.L3BigRooms
import Hilbert16.TerminalAnnuli.L3CellFacts
import Hilbert16.TerminalAnnuli.L3CoverData
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3FactorField
import Hilbert16.TerminalAnnuli.L3Frame
import Hilbert16.TerminalAnnuli.L3FrameRates
import Hilbert16.TerminalAnnuli.L3SpecData
import Hilbert16.TerminalAnnuli.L3TopData
import Hilbert16.TerminalAnnuli.L3Zero
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogReverse
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.RoomFit
/-!
# Mixed rooms of small-slope cell specs at slope centers

At a slope center of a straightening cell, the logarithmic spec inherits
frame-level radii, so the tolerance conditions of `L3Small` give large trim
rooms and a library room with its library. Trim lengths are chosen at cover
assembly once library amplitudes are known.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

set_option maxHeartbeats 1000000 in
theorem frameAmax_pos (F : TerminalAnalyticFrame) : 0 < frameAmax F := by
  unfold frameAmax
  have := l3SlopeBound_pos F
  have := frameDelta_pos F
  positivity

/-- Large trim rooms and a library room at a slope center. -/
theorem l3_m_cell_rooms (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusData P ε)
    (F : TerminalAnalyticFrame) (hfit : N.FitsFrame F)
    (Z : L3CellData C N)
    {κ : ℚ} (R : L3Rates Z.S0 (l3aq C N) N.profiles.statePower κ)
    (sl : ℝ) (hRslope : R.slope = sl) (hRam : R.am = frameAlphaMin F)
    (o0r : Space N.factor.ordinaryCount) (pc : ℝ)
    (ho0r : ‖complexify o0r - Z.T.o0‖ ≤ Z.T.δ / 4)
    (hρη : frameDelta F / 4 ≤ Z.T.δ / 4)
    (hρX : frameRhoX3 F * Real.exp (Z.T.βmax * 1) ≤ min Z.T.r0 Z.T.rF)
    (hAmax : |pc| + frameDelta F / 4 ≤ frameAmax F)
    (hcount : (N.profiles.count : ℝ) ≤ F.profileCountBound)
    (hFb : Z.T.field.bound ≤ 4 * F.analyticBound / 3)
    (hsm : L3Small N F) :
    ∃ (M1 : MixedRoom (l3SpecData Z.T R Z.hβ o0r ho0r pc (frameAmax F)
          (frameAmax_pos F) 1 (frameDelta F / 4) (frameRhoX3 F) (by norm_num)
          (div_pos (frameDelta_pos F) (by norm_num)) (frameRhoX3_pos F)
          hρη (by exact hρX) hAmax).spec)
      (M2 : MixedRoom (l3SpecData Z.T R Z.hβ o0r ho0r pc (frameAmax F)
          (frameAmax_pos F) 1 (frameDelta F / 4) (frameRhoX3 F) (by norm_num)
          (div_pos (frameDelta_pos F) (by norm_num)) (frameRhoX3_pos F)
          hρη (by exact hρX) hAmax).reverse.spec)
      (M : MixedRoom (l3SpecData Z.T R Z.hβ o0r ho0r pc (frameAmax F)
          (frameAmax_pos F) 1 (frameDelta F / 4) (frameRhoX3 F) (by norm_num)
          (div_pos (frameDelta_pos F) (by norm_num)) (frameRhoX3_pos F)
          hρη (by exact hρX) hAmax).spec)
      (lib : RetestablePrimitiveLibrary (.mixed (l3SpecData Z.T R Z.hβ o0r ho0r pc
          (frameAmax F) (frameAmax_pos F) 1 (frameDelta F / 4) (frameRhoX3 F) (by norm_num)
          (div_pos (frameDelta_pos F) (by norm_num)) (frameRhoX3_pos F)
          hρη (by exact hρX) hAmax).spec (M.certificate rfl))),
      frameBigC F * ε ≤ M1.amp ∧ frameBigC F * ε ≤ M2.amp ∧
      M1.pSlack = frameDelta F / 4 / 2 ∧ M1.maxSlope = sl + 2 ∧
      M2.pSlack = frameDelta F / 4 / 2 ∧ M2.maxSlope = sl + 2 ∧
      M.inRad ≤ 1 / 2 ∧ M.pSlack ≤ frameDelta F / 4 / 2 ∧ M.maxSlope = sl + 2 ∧
      RoomFit M1 ∧ RoomFit M2 := by
  have hA : 0 < frameAmax F := frameAmax_pos F
  have hρη0 : 0 < frameDelta F / 4 := by
    have := frameDelta_pos F
    positivity
  have hρX0 : 0 < frameRhoX3 F := frameRhoX3_pos F
  have hb : 0 < frameBigC F * ε := by
    have hE : 0 < frameBigC F := by unfold frameBigC l3E0; positivity
    exact mul_pos hE hsm.eps_pos
  -- profile radius is the frame radius by construction
  have hprof : (l3SpecData Z.T R Z.hβ o0r ho0r pc (frameAmax F) hA 1 (frameDelta F / 4)
      (frameRhoX3 F) (by norm_num) hρη0 hρX0 hρη hρX hAmax).profileRadius =
      frameRhoX3 F := rfl
  have hb2 : frameBigC F * ε ≤ (l3SpecData Z.T R Z.hβ o0r ho0r pc (frameAmax F) hA 1
      (frameDelta F / 4) (frameRhoX3 F) (by norm_num) hρη0 hρX0 hρη hρX
      hAmax).profileRadius / 4 := by
    rw [hprof]
    exact hsm.big_profile
  -- variation threshold dominates the frame threshold
  have hstate : (l3SpecData Z.T R Z.hβ o0r ho0r pc (frameAmax F) hA 1 (frameDelta F / 4)
      (frameRhoX3 F) (by norm_num) hρη0 hρX0 hρη hρX hAmax).stateRadius = 1 := rfl
  have hlow : (l3SpecData Z.T R Z.hβ o0r ho0r pc (frameAmax F) hA 1 (frameDelta F / 4)
      (frameRhoX3 F) (by norm_num) hρη0 hρX0 hρη hρX hAmax).lower = R.am / 2 := rfl
  have hb3 : frameBigC F * ε ≤ bigTarget (l3SpecData Z.T R Z.hβ o0r ho0r pc (frameAmax F)
      hA 1 (frameDelta F / 4) (frameRhoX3 F) (by norm_num) hρη0 hρX0 hρη hρX hAmax)
      (1 / 2) := by
    have hcards := fast_cards_le (l3SpecData Z.T R Z.hβ o0r ho0r pc (frameAmax F) hA 1
      (frameDelta F / 4) (frameRhoX3 F) (by norm_num) hρη0 hρX0 hρη hρX hAmax)
    unfold bigTarget
    rw [hstate, hprof, hlow, hRam]
    have hAmax0 : 0 ≤ frameAmax F := hA.le
    have hAB := F.analyticBound_positive
    have hρ3 := frameRhoX3_pos F
    have hAm := frameAlphaMin_pos F
    have hcnt0 : 0 ≤ (N.profiles.count : ℝ) := by positivity
    have hfb : (l3SpecData Z.T R Z.hβ o0r ho0r pc (frameAmax F) hA 1 (frameDelta F / 4)
        (frameRhoX3 F) (by norm_num) hρη0 hρX0 hρη hρX hAmax).factor.bound ≤
        4 * F.analyticBound / 3 := by
      have e : (l3SpecData Z.T R Z.hβ o0r ho0r pc (frameAmax F) hA 1 (frameDelta F / 4)
          (frameRhoX3 F) (by norm_num) hρη0 hρX0 hρη hρX hAmax).factor =
          Z.T.field := rfl
      rw [e]
      exact hFb
    have hden_mono : 2 * (frameAmax F * (2 * (4 * F.analyticBound / 3))) / frameRhoX3 F *
          ((F.profileCountBound : ℝ) * (2 / (frameAlphaMin F / 2))) ≥
        2 * (frameAmax F * (2 * (l3SpecData Z.T R Z.hβ o0r ho0r pc (frameAmax F) hA 1
          (frameDelta F / 4) (frameRhoX3 F) (by norm_num) hρη0 hρX0 hρη hρX
          hAmax).factor.bound)) / frameRhoX3 F *
          ((N.profiles.count : ℝ) * (2 / (frameAlphaMin F / 2))) := by
      gcongr
    have hAm2 : 0 < frameAlphaMin F / 2 := div_pos hAm (by norm_num)
    have h2div : (0 : ℝ) ≤ 2 / (frameAlphaMin F / 2) :=
      div_nonneg (by norm_num) hAm2.le
    have hcntB : (0 : ℝ) ≤ (F.profileCountBound : ℝ) := by positivity
    have hnnF : (0 : ℝ) ≤ 2 * (frameAmax F * (2 * (4 * F.analyticBound / 3))) /
        frameRhoX3 F * ((F.profileCountBound : ℝ) * (2 / (frameAlphaMin F / 2))) :=
      mul_nonneg
        (div_nonneg
          (mul_nonneg (by norm_num)
            (mul_nonneg hAmax0
              (mul_nonneg (by norm_num)
                (div_nonneg (mul_nonneg (by norm_num) hAB.le) (by norm_num)))))
          hρ3.le)
        (mul_nonneg hcntB h2div)
    have h2div : (0 : ℝ) ≤ 2 / (frameAlphaMin F / 2) := by positivity
    have hbig : frameBigC F * ε ≤ frameBigTarget3 F := hsm.big_state
    unfold frameBigTarget3 at hbig
    have hnum : (0 : ℝ) < (1 - 1 / 2) / 4 := by norm_num
    have hdenF : 0 < 2 * (frameAmax F * (2 * (4 * F.analyticBound / 3))) / frameRhoX3 F *
        ((F.profileCountBound : ℝ) * (2 / (frameAlphaMin F / 2))) + 1 := by
      linarith [hnnF]
    have hfb0 : (0 : ℝ) < (l3SpecData Z.T R Z.hβ o0r ho0r pc (frameAmax F) hA 1
        (frameDelta F / 4) (frameRhoX3 F) (by norm_num) hρη0 hρX0 hρη hρX
        hAmax).factor.bound :=
      (l3SpecData Z.T R Z.hβ o0r ho0r pc (frameAmax F) hA 1 (frameDelta F / 4)
        (frameRhoX3 F) (by norm_num) hρη0 hρX0 hρη hρX hAmax).factor.bound_positive
    have hnnD : (0 : ℝ) ≤ 2 * (frameAmax F * (2 * (l3SpecData Z.T R Z.hβ o0r ho0r pc
        (frameAmax F) hA 1 (frameDelta F / 4) (frameRhoX3 F) (by norm_num) hρη0 hρX0
        hρη hρX hAmax).factor.bound)) / frameRhoX3 F *
        ((N.profiles.count : ℝ) * (2 / (frameAlphaMin F / 2))) :=
      mul_nonneg
        (div_nonneg
          (mul_nonneg (by norm_num)
            (mul_nonneg hAmax0
              (mul_nonneg (by norm_num) hfb0.le)))
          hρ3.le)
        (mul_nonneg hcnt0 h2div)
    have hdenD : 0 < 2 * (frameAmax F * (2 * (l3SpecData Z.T R Z.hβ o0r ho0r pc
        (frameAmax F) hA 1 (frameDelta F / 4) (frameRhoX3 F) (by norm_num) hρη0 hρX0
        hρη hρX hAmax).factor.bound)) / frameRhoX3 F *
        ((N.profiles.count : ℝ) * (2 / (frameAlphaMin F / 2))) + 1 := by
      linarith [hnnD]
    calc frameBigC F * ε ≤ ((1 - 1 / 2) / 4) /
          (2 * (frameAmax F * (2 * (4 * F.analyticBound / 3))) / frameRhoX3 F *
            ((F.profileCountBound : ℝ) * (2 / (frameAlphaMin F / 2))) + 1) := hbig
      _ ≤ ((1 - 1 / 2) / 4) /
          (2 * (frameAmax F * (2 * (l3SpecData Z.T R Z.hβ o0r ho0r pc (frameAmax F) hA 1
            (frameDelta F / 4) (frameRhoX3 F) (by norm_num) hρη0 hρX0 hρη hρX
            hAmax).factor.bound)) / frameRhoX3 F *
            ((N.profiles.count : ℝ) * (2 / (frameAlphaMin F / 2))) + 1) := by
        apply div_le_div_of_nonneg_left hnum.le hdenD
        linarith [hden_mono]
  have hiR : (1 / 2 : ℝ) < (l3SpecData Z.T R Z.hβ o0r ho0r pc (frameAmax F) hA 1
      (frameDelta F / 4) (frameRhoX3 F) (by norm_num) hρη0 hρX0 hρη hρX
      hAmax).stateRadius := by
    show (1 / 2 : ℝ) < 1
    norm_num
  have hpR : frameDelta F / 4 / 2 < (l3SpecData Z.T R Z.hβ o0r ho0r pc (frameAmax F) hA 1
      (frameDelta F / 4) (frameRhoX3 F) (by norm_num) hρη0 hρX0 hρη hρX
      hAmax).parameterRadius := by
    show frameDelta F / 4 / 2 < frameDelta F / 4
    have := frameDelta_pos F
    linarith
  have hmSlope : (l3SpecData Z.T R Z.hβ o0r ho0r pc (frameAmax F) hA 1 (frameDelta F / 4)
      (frameRhoX3 F) (by norm_num) hρη0 hρX0 hρη hρX hAmax).slope + 1 < sl + 2 := by
    have e : (l3SpecData Z.T R Z.hβ o0r ho0r pc (frameAmax F) hA 1 (frameDelta F / 4)
        (frameRhoX3 F) (by norm_num) hρη0 hρX0 hρη hρX hAmax).slope = sl := by
      have : (l3SpecData Z.T R Z.hβ o0r ho0r pc (frameAmax F) hA 1 (frameDelta F / 4)
          (frameRhoX3 F) (by norm_num) hρη0 hρX0 hρη hρX hAmax).slope = R.slope := rfl
      rw [this, hRslope]
    rw [e]
    linarith
  have hspec_state : (l3SpecData Z.T R Z.hβ o0r ho0r pc (frameAmax F) hA 1
      (frameDelta F / 4) (frameRhoX3 F) (by norm_num) hρη0 hρX0 hρη hρX
      hAmax).spec.stateRadius = 1 := rfl
  have hspec_param : (l3SpecData Z.T R Z.hβ o0r ho0r pc (frameAmax F) hA 1
      (frameDelta F / 4) (frameRhoX3 F) (by norm_num) hρη0 hρX0 hρη hρX
      hAmax).spec.parameterRadius = frameDelta F / 4 := rfl
  have hspec_slope : (l3SpecData Z.T R Z.hβ o0r ho0r pc (frameAmax F) hA 1
      (frameDelta F / 4) (frameRhoX3 F) (by norm_num) hρη0 hρX0 hρη hρX
      hAmax).spec.slopeLimit = sl := by
    have e1 : (l3SpecData Z.T R Z.hβ o0r ho0r pc (frameAmax F) hA 1
        (frameDelta F / 4) (frameRhoX3 F) (by norm_num) hρη0 hρX0 hρη hρX
        hAmax).spec.slopeLimit =
        (l3SpecData Z.T R Z.hβ o0r ho0r pc (frameAmax F) hA 1 (frameDelta F / 4)
          (frameRhoX3 F) (by norm_num) hρη0 hρX0 hρη hρX hAmax).slope := rfl
    rw [e1]
    have e2 : (l3SpecData Z.T R Z.hβ o0r ho0r pc (frameAmax F) hA 1
        (frameDelta F / 4) (frameRhoX3 F) (by norm_num) hρη0 hρX0 hρη hρX
        hAmax).slope = sl := by
      have e3 : (l3SpecData Z.T R Z.hβ o0r ho0r pc (frameAmax F) hA 1
          (frameDelta F / 4) (frameRhoX3 F) (by norm_num) hρη0 hρX0 hρη hρX
          hAmax).slope = R.slope := rfl
      rw [e3, hRslope]
    rw [e2]
  have hb3' : frameBigC F * ε ≤ bigTarget (l3SpecData Z.T R Z.hβ o0r ho0r pc (frameAmax F)
      hA 1 (frameDelta F / 4) (frameRhoX3 F) (by norm_num) hρη0 hρX0 hρη hρX hAmax)
      (1 / 4) := hb3.trans (bigTarget_anti _ (by norm_num))
  have hiR' : (1 / 4 : ℝ) < (l3SpecData Z.T R Z.hβ o0r ho0r pc (frameAmax F) hA 1
      (frameDelta F / 4) (frameRhoX3 F) (by norm_num) hρη0 hρX0 hρη hρX
      hAmax).stateRadius := by
    show (1 / 4 : ℝ) < 1
    norm_num
  obtain ⟨M1, M2, M, lib, h1, h2, hp1, hm1, hp2, hm2, hMi, hMp, hMs, hf1, hf2⟩ :=
    l3_m_rooms (l3SpecData Z.T R Z.hβ o0r ho0r pc (frameAmax F) hA 1 (frameDelta F / 4)
      (frameRhoX3 F) (by norm_num) hρη0 hρX0 hρη hρX hAmax) (frameBigC F * ε) (1 / 4)
      (frameDelta F / 4 / 2) (sl + 2) hb hb2 hb3' (by norm_num) hiR'
      (by have := frameDelta_pos F; positivity)
      hpR hmSlope (1 / 2) (frameDelta F / 4 / 2) (sl + 2) (by norm_num)
      (by rw [hspec_state]; norm_num) (by have h := frameDelta_pos F; linarith)
      (by rw [hspec_param]; have h := frameDelta_pos F; linarith)
      (by rw [hspec_slope]; norm_num)
      (by show (1 / 4 : ℝ) < 1 / 3; norm_num)
      (by show 2 * (frameDelta F / 4 / 2) ≤ frameDelta F / 4; linarith)
  exact ⟨M1, M2, M, lib, h1, h2, hp1, hm1, hp2, hm2, hMi, hMp, hMs, hf1, hf2⟩

#print axioms l3_m_cell_rooms

end Hilbert16.TerminalAnnuli
