import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.AnnulusDataDyn
import Hilbert16.TerminalAnnuli.L2Rates
import Hilbert16.TerminalAnnuli.L3Frame
import Hilbert16.TerminalAnnuli.L3FrameRates
/-!
# Frame-uniform constants of the small-slope cover

The slope bound, the fast-rate constant bound, the straightened profile
bound and the displacement/amplitude bounds are fixed from the frame alone.
One tolerance serves every annulus fitting the frame: all smallness
conditions of the straightened cells are monotone in the profile count, the
factor bound and the factor radius.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint
open scoped Real

/-- The frame bound on cell fast-rate constants. -/
def frameFastK (F : TerminalAnalyticFrame) : ℝ :=
  (F.analyticBound * (4 / 3) + 2) / frameRF F

theorem frameFastK_pos (F : TerminalAnalyticFrame) : 0 < frameFastK F := by
  unfold frameFastK
  have := frameRF_pos F
  have := F.analyticBound_positive
  positivity

/-- The frame slope bound of small-slope cells. -/
def l3SlopeBound (F : TerminalAnalyticFrame) : ℝ :=
  min (frameSlope F) (frameDelta F / 32)

theorem l3SlopeBound_pos (F : TerminalAnalyticFrame) : 0 < l3SlopeBound F := by
  unfold l3SlopeBound
  exact lt_min (frameSlope_pos F) (by linarith [frameDelta_pos F])

theorem l3SlopeBound_le (F : TerminalAnalyticFrame) : l3SlopeBound F ≤ frameSlope F :=
  min_le_left _ _

/-- The frame profile exponential (independent of the tolerance). -/
def l3E0 (F : TerminalAnalyticFrame) : ℝ :=
  Real.exp (frameBetaMax F * (2 * π * frameDen F))

/-- The frame straightened profile bound at tolerance `ε`. -/
def l3y0 (F : TerminalAnalyticFrame) (ε : ℝ) : ℝ := ε * l3E0 F

/-- The frame displacement coefficient (so `Zb ≤ frameZbC · ε`). -/
def frameZbC (F : TerminalAnalyticFrame) : ℝ :=
  l3SlopeBound F * frameFastK F * (2 * (F.profileCountBound * l3E0 F)) *
    (2 / (frameAlphaMin F / 2))

/-- The frame displacement bound at tolerance `ε`. -/
def frameZb (F : TerminalAnalyticFrame) (ε : ℝ) : ℝ := frameZbC F * ε

/-- The frame large-amplitude coefficient. -/
def frameBigC (F : TerminalAnalyticFrame) : ℝ :=
  2 * l3E0 F * Real.exp (frameBetaMax F * (2 * frameZbC F * 1))

/-- The frame profile radius of cell specs. -/
def frameRhoX3 (F : TerminalAnalyticFrame) : ℝ :=
  min (frameR0 F) (frameRF F) * Real.exp (-(frameBetaMax F * 1))

/-- The frame amplitude cap of cell specs. -/
def frameAmax (F : TerminalAnalyticFrame) : ℝ :=
  2 * l3SlopeBound F + frameDelta F

/-- The frame variation threshold of cell specs. -/
def frameBigTarget3 (F : TerminalAnalyticFrame) : ℝ :=
  ((1 - 1 / 2) / 4) /
    (2 * (frameAmax F * (2 * (4 * F.analyticBound / 3))) / frameRhoX3 F *
      ((F.profileCountBound : ℝ) * (2 / (frameAlphaMin F / 2))) + 1)

/-- Smallness of the tolerance in the small-slope regime. -/
structure L3Small {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {ε : ℝ} (N : AnnulusData P ε) (F : TerminalAnalyticFrame) :
    Prop where
  eps_pos : 0 < ε
  eps_radius : ε < N.factor.radius / 2
  eps_straight : ε ≤ frameStraightEps F
  eps_e0 : ε ≤ frameEps0 F
  eps_one : ε ≤ 1
  y0_frame : (N.profiles.count : ℝ) * l3y0 F ε < frameRF F
  y0_frame' : l3y0 F ε < frameRF F
  smallK_frame : frameBetaMax F * l3SlopeBound F * (frameFastK F * l3y0 F ε) ≤
    frameAlphaMin F / 4
  big_profile : frameBigC F * ε ≤ frameRhoX3 F / 4
  big_state : frameBigC F * ε ≤ frameBigTarget3 F

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
def l3Eta (F : TerminalAnalyticFrame) : ℝ :=
  min (F.room / 4)
    (min (frameStraightEps F)
      (min (frameEps0 F)
        (min 1
          (min (frameRF F / ((F.profileCountBound : ℝ) * l3E0 F + 1))
            (min (frameRF F / (l3E0 F + 1))
              (min ((frameAlphaMin F / 4) /
                  (frameBetaMax F * l3SlopeBound F * (frameFastK F * l3E0 F) + 1))
                (min (frameRhoX3 F / 4 / (frameBigC F + 1))
                  (frameBigTarget3 F / (frameBigC F + 1)))))))))

theorem frameRhoX3_pos (F : TerminalAnalyticFrame) : 0 < frameRhoX3 F := by
  unfold frameRhoX3
  have := frameR0_pos F
  have := frameRF_pos F
  positivity

theorem frameBigTarget3_pos (F : TerminalAnalyticFrame) : 0 < frameBigTarget3 F := by
  unfold frameBigTarget3
  have := frameRhoX3_pos F
  have := F.analyticBound_positive
  have := frameAlphaMin_pos F
  refine div_pos (by norm_num) ?_
  have hAmax0 : 0 ≤ frameAmax F := by
    unfold frameAmax
    have := l3SlopeBound_pos F
    have := frameDelta_pos F
    positivity
  have : 0 ≤ 2 * (frameAmax F * (2 * (4 * F.analyticBound / 3))) / frameRhoX3 F *
      ((F.profileCountBound : ℝ) * (2 / (frameAlphaMin F / 2))) := by positivity
  linarith

theorem l3Eta_pos (F : TerminalAnalyticFrame) : 0 < l3Eta F := by
  unfold l3Eta
  have hR := F.room_positive
  have hS := frameStraightEps_pos F
  have hE := frameEps0_pos F
  have hF := frameRF_pos F
  have hA := frameAlphaMin_pos F
  have hR3 := frameRhoX3_pos F
  have hB3 := frameBigTarget3_pos F
  have hB := frameBetaMax_pos F
  have hSl := l3SlopeBound_pos F
  have hK := frameFastK_pos F
  have hE0 : 0 < l3E0 F := by unfold l3E0; positivity
  have hBigC : 0 < frameBigC F := by unfold frameBigC; positivity
  have hcnt : 0 ≤ (F.profileCountBound : ℝ) := by positivity
  refine lt_min (by linarith) (lt_min hS (lt_min hE (lt_min one_pos
    (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (lt_min (by positivity) (by positivity))))))))

/-- The frame tolerance gives all small-slope smallness conditions. -/
theorem l3_small_of_frame (F : TerminalAnalyticFrame)
    {ε : ℝ} (N : AnnulusData P ε) (hfit : N.FitsFrame F) (hε : 0 < ε)
    (hη : ε ≤ l3Eta F) : L3Small N F := by
  have hcount : (N.profiles.count : ℝ) ≤ F.profileCountBound := by
    exact_mod_cast hfit.1.1
  have hroom : F.room ≤ N.factor.radius := hfit.2.1.2.2
  have hcount0 : 0 ≤ (N.profiles.count : ℝ) := by positivity
  have hE0 : 0 < l3E0 F := by unfold l3E0; positivity
  have hη1 : ε ≤ F.room / 4 := le_trans hη (min_le_left _ _)
  have hη2 : ε ≤ frameStraightEps F :=
    le_trans hη (le_trans (min_le_right _ _) (min_le_left _ _))
  have hη3 : ε ≤ frameEps0 F :=
    le_trans hη (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hη4 : ε ≤ 1 :=
    le_trans hη (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
  have hη5 : ε ≤ frameRF F / ((F.profileCountBound : ℝ) * l3E0 F + 1) :=
    le_trans hη (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))))
  have hη6 : ε ≤ frameRF F / (l3E0 F + 1) :=
    le_trans hη (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))))
  have hη7 : ε ≤ (frameAlphaMin F / 4) /
      (frameBetaMax F * l3SlopeBound F * (frameFastK F * l3E0 F) + 1) :=
    le_trans hη (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))))))
  have hη8 : ε ≤ frameRhoX3 F / 4 / (frameBigC F + 1) :=
    le_trans hη (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))))))
  have hη9 : ε ≤ frameBigTarget3 F / (frameBigC F + 1) :=
    le_trans hη (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))))))
  have hF := frameRF_pos F
  have hE0 : 0 < l3E0 F := by unfold l3E0; positivity
  have hBigC : 0 < frameBigC F := by unfold frameBigC; positivity
  refine ⟨hε, by linarith, hη2, hη3, hη4, ?_, ?_, ?_, ?_, ?_⟩
  · show (N.profiles.count : ℝ) * (ε * l3E0 F) < frameRF F
    have h1 : (N.profiles.count : ℝ) * (ε * l3E0 F) ≤
        (F.profileCountBound : ℝ) * (ε * l3E0 F) :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    have h2 : (F.profileCountBound : ℝ) * (ε * l3E0 F) =
        ((F.profileCountBound : ℝ) * l3E0 F) * ε := by ring
    rw [h2] at h1
    have h3 : ((F.profileCountBound : ℝ) * l3E0 F) * ε < frameRF F := by
      have hden : 0 < (F.profileCountBound : ℝ) * l3E0 F + 1 := by positivity
      have := (le_div_iff₀ hden).mp hη5
      nlinarith
    linarith
  · show ε * l3E0 F < frameRF F
    have hden : 0 < l3E0 F + 1 := by positivity
    have := (le_div_iff₀ hden).mp hη6
    nlinarith
  · show frameBetaMax F * l3SlopeBound F * (frameFastK F * (ε * l3E0 F)) ≤
      frameAlphaMin F / 4
    have hden : 0 < frameBetaMax F * l3SlopeBound F * (frameFastK F * l3E0 F) + 1 := by
      have := frameBetaMax_pos F
      have := l3SlopeBound_pos F
      have := frameFastK_pos F
      positivity
    have h := (le_div_iff₀ hden).mp hη7
    have e : frameBetaMax F * l3SlopeBound F * (frameFastK F * (ε * l3E0 F)) =
        (frameBetaMax F * l3SlopeBound F * (frameFastK F * l3E0 F)) * ε := by ring
    rw [e]
    linarith
  · show frameBigC F * ε ≤ frameRhoX3 F / 4
    have hden : 0 < frameBigC F + 1 := by linarith
    have := (le_div_iff₀ hden).mp hη8
    linarith
  · show frameBigC F * ε ≤ frameBigTarget3 F
    have hden : 0 < frameBigC F + 1 := by linarith
    have := (le_div_iff₀ hden).mp hη9
    linarith

#print axioms l3_small_of_frame

end Hilbert16.TerminalAnnuli
