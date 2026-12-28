import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.AnnulusDataDyn
import Hilbert16.TerminalAnnuli.L2Rates
import Hilbert16.TerminalAnnuli.L3Cell
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3FactorField
import Hilbert16.TerminalAnnuli.L3Frame
import Hilbert16.TerminalAnnuli.L3FrameCell
import Hilbert16.TerminalAnnuli.L3FrameData
import Hilbert16.TerminalAnnuli.L3FrameRates
import Hilbert16.TerminalAnnuli.L3PathBounds
import Hilbert16.TerminalAnnuli.L3PathEst
import Hilbert16.TerminalAnnuli.L3PathFull
import Hilbert16.TerminalAnnuli.L3SpecData
import Hilbert16.TerminalAnnuli.L3TopData
import Hilbert16.TerminalAnnuli.L3Zero
import Hilbert16.TerminalAnnuli.LogAtlas
/-!
# Numeric facts of frame straightening cells

At an actual ordinary center of an annulus fitting a frame, the
straightening cell inherits frame-uniform radii, and the tolerance
conditions of `L3Small` give every numeric hypothesis of the straightened
letters: path-smallness, the slope-rate bounds and the center bounds. All
identifications with frame constants are definitional.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint
open scoped Real

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

set_option maxHeartbeats 1000000 in
/-- The fast-rate constant of a frame straightening cell is frame-bounded. -/
theorem l3cell_fastK_le (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusData P ε)
    (F : TerminalAnalyticFrame) (hfit : N.FitsFrame F)
    (q : Space N.factor.ordinaryCount)
    (hq : ball (cellCenter (r := N.profiles.count) q) N.factor.radius ⊆
      N.factor.field.domain)
    (hnorm : N.factor.field.realValue (Fin.append (Fin.append q (0 : Space N.profiles.count))
      (fun _ : Fin 1 => (0 : ℝ))) = 1) :
    (l3FrameCellData C N F hfit q hq hnorm).T.fastK ≤ frameFastK F := by
  have hrF := l3FrameCell_rF N F hfit q hq hnorm
  have hB : N.factor.field.bound ≤ F.analyticBound := hfit.2.1.2.1
  have hrFpos := frameRF_pos F
  have e1 : (l3FrameCellData C N F hfit q hq hnorm).T.F.bound =
      N.factor.field.bound := rfl
  have e2 : (l3FrameCellData C N F hfit q hq hnorm).T.rF ≥ frameRF F := hrF
  unfold L3Setup.fastK frameFastK
  have hTpos : 0 < (l3FrameCellData C N F hfit q hq hnorm).T.rF :=
    lt_of_lt_of_le hrFpos e2
  rw [div_le_div_iff₀ hTpos hrFpos]
  have hnum : N.factor.field.bound * (4 / 3) + 2 ≤
      F.analyticBound * (4 / 3) + 2 := by linarith
  have hden : 0 ≤ (l3FrameCellData C N F hfit q hq hnorm).T.rF := by
    have := (l3FrameCellData C N F hfit q hq hnorm).T.rF_pos
    linarith
  nlinarith [hnum, e2, hB, N.factor.field.bound_positive, F.analyticBound_positive]

set_option maxHeartbeats 1000000 in
/-- All numeric hypotheses of the straightened letters at an actual center. -/
theorem l3_cell_facts (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusData P ε)
    (F : TerminalAnalyticFrame) (hfit : N.FitsFrame F)
    (h00 : ∀ j, N.profiles.clockPower j = 0 → N.profiles.statePower j ≠ 0)
    (q : Space N.factor.ordinaryCount)
    (hq : ball (cellCenter (r := N.profiles.count) q) N.factor.radius ⊆
      N.factor.field.domain)
    (hnorm : N.factor.field.realValue (Fin.append (Fin.append q (0 : Space N.profiles.count))
      (fun _ : Fin 1 => (0 : ℝ))) = 1)
    (κ : ℚ) (hκ : κ = 1 ∨ κ = -1)
    (hm : N.statePower = 1) (hc : N.clockPower = 0)
    (hε : ε < N.factor.radius / 2) (hsm : L3Small N F) :
    let Z := l3FrameCellData C N F hfit q hq hnorm
    let R := l3FrameRates C N F hfit h00 κ hκ (l3SlopeBound F)
      (l3SlopeBound_pos F).le (l3SlopeBound_le F)
    Z.T.PathSmall ε ∧ ε ≤ Z.ε₀ ∧ R.βmax = Z.T.βmax ∧ R.slope = l3SlopeBound F ∧
      R.am = frameAlphaMin F ∧ Z.T.o0 = complexify q ∧
      (N.profiles.count : ℝ) * Z.y0 < Z.T.rF ∧ Z.y0 < Z.T.rF ∧
      Z.T.fastK ≤ frameFastK F ∧ Z.y0 = l3y0 F ε ∧
      R.βmax * R.slope * (Z.T.fastK * Z.y0) ≤ R.am / 4 ∧
      ‖complexify q - Z.T.o0‖ ≤ Z.T.δ / 4 := by
  have hT0 : (l3FrameCellData C N F hfit q hq hnorm).T.o0 = complexify q := rfl
  have hRβ : (l3FrameRates C N F hfit h00 κ hκ (l3SlopeBound F)
      (l3SlopeBound_pos F).le (l3SlopeBound_le F)).βmax =
      (l3FrameCellData C N F hfit q hq hnorm).T.βmax := rfl
  have hRslope : (l3FrameRates C N F hfit h00 κ hκ (l3SlopeBound F)
      (l3SlopeBound_pos F).le (l3SlopeBound_le F)).slope = l3SlopeBound F := rfl
  have hRam : (l3FrameRates C N F hfit h00 κ hκ (l3SlopeBound F)
      (l3SlopeBound_pos F).le (l3SlopeBound_le F)).am = frameAlphaMin F := rfl
  have hβm : (l3FrameCellData C N F hfit q hq hnorm).T.βmax = frameBetaMax F := rfl
  have hDD : (l3FrameCellData C N F hfit q hq hnorm).T.D = frameDen F := rfl
  have hy0 : (l3FrameCellData C N F hfit q hq hnorm).y0 = l3y0 F ε := by
    unfold L3CellData.y0 l3y0 l3E0
    rw [hβm, hDD]
  have hs : (l3FrameCellData C N F hfit q hq hnorm).T.PathSmall ε :=
    l3FrameCell_small N F hfit q hq hnorm hsm.eps_pos hsm.eps_straight
  have hε0 : ε ≤ (l3FrameCellData C N F hfit q hq hnorm).ε₀ := hsm.eps_e0
  have hrF := l3FrameCell_rF N F hfit q hq hnorm
  have hry : (N.profiles.count : ℝ) *
      (l3FrameCellData C N F hfit q hq hnorm).y0 <
      (l3FrameCellData C N F hfit q hq hnorm).T.rF := by
    rw [hy0]
    exact lt_of_lt_of_le hsm.y0_frame hrF
  have hy0r : (l3FrameCellData C N F hfit q hq hnorm).y0 <
      (l3FrameCellData C N F hfit q hq hnorm).T.rF := by
    rw [hy0]
    exact lt_of_lt_of_le hsm.y0_frame' hrF
  have hfastK := l3cell_fastK_le C N F hfit q hq hnorm
  have hsmallK : (l3FrameRates C N F hfit h00 κ hκ (l3SlopeBound F)
        (l3SlopeBound_pos F).le (l3SlopeBound_le F)).βmax *
        (l3FrameRates C N F hfit h00 κ hκ (l3SlopeBound F)
          (l3SlopeBound_pos F).le (l3SlopeBound_le F)).slope *
        ((l3FrameCellData C N F hfit q hq hnorm).T.fastK *
          (l3FrameCellData C N F hfit q hq hnorm).y0) ≤
        (l3FrameRates C N F hfit h00 κ hκ (l3SlopeBound F)
          (l3SlopeBound_pos F).le (l3SlopeBound_le F)).am / 4 := by
    rw [hRβ, hRslope, hRam, hy0, hβm]
    have h0 : 0 ≤ frameBetaMax F := (frameBetaMax_pos F).le
    have h1 : 0 ≤ l3SlopeBound F := (l3SlopeBound_pos F).le
    have h2 : 0 ≤ l3y0 F ε := by
      have hE0 : 0 < l3E0 F := by unfold l3E0; positivity
      unfold l3y0
      exact mul_nonneg hsm.eps_pos.le hE0.le
    have h3 : (l3FrameCellData C N F hfit q hq hnorm).T.fastK * l3y0 F ε ≤
        frameFastK F * l3y0 F ε :=
      mul_le_mul_of_nonneg_right hfastK h2
    have h4 : frameBetaMax F * l3SlopeBound F * ((l3FrameCellData C N F hfit q hq hnorm).T.fastK * l3y0 F ε) ≤
        frameBetaMax F * l3SlopeBound F * (frameFastK F * l3y0 F ε) :=
      mul_le_mul_of_nonneg_left h3 (mul_nonneg h0 h1)
    linarith [hsm.smallK_frame]
  have ho0r : ‖complexify q - (l3FrameCellData C N F hfit q hq hnorm).T.o0‖ ≤
      (l3FrameCellData C N F hfit q hq hnorm).T.δ / 4 := by
    rw [hT0, sub_self, norm_zero]
    have := (l3FrameCellData C N F hfit q hq hnorm).T.δ_pos
    linarith
  exact ⟨hs, hε0, hRβ, hRslope, hRam, hT0, hry, hy0r, hfastK, hy0, hsmallK, ho0r⟩

#print axioms l3cell_fastK_le
#print axioms l3_cell_facts

set_option maxHeartbeats 1000000 in
/-- The straightened factor bound of a frame cell. -/
theorem l3cell_factor_bound (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusData P ε)
    (F : TerminalAnalyticFrame) (hfit : N.FitsFrame F)
    (q : Space N.factor.ordinaryCount)
    (hq : ball (cellCenter (r := N.profiles.count) q) N.factor.radius ⊆
      N.factor.field.domain)
    (hnorm : N.factor.field.realValue (Fin.append (Fin.append q (0 : Space N.profiles.count))
      (fun _ : Fin 1 => (0 : ℝ))) = 1) :
    (l3FrameCellData C N F hfit q hq hnorm).T.field.bound ≤
      4 * F.analyticBound / 3 := by
  have e : (l3FrameCellData C N F hfit q hq hnorm).T.field.bound =
      N.factor.field.bound * (4 / 3) := rfl
  have hB : N.factor.field.bound ≤ F.analyticBound := hfit.2.1.2.1
  linarith

end Hilbert16.TerminalAnnuli
