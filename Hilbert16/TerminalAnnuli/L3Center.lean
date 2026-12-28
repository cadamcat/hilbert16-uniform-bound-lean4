import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.AnnulusDataDyn
import Hilbert16.TerminalAnnuli.L2Orientation
import Hilbert16.TerminalAnnuli.L2Rates
import Hilbert16.TerminalAnnuli.L3Cell
import Hilbert16.TerminalAnnuli.L3CellFacts
import Hilbert16.TerminalAnnuli.L3Compact
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3FactorField
import Hilbert16.TerminalAnnuli.L3Frame
import Hilbert16.TerminalAnnuli.L3FrameCell
import Hilbert16.TerminalAnnuli.L3FrameData
import Hilbert16.TerminalAnnuli.L3FrameRates
import Hilbert16.TerminalAnnuli.L3MxBase
import Hilbert16.TerminalAnnuli.L3PathBounds
import Hilbert16.TerminalAnnuli.L3PathEst
import Hilbert16.TerminalAnnuli.L3PathFull
import Hilbert16.TerminalAnnuli.L3Rep
import Hilbert16.TerminalAnnuli.L3Route
import Hilbert16.TerminalAnnuli.L3SpecData
import Hilbert16.TerminalAnnuli.L3TopData
import Hilbert16.TerminalAnnuli.L3Zero
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.SubarcClock
/-!
# The small-slope logarithmic catalog with nonzero amplitude

Every limit of actual ordinary blocks is a center of a straightening frame
cell: the distance bound and the normalization of the factor pass to
limits. The small-slope catalog near each such center, for each amplitude
sign, has finitely many letters; finitely many centers cover the compact
set of ordinary blocks, and the reversed clock covers decreasing subarcs.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

set_option maxHeartbeats 4000000 in
/-- The small-slope catalog near a frame cell center, for one amplitude
sign. -/
theorem l3_center (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusData P ε)
    (F : TerminalAnalyticFrame) (hfit : N.FitsFrame F)
    (h00 : ∀ j, N.profiles.clockPower j = 0 → N.profiles.statePower j ≠ 0)
    (hm : N.statePower = 1) (hc : N.clockPower = 0)
    (hε : ε < N.factor.radius / 2) (hsm : L3Small N F) (Lit : L3LiteralSystems C N)
    (q : Space N.factor.ordinaryCount)
    (hq : ball (cellCenter (r := N.profiles.count) q) N.factor.radius ⊆
      N.factor.field.domain)
    (hnorm : N.factor.field.realValue (Fin.append (Fin.append q (0 : Space N.profiles.count))
      (fun _ : Fin 1 => (0 : ℝ))) = 1)
    (κ : ℚ) (hκ : κ = 1 ∨ κ = -1) :
    ∃ rad > 0, ∃ letters : List TerminalLetter, ∀ V, V.DegreeLE d →
      ∀ curve start finish, ScalarSubarc P V curve start finish →
      ‖N.factor.ordinary (A.parameter V) - q‖ < rad →
      0 < (κ : ℝ) * signedAmpD C N (A.parameter V) →
      |signedAmpD C N (A.parameter V)| * (3 / 2) ≤ l3SlopeBound F →
      (C.sign : ℝ) * logClockAlong P V curve start <
        (C.sign : ℝ) * logClockAlong P V curve finish →
      ∃ L ∈ letters, Nonempty (TerminalSubarc L V curve start finish) := by
  obtain ⟨hs, hε0, hRβ, hRslope, hRam, hT0, hry, hy0r, hfK, hy0, hsmallK, ho0r⟩ :=
    l3_cell_facts C N F hfit h00 q hq hnorm κ hκ hm hc hε hsm
  have hδ : frameDelta F ≤ (l3FrameCellData C N F hfit q hq hnorm).T.δ :=
    l3FrameCell_delta N F hfit q hq hnorm
  have hr0 : frameR0 F ≤ (l3FrameCellData C N F hfit q hq hnorm).T.r0 :=
    l3FrameCell_r0 N F hfit q hq hnorm
  have hrF : frameRF F ≤ (l3FrameCellData C N F hfit q hq hnorm).T.rF :=
    l3FrameCell_rF N F hfit q hq hnorm
  have hβm : (l3FrameCellData C N F hfit q hq hnorm).T.βmax = frameBetaMax F := rfl
  have hsl := l3SlopeBound_pos F
  have hδ0 := frameDelta_pos F
  have hsl32 : l3SlopeBound F ≤ frameDelta F / 32 := min_le_right _ _
  have hslAmax : l3SlopeBound F + frameDelta F / 4 ≤ frameAmax F := by
    unfold frameAmax; linarith
  have hAmax0 : |(0 : ℝ)| + frameDelta F / 4 ≤ frameAmax F := by
    rw [abs_zero]; unfold frameAmax; linarith
  have hρη : frameDelta F / 4 ≤ (l3FrameCellData C N F hfit q hq hnorm).T.δ / 4 := by
    linarith
  have hρX : frameRhoX3 F * Real.exp ((l3FrameCellData C N F hfit q hq hnorm).T.βmax * 1) ≤
      min (l3FrameCellData C N F hfit q hq hnorm).T.r0
        (l3FrameCellData C N F hfit q hq hnorm).T.rF := by
    rw [hβm]
    unfold frameRhoX3
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    exact min_le_min hr0 hrF
  have hcount : (N.profiles.count : ℝ) ≤ F.profileCountBound := by exact_mod_cast hfit.1.1
  have hFb := l3cell_factor_bound C N F hfit q hq hnorm
  have hβmin : ∀ j ∈ (l3FrameCellData C N F hfit q hq hnorm).S0,
      frameBetaMin F ≤ |(N.profiles.statePower j : ℝ)| := fun j hj =>
    frameBetaMin_le F _ (hfit.1.2 j) (h00 j (by
      have hj' : j ∈ zeroClock N := hj
      simpa [zeroClock] using hj'))
  have hE0 : 0 < l3E0 F := by unfold l3E0; positivity
  have hZbC : 0 ≤ frameZbC F := by
    unfold frameZbC
    have := frameFastK_pos F
    have := frameAlphaMin_pos F
    have : (0 : ℝ) ≤ F.profileCountBound := Nat.cast_nonneg _
    positivity
  have hZb : (l3FrameCellData C N F hfit q hq hnorm).Zb
      (l3FrameRates C N F hfit h00 κ hκ (l3SlopeBound F)
        (l3SlopeBound_pos F).le (l3SlopeBound_le F)).slope
      (l3FrameRates C N F hfit h00 κ hκ (l3SlopeBound F)
        (l3SlopeBound_pos F).le (l3SlopeBound_le F)).am ≤ frameZbC F * ε := by
    unfold L3CellData.Zb frameZbC
    rw [hRslope, hRam, hy0]
    unfold l3y0
    have hK0 := (l3FrameCellData C N F hfit q hq hnorm).T.fastK_nonneg
    have hc1 : 0 ≤ (2 : ℝ) / (frameAlphaMin F / 2) := by
      have := frameAlphaMin_pos F; positivity
    have hA1 : l3SlopeBound F * (l3FrameCellData C N F hfit q hq hnorm).T.fastK ≤
        l3SlopeBound F * frameFastK F := mul_le_mul_of_nonneg_left hfK hsl.le
    have hB1 : 2 * ((N.profiles.count : ℝ) * l3E0 F) ≤
        2 * ((F.profileCountBound : ℝ) * l3E0 F) := by
      have := mul_le_mul_of_nonneg_right hcount hE0.le
      linarith
    have hε0' := hsm.eps_pos.le
    calc l3SlopeBound F * (l3FrameCellData C N F hfit q hq hnorm).T.fastK *
          (2 * ((N.profiles.count : ℝ) * (ε * l3E0 F))) * (2 / (frameAlphaMin F / 2))
        = l3SlopeBound F * (l3FrameCellData C N F hfit q hq hnorm).T.fastK *
          (2 * ((N.profiles.count : ℝ) * l3E0 F)) * (2 / (frameAlphaMin F / 2)) * ε := by
          ring
      _ ≤ l3SlopeBound F * frameFastK F * (2 * ((F.profileCountBound : ℝ) * l3E0 F)) *
          (2 / (frameAlphaMin F / 2)) * ε := by
          apply mul_le_mul_of_nonneg_right _ hε0'
          apply mul_le_mul_of_nonneg_right _ hc1
          exact mul_le_mul hA1 hB1 (by positivity) (by
            have := frameFastK_pos F; positivity)
  have hbig2 : (l3FrameCellData C N F hfit q hq hnorm).y0 *
      Real.exp ((l3FrameRates C N F hfit h00 κ hκ (l3SlopeBound F)
        (l3SlopeBound_pos F).le (l3SlopeBound_le F)).βmax *
        (2 * (l3FrameCellData C N F hfit q hq hnorm).Zb
          (l3FrameRates C N F hfit h00 κ hκ (l3SlopeBound F)
            (l3SlopeBound_pos F).le (l3SlopeBound_le F)).slope
          (l3FrameRates C N F hfit h00 κ hκ (l3SlopeBound F)
            (l3SlopeBound_pos F).le (l3SlopeBound_le F)).am)) ≤
      frameBigC F * ε / 2 := by
    rw [hy0, hRβ, hβm]
    unfold l3y0 frameBigC
    have hb := (frameBetaMax_pos F).le
    have hle : frameBetaMax F * (2 * (l3FrameCellData C N F hfit q hq hnorm).Zb
          (l3FrameRates C N F hfit h00 κ hκ (l3SlopeBound F)
            (l3SlopeBound_pos F).le (l3SlopeBound_le F)).slope
          (l3FrameRates C N F hfit h00 κ hκ (l3SlopeBound F)
            (l3SlopeBound_pos F).le (l3SlopeBound_le F)).am) ≤
        frameBetaMax F * (2 * frameZbC F * 1) := by
      apply mul_le_mul_of_nonneg_left _ hb
      have : frameZbC F * ε ≤ frameZbC F * 1 :=
        mul_le_mul_of_nonneg_left hsm.eps_one hZbC
      linarith
    have hexp := Real.exp_le_exp.mpr hle
    have hε0' := hsm.eps_pos.le
    calc ε * l3E0 F * Real.exp (frameBetaMax F * (2 *
          (l3FrameCellData C N F hfit q hq hnorm).Zb
          (l3FrameRates C N F hfit h00 κ hκ (l3SlopeBound F)
            (l3SlopeBound_pos F).le (l3SlopeBound_le F)).slope
          (l3FrameRates C N F hfit h00 κ hκ (l3SlopeBound F)
            (l3SlopeBound_pos F).le (l3SlopeBound_le F)).am))
        ≤ ε * l3E0 F * Real.exp (frameBetaMax F * (2 * frameZbC F * 1)) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = 2 * l3E0 F * Real.exp (frameBetaMax F * (2 * frameZbC F * 1)) * ε / 2 := by ring
  exact l3_center_generic C N F hfit (l3FrameCellData C N F hfit q hq hnorm) q hT0
    (l3FrameRates C N F hfit h00 κ hκ (l3SlopeBound F) (l3SlopeBound_pos F).le
      (l3SlopeBound_le F))
    (l3SlopeBound F) hsl hRslope hRam hsl32 hslAmax hAmax0 hm hc hε hs hε0 hRβ hry hy0r
    hsmallK ho0r hδ hr0 hrF hβm hρη hρX hcount hFb hsm (zeroClock_iff C N) hβmin hbig2 Lit

#print axioms l3_center

end Hilbert16.TerminalAnnuli
