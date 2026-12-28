import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.AnnulusDataDyn
import Hilbert16.TerminalAnnuli.L2Rates
import Hilbert16.TerminalAnnuli.L3FrameCell
import Hilbert16.TerminalAnnuli.L3FrameData
import Hilbert16.TerminalAnnuli.L3MixAdmit
import Hilbert16.TerminalAnnuli.L3SpecData
import Hilbert16.TerminalAnnuli.L3Zero
import Hilbert16.TerminalAnnuli.LogAtlas
/-!
# Frame rate data of small-slope cells

The smallest nonzero clock power of a frame is a uniform clock margin. With
the frame state bound it fixes the small slope `a_m / (4 β_max)`; an annulus
fitting the frame whose zero-clock profiles have nonzero state powers gets
the rate data of its small-slope cells in either orientation.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint

/-- The smallest nonzero clock power of a frame in absolute value (one if none). -/
def frameAlphaMin (F : TerminalAnalyticFrame) : ℝ :=
  if h : (F.profilePowers.filter (fun q => q.1 ≠ 0)).Nonempty then
    (((F.profilePowers.filter (fun q => q.1 ≠ 0)).image (fun q => |(q.1 : ℝ)|)).min' (by
      exact h.image _))
  else 1

theorem frameAlphaMin_pos (F : TerminalAnalyticFrame) : 0 < frameAlphaMin F := by
  unfold frameAlphaMin
  split_ifs with h
  · rw [Finset.lt_min'_iff]
    intro y hy
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    have hq1 : q.1 ≠ 0 := (Finset.mem_filter.mp hq).2
    exact abs_pos.mpr (by exact_mod_cast hq1)
  · exact one_pos

theorem frameAlphaMin_le (F : TerminalAnalyticFrame) (q : ℚ × ℚ) (hq : q ∈ F.profilePowers)
    (hq1 : q.1 ≠ 0) : frameAlphaMin F ≤ |(q.1 : ℝ)| := by
  unfold frameAlphaMin
  have hmem : q ∈ F.profilePowers.filter (fun q => q.1 ≠ 0) := Finset.mem_filter.mpr ⟨hq, hq1⟩
  rw [dif_pos ⟨q, hmem⟩]
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨q, hmem, rfl⟩)

/-- The frame small slope. -/
def frameSlope (F : TerminalAnalyticFrame) : ℝ := frameAlphaMin F / (4 * frameBetaMax F)

theorem frameSlope_pos (F : TerminalAnalyticFrame) : 0 < frameSlope F :=
  div_pos (frameAlphaMin_pos F) (by linarith [frameBetaMax_pos F])

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- The frame rate data of a small-slope cell. -/
def l3FrameRates (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusData P ε) (F : TerminalAnalyticFrame)
    (hfit : N.FitsFrame F)
    (h00 : ∀ j, N.profiles.clockPower j = 0 → N.profiles.statePower j ≠ 0)
    (κ : ℚ) (hκ : κ = 1 ∨ κ = -1) (sl : ℝ) (hsl0 : 0 ≤ sl) (hsl : sl ≤ frameSlope F) :
    L3Rates (zeroClock N) (l3aq C N) N.profiles.statePower κ where
  am := frameAlphaMin F
  am_pos := frameAlphaMin_pos F
  βmax := frameBetaMax F
  slope := sl
  slope_nonneg := hsl0
  slope_small := by
    have hb := frameBetaMax_pos F
    calc frameBetaMax F * sl ≤ frameBetaMax F * frameSlope F :=
          mul_le_mul_of_nonneg_left hsl hb.le
      _ = frameAlphaMin F / 4 := by
          unfold frameSlope; field_simp
  κ_cases := hκ
  a_slow := fun j hj => (zeroClock_iff C N j).mp hj
  a_fast := fun j hj => by
    have hne : N.profiles.clockPower j ≠ 0 := by
      intro h; exact hj (by simp [zeroClock, h])
    have h := frameAlphaMin_le F _ (hfit.1.2 j) hne
    simp only [l3aq]
    push_cast
    rw [abs_mul]
    have hs : |(C.sign : ℝ)| = 1 := by rcases C.sign_cases with h | h <;> simp [h]
    rw [hs, one_mul]
    exact h
  β_slow := fun j hj => h00 j (by simpa [zeroClock] using hj)
  β_le := fun j => l2_beta_boundD N F hfit j

#print axioms l3FrameRates

end Hilbert16.TerminalAnnuli
