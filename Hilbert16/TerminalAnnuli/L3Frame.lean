import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.TerminalAnnuli.L2Rates
import Hilbert16.TerminalAnnuli.L3Cell
import Hilbert16.TerminalAnnuli.L3Inverse
import Hilbert16.TerminalAnnuli.L3LayerFit
import Hilbert16.TerminalAnnuli.L3Zero
import Hilbert16.TerminalAnnuli.ZeroBase
/-!
# Frame-uniform straightening cells

The common denominator of the state powers of a frame turns them into
integer weights. Straightening cells of an annulus fitting the frame, built
at real ordinary centers, have straightening, inverse and fast radii bounded
below by frame constants, so the profile smallness and the slow cut of the
straightened atlas can be fixed from the frame alone.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint
open scoped Real

/-- The common denominator of the state powers of a frame. -/
def frameDen (F : TerminalAnalyticFrame) : ℕ := ∏ q ∈ F.profilePowers, q.2.den

theorem frameDen_pos (F : TerminalAnalyticFrame) : 0 < frameDen F :=
  Finset.prod_pos fun q _ => q.2.den_pos

theorem den_dvd_frameDen (F : TerminalAnalyticFrame) (q : ℚ × ℚ) (hq : q ∈ F.profilePowers) :
    q.2.den ∣ frameDen F :=
  Finset.dvd_prod_of_mem _ hq

/-- A rational with denominator dividing `D` is an integer over `D`. -/
theorem exists_int_over (D : ℕ) (hD : 0 < D) (b : ℚ) (hb : b.den ∣ D) :
    ∃ w : ℤ, (w : ℝ) / (D : ℝ) = (b : ℝ) := by
  obtain ⟨c, hc⟩ := hb
  refine ⟨(c : ℤ) * b.num, ?_⟩
  have hden : (b.den : ℝ) ≠ 0 := by exact_mod_cast b.den_pos.ne'
  have hc0 : (c : ℝ) ≠ 0 := by
    intro h0
    have : c = 0 := by exact_mod_cast h0
    rw [this, mul_zero] at hc
    exact hD.ne' hc
  have hq : (b : ℝ) = (b.num : ℝ) / (b.den : ℝ) := by
    rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]
  rw [hc, hq]
  push_cast
  field_simp

/-- The frame straightening radius. -/
def frameDelta (F : TerminalAnalyticFrame) : ℝ :=
  min (F.room / 16) (F.room / (256 * F.analyticBound))

theorem frameDelta_pos (F : TerminalAnalyticFrame) : 0 < frameDelta F :=
  lt_min (by linarith [F.room_positive])
    (div_pos F.room_positive (by linarith [F.analyticBound_positive]))

/-- The frame exponential factor of the straightened profiles. -/
def frameExp (F : TerminalAnalyticFrame) : ℝ :=
  Real.exp (frameBetaMax F * (2 * π * frameDen F))

/-- The frame inverse radius. -/
def frameR0 (F : TerminalAnalyticFrame) : ℝ :=
  diagExpRadius (frameDelta F) (2 * π * frameDen F)
    (4 * (2 * π * frameDen F) / frameDelta F) (frameBetaMax F)

/-- The frame fast radius. -/
def frameRF (F : TerminalAnalyticFrame) : ℝ := (frameDelta F / 2) * (frameExp F)⁻¹

/-- The frame profile smallness for straightening cells. -/
def frameStraightEps (F : TerminalAnalyticFrame) : ℝ :=
  min (frameDelta F / 2) (min (frameR0 F) (frameRF F) / (2 * frameExp F))

/-- The frame slow cut of the straightened atlas. -/
def frameEps0 (F : TerminalAnalyticFrame) : ℝ :=
  frameDelta F / (16 * π * frameDen F * frameBetaMax F)

theorem frameR0_pos (F : TerminalAnalyticFrame) : 0 < frameR0 F := by
  unfold frameR0 diagExpRadius
  have hδ := frameDelta_pos F
  have hD : (0 : ℝ) < frameDen F := by exact_mod_cast frameDen_pos F
  have hβ := frameBetaMax_pos F
  refine mul_pos (Real.exp_pos _) (lt_min (by linarith) (div_pos one_pos ?_))
  have : 0 ≤ frameBetaMax F * (4 * (2 * π * frameDen F) / frameDelta F) := by positivity
  linarith

theorem frameRF_pos (F : TerminalAnalyticFrame) : 0 < frameRF F := by
  unfold frameRF frameExp
  have := frameDelta_pos F
  positivity

theorem frameStraightEps_pos (F : TerminalAnalyticFrame) : 0 < frameStraightEps F := by
  unfold frameStraightEps frameExp
  have := frameDelta_pos F
  have := frameR0_pos F
  have := frameRF_pos F
  exact lt_min (by linarith) (div_pos (lt_min (by assumption) (by assumption)) (by positivity))

theorem frameEps0_pos (F : TerminalAnalyticFrame) : 0 < frameEps0 F := by
  unfold frameEps0
  have := frameDelta_pos F
  have hD : (0 : ℝ) < frameDen F := by exact_mod_cast frameDen_pos F
  have := frameBetaMax_pos F
  positivity

#print axioms exists_int_over
#print axioms frameStraightEps_pos
#print axioms frameEps0_pos

end Hilbert16.TerminalAnnuli
