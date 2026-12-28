import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame2
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame3
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
/-!
# Separated profile rates of logarithmic annuli with bounded slope

In a linear zero-time-power annulus fitting the frame, a profile with nonzero
clock power has rate `a_j + β_j A₀` at least the frame rate margin in absolute
value. A profile with zero clock power has nonzero state power from the
frame's finite list, so for `|A₀| ≥ c_*` its rate `β_j A₀` is at least
`β_min c_*` in absolute value. All rates are therefore separated from zero by
`m = min(rateMargin, β_min c_*)`, and the state powers are bounded by `β_max`.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint

/-- The smallest nonzero state power in the frame, or one. -/
def frameBetaMin (F : TerminalAnalyticFrame) : ℝ :=
  if h : (F.profilePowers.filter (fun q => q.2 ≠ 0)).Nonempty then
    (((F.profilePowers.filter (fun q => q.2 ≠ 0)).image (fun q => |(q.2 : ℝ)|)).min' (by
      exact h.image _))
  else 1

/-- The largest state power in absolute value in the frame (at least one). -/
def frameBetaMax (F : TerminalAnalyticFrame) : ℝ :=
  1 + ∑ q ∈ F.profilePowers, |(q.2 : ℝ)|

theorem frameBetaMin_pos (F : TerminalAnalyticFrame) : 0 < frameBetaMin F := by
  unfold frameBetaMin
  split_ifs with h
  · rw [Finset.lt_min'_iff]
    intro y hy
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    have hq2 : q.2 ≠ 0 := (Finset.mem_filter.mp hq).2
    exact abs_pos.mpr (by exact_mod_cast hq2)
  · exact one_pos

theorem frameBetaMin_le (F : TerminalAnalyticFrame) (q : ℚ × ℚ) (hq : q ∈ F.profilePowers)
    (hq2 : q.2 ≠ 0) : frameBetaMin F ≤ |(q.2 : ℝ)| := by
  unfold frameBetaMin
  have hmem : q ∈ F.profilePowers.filter (fun q => q.2 ≠ 0) := Finset.mem_filter.mpr ⟨hq, hq2⟩
  rw [dif_pos ⟨q, hmem⟩]
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨q, hmem, rfl⟩)

theorem frameBetaMax_pos (F : TerminalAnalyticFrame) : 0 < frameBetaMax F := by
  unfold frameBetaMax
  have := Finset.sum_nonneg (s := F.profilePowers) (fun q _ => abs_nonneg ((q.2 : ℚ) : ℝ))
  linarith

theorem le_frameBetaMax (F : TerminalAnalyticFrame) (q : ℚ × ℚ) (hq : q ∈ F.profilePowers) :
    |(q.2 : ℝ)| ≤ frameBetaMax F := by
  unfold frameBetaMax
  have := Finset.single_le_sum (f := fun q : ℚ × ℚ => |(q.2 : ℝ)|) (fun _ _ => abs_nonneg _) hq
  linarith

/-- The rate margin of the bounded-slope regime. -/
def l2Margin (F : TerminalAnalyticFrame) (cs : ℝ) : ℝ :=
  min F.rateMargin (frameBetaMin F * cs)

theorem l2Margin_pos (F : TerminalAnalyticFrame) {cs : ℝ} (hcs : 0 < cs) : 0 < l2Margin F cs :=
  lt_min F.rateMargin_positive (mul_pos (frameBetaMin_pos F) hcs)

/-- All profile rates are separated from zero in the bounded-slope regime. -/
theorem l2_rate_separated {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {ε : ℝ} (N : AnnulusForm P ε) (F : TerminalAnalyticFrame) (hfit : N.FitsFrame F)
    (hm : N.statePower = 1) (hc : N.clockPower = 0) {cs : ℝ} (hcs : 0 ≤ cs)
    (x : Space (a + 2)) (hx : x ∈ P.region)
    (hA : cs ≤ |N.amplitude (fun i => x (Fin.castAdd 2 i))|)
    (j : Fin N.profiles.count) :
    l2Margin F cs ≤ |(N.profiles.clockPower j : ℝ) +
      (N.profiles.statePower j : ℝ) * N.amplitude (fun i => x (Fin.castAdd 2 i))| := by
  obtain ⟨⟨_, hpow⟩, _, _, _, hmargin⟩ := hfit
  by_cases ha : N.profiles.clockPower j = 0
  · have hβ : N.profiles.statePower j ≠ 0 := by
      rcases N.profiles.nonconstant j with h | h
      · exact absurd ha h
      · exact h
    have hβmin := frameBetaMin_le F _ (hpow j) hβ
    simp only [ha, Rat.cast_zero, zero_add, abs_mul]
    calc l2Margin F cs ≤ frameBetaMin F * cs := min_le_right _ _
      _ ≤ |(N.profiles.statePower j : ℝ)| * |N.amplitude (fun i => x (Fin.castAdd 2 i))| :=
          mul_le_mul hβmin hA hcs (abs_nonneg _)
  · exact (min_le_left _ _).trans (hmargin hm hc x hx j ha)

theorem l2_beta_bound {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {ε : ℝ} (N : AnnulusForm P ε) (F : TerminalAnalyticFrame) (hfit : N.FitsFrame F)
    (j : Fin N.profiles.count) : |(N.profiles.statePower j : ℝ)| ≤ frameBetaMax F :=
  le_frameBetaMax F _ (hfit.1.2 j)

#print axioms l2_rate_separated
#print axioms l2_beta_bound

end Hilbert16.TerminalAnnuli
