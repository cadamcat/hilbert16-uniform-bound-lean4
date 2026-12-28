import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.TerminalModels.LaterFrameBasic
/-! # Renormalized terminal boxes: frames and constants

A terminal box determines its parameter amplitude only up to a positive
parameter function that the factor absorbs. Dividing the factor by its own
size at a chosen realized point of each parameter fiber (its value for a
nozero box, its state slope for a simple-root box) keeps the factor in a frame
fixed by the old one, and turns the amplitude into a quotient of actual
scalar values, hence a globally subanalytic function.
Source: 09-subdivision.tex:50–67,365–401.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The factor of a terminal box read at a point of its piece. -/
def boxFactorAt {Q : ScalarIdentityPiece A} {η : ℝ} (N : TerminalBoxForm Q η)
    (x : Space (a + 2)) : ℝ :=
  N.factor.value (fun j => x (Fin.castAdd 2 j))
    (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (Q.coordinate x).1 1) (Q.coordinate x).2

/-- The frame accepting a box whose factor is multiplied by a parameter
function with values in `[m, L]`: one more ordinary argument, a larger
analytic bound and a smaller regular margin. -/
def rescaledFrame (F : TerminalAnalyticFrame) (L m : ℝ) (hL : 0 < L) (hm : 0 < m) :
    TerminalAnalyticFrame where
  clockPowers := F.clockPowers
  statePowers := F.statePowers
  profilePowers := F.profilePowers
  profileCountBound := F.profileCountBound
  argumentCountBound := F.argumentCountBound + 1
  analyticBound := (4 * L + 1) * F.analyticBound
  analyticBound_positive := mul_pos (by linarith) F.analyticBound_positive
  room := F.room
  room_positive := F.room_positive
  regularMargin := m * F.regularMargin
  regularMargin_positive := mul_pos hm F.regularMargin_positive
  rateMargin := F.rateMargin
  rateMargin_positive := F.rateMargin_positive

theorem rescaledFrame_coarser (F : TerminalAnalyticFrame) {L m : ℝ} (hL : 0 < L)
    (hm : 0 < m) (hm1 : m ≤ 1) : FrameCoarser F (rescaledFrame F L m hL hm) where
  clock := subset_rfl
  state := subset_rfl
  profile := subset_rfl
  count := le_rfl
  arguments := Nat.le_succ _
  analytic := by
    show F.analyticBound ≤ (4 * L + 1) * F.analyticBound
    nlinarith [F.analyticBound_positive]
  room := le_rfl
  regular := by
    show m * F.regularMargin ≤ F.regularMargin
    nlinarith [F.regularMargin_positive]
  rate := le_rfl

/-- The tolerance below which the state slope of a simple-root box at
realized points stays within half of its root margin. -/
def boxScaleTolerance (F : TerminalAnalyticFrame) : ℝ :=
  min (F.room / 16) (F.regularMargin * F.room ^ 2 / (1024 * F.analyticBound))

theorem boxScaleTolerance_pos (F : TerminalAnalyticFrame) : 0 < boxScaleTolerance F := by
  have := F.room_positive
  have := F.regularMargin_positive
  have := F.analyticBound_positive
  unfold boxScaleTolerance
  apply lt_min <;> positivity

/-- Upper bound for the factor multipliers. -/
def boxScaleUpper (F : TerminalAnalyticFrame) : ℝ := 2 / F.regularMargin

/-- Lower bound for the factor multipliers. -/
def boxScaleLower (F : TerminalAnalyticFrame) : ℝ :=
  min 1 (min (1 / F.analyticBound) (F.room / (8 * F.analyticBound)))

theorem boxScaleUpper_pos (F : TerminalAnalyticFrame) : 0 < boxScaleUpper F :=
  div_pos two_pos F.regularMargin_positive

theorem boxScaleLower_pos (F : TerminalAnalyticFrame) : 0 < boxScaleLower F := by
  have := F.room_positive
  have := F.analyticBound_positive
  unfold boxScaleLower
  apply lt_min one_pos
  apply lt_min <;> positivity

theorem boxScaleLower_le_one (F : TerminalAnalyticFrame) : boxScaleLower F ≤ 1 :=
  min_le_left _ _

/-- The frame of renormalized boxes of a frame. -/
def normalizedFrame (F : TerminalAnalyticFrame) : TerminalAnalyticFrame :=
  rescaledFrame F (boxScaleUpper F) (boxScaleLower F) (boxScaleUpper_pos F)
    (boxScaleLower_pos F)

theorem normalizedFrame_coarser (F : TerminalAnalyticFrame) :
    FrameCoarser F (normalizedFrame F) :=
  rescaledFrame_coarser F (boxScaleUpper_pos F) (boxScaleLower_pos F) (boxScaleLower_le_one F)

end Hilbert16.TerminalModels
