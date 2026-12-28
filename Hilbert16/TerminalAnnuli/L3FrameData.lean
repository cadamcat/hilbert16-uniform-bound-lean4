import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.AnnulusDataDyn
import Hilbert16.TerminalAnnuli.L3Cell
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3Frame
import Hilbert16.TerminalAnnuli.L3FrameCell
import Hilbert16.TerminalAnnuli.L3LayerFit
import Hilbert16.TerminalAnnuli.L3Zero
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogLayerField
import Hilbert16.TerminalAnnuli.LogLayerSpec
import Hilbert16.TerminalAnnuli.ZeroBase
/-!
# Cell data of straightened letters for annuli fitting a frame

An index-only one-rate datum (zero factor, unit rooms) records the slow
positions and state weights used to compute the straightened slope; with the
frame straightening cell and the frame slow cut it forms the cell data of
the straightened letters.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint

variable {r k : ℕ}

/-- Index-only one-rate data. -/
def idxData (aq : Fin r → ℚ) (S0 : Finset (Fin r)) (hS0 : ∀ j, j ∈ S0 ↔ aq j = 0)
    (βq : Fin r → ℚ) : LogLayerData (negSet aq).card (posSet aq).card S0.card r k where
  I := l3Idx aq S0 hS0 βq 1
  wL := fun _ => 1
  wL_pos := fun _ => one_pos
  wR := fun _ => 1
  wR_pos := fun _ => one_pos
  Da := 1
  Da_pos := one_pos
  factor := zeroField _
  Amax := 2
  Amax_pos := two_pos
  stateRadius := 1
  stateRadius_pos := one_pos
  slack := 1
  slack_pos := one_pos
  parameterCenter := 0
  parameterRadius := 1
  parameterRadius_pos := one_pos
  profileRadius := 1
  profileRadius_pos := one_pos
  room := by
    intro t z E H η _ _ _ _ hη
    refine ⟨?_, trivial, trivial⟩
    show ‖llP _ _ _ k _‖ < 2
    rw [llP_append]
    have h := lt_of_le_of_lt (norm_le_pi_norm (η - complexify (0 : Space _))
      (Fin.castSucc (Fin.castAdd S0.card (Fin.last k)))) hη
    simp only [Pi.sub_apply, complexify, Pi.zero_apply, Complex.ofReal_zero, sub_zero] at h
    linarith

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

theorem zeroClock_iff (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusData P ε) (j : Fin N.profiles.count) :
    j ∈ zeroClock N ↔ l3aq C N j = 0 := by
  have hs : C.sign ≠ 0 := by rcases C.sign_cases with h | h <;> rw [h] <;> norm_num
  simp only [zeroClock, Finset.mem_filter, Finset.mem_univ, true_and, l3aq]
  constructor
  · intro h; rw [h, mul_zero]
  · intro h; exact (mul_eq_zero.mp h).resolve_left hs

/-- The cell data of an annulus fitting a frame at a real ordinary center. -/
def l3FrameCellData (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusData P ε)
    (F : TerminalAnalyticFrame) (hfit : N.FitsFrame F)
    (q : Space N.factor.ordinaryCount)
    (hq : ball (cellCenter (r := N.profiles.count) q) N.factor.radius ⊆
      N.factor.field.domain)
    (hnorm : N.factor.field.realValue (Fin.append (Fin.append q (0 : Space N.profiles.count))
      (fun _ : Fin 1 => (0 : ℝ))) = 1) : L3CellData C N where
  S0 := zeroClock N
  T := l3FrameCell N F hfit q hq hnorm
  hTF := rfl
  hβ := fun _ => rfl
  ha0 := fun j hj => (zeroClock_iff C N j).mp hj
  ε₀ := frameEps0 F
  hε₀ := (frameEps0_pos F).le
  hsmall := l3FrameCell_cut N F hfit q hq hnorm
  nL := (negSet (l3aq C N)).card
  nR := (posSet (l3aq C N)).card
  L := idxData (l3aq C N) (zeroClock N) (zeroClock_iff C N) N.profiles.statePower
  hτs := fun _ => rfl
  hLβ := rfl

#print axioms idxData
#print axioms l3FrameCellData

end Hilbert16.TerminalAnnuli
