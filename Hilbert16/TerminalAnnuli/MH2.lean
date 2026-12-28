import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.GenLayerArgs
import Hilbert16.TerminalAnnuli.L3Branch
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3GenAtlas
import Hilbert16.TerminalAnnuli.L3InverseUse
import Hilbert16.TerminalAnnuli.L3PathODE
import Hilbert16.TerminalAnnuli.L3ShiftOp
import Hilbert16.TerminalAnnuli.L3Slow
import Hilbert16.TerminalAnnuli.L3SlowStraight
import Hilbert16.TerminalAnnuli.L3Straighten
import Hilbert16.TerminalAnnuli.L3Zero
import Hilbert16.TerminalAnnuli.LMGraph
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogLayerField
import Hilbert16.TerminalAnnuli.LogLayerSpec
import Hilbert16.TerminalAnnuli.MH1
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalAnnuli.MxB1
import Hilbert16.TerminalAnnuli.MxB2
import Hilbert16.TerminalAnnuli.MxBIdx
import Hilbert16.TerminalAnnuli.MxBOp
import Hilbert16.TerminalAnnuli.ShortSys
/-!
# Straightened letters with three auxiliary stages: operation-tie values

At the system point over a letter base point, the straightened-state ties
are the straightened states at both ends and the slope tie is the
straightened slope, whatever the further blocks are.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Metric

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : LiteralChartPresentation P) {P' : ScalarIdentityPiece A}
  (hu : LitWitness L0 P')
variable (i j : Fin L0.count)
variable {ε : ℝ} (N : AnnulusData P' ε) (Z : L3CellData (shortAtlas L0 hu) N)
variable (m nc nd na : ℕ) {cc : ℕ} {Qc : Fin cc → PrimitiveCall (mhDim L0 hu i j N Z m nc nd na)}
variable (xp : Space (mbP L0 hu N Z)) (e : Space 4)

variable (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (vb : Space (3 + m)) (vc : Space nc) (vd : Space nd) (w : Space (na + 1))

/-- The system point over a base point. -/
abbrev mhPt : Space (mhDim L0 hu i j N Z m nc nd na) :=
  lmPt L0 i j (mbP L0 hu N Z) (3 + m) nc nd na xp e bi bj (mbLg L0 hu i j N Z xp e) vb vc vd w

theorem mhSPt_left : mhSPt L0 hu i j N Z m nc nd na (mhPt L0 hu i j N Z m nc nd na xp e bi bj vb vc vd w) 1 =
    shiftReal (shortAtlas L0 hu) Z.T i (gleftPt (G := Z.G) (Fin.append xp e)) := by
  funext c
  refine Fin.addCases (fun l => ?_) (fun s => ?_) c
  · simp only [mhSPt, Fin.append_left, lmPt_p]
    rw [← mb_ordBlk_left L0 hu N Z xp e l]
    simp only [shiftReal, Fin.append_left]
  · simp only [mhSPt, Fin.append_right, lmPt_p, lmPt_tie]
    rw [← mb_chiBlk_left L0 hu N Z xp e, mb_lg1]
    simp only [shiftReal, Fin.append_right]
    rfl

theorem mhSPt_right : mhSPt L0 hu i j N Z m nc nd na (mhPt L0 hu i j N Z m nc nd na xp e bi bj vb vc vd w) 3 =
    shiftReal (shortAtlas L0 hu) Z.T j (grightPt (G := Z.G) (Fin.append xp e)) := by
  funext c
  refine Fin.addCases (fun l => ?_) (fun s => ?_) c
  · simp only [mhSPt, Fin.append_left, lmPt_p]
    rw [← mb_ordBlk_right L0 hu N Z xp e l]
    simp only [shiftReal, Fin.append_left]
  · simp only [mhSPt, Fin.append_right, lmPt_p, lmPt_tie]
    rw [← mb_chiBlk_right L0 hu N Z xp e, mb_lg3]
    simp only [shiftReal, Fin.append_right]
    rfl

theorem mhSt_left : (mhStPsi (Qc := Qc) L0 hu i j N Z m nc nd na 1).eval (mhPt L0 hu i j N Z m nc nd na xp e bi bj vb vc vd w) =
    gΥL (G := Z.G) i (Fin.append xp e) := by
  rw [mhStPsi_eval, mhSPt_left]
  simp only [lmPt_tie]
  rw [mb_lg1]
  exact (l3state_eq (shortAtlas L0 hu) Z.T i (gleftPt (G := Z.G) (Fin.append xp e))).symm

theorem mhSt_right : (mhStPsi (Qc := Qc) L0 hu i j N Z m nc nd na 3).eval (mhPt L0 hu i j N Z m nc nd na xp e bi bj vb vc vd w) =
    gΥR (G := Z.G) j (Fin.append xp e) := by
  rw [mhStPsi_eval, mhSPt_right]
  simp only [lmPt_tie]
  rw [mb_lg3]
  exact (l3state_eq (shortAtlas L0 hu) Z.T j (grightPt (G := Z.G) (Fin.append xp e))).symm

theorem mhYs_eq : mhYs L0 hu i j N Z m nc nd na (mhPt L0 hu i j N Z m nc nd na xp e bi bj vb vc vd w) =
    gYsL Z.G i Z.L (l3aq (shortAtlas L0 hu) N) (Fin.append xp e) := by
  funext s
  have hst := mhSt_left (Qc := (Fin.elim0 : Fin 0 → PrimitiveCall (mhDim L0 hu i j N Z m nc nd na)))
    L0 hu i j N Z m nc nd na xp e bi bj vb vc vd w
  rw [mhStPsi_eval] at hst
  simp only [lmPt_tie] at hst
  simp only [mhYs, gYsL, lmPt_p, lmPt_tie]
  rw [mb_gchi, ← hst, mb_lg0, ← Real.exp_add]
  congr 2
  ring

theorem mhPhat_eq : (mhPhatPsi (Qc := Qc) L0 hu i j N Z m nc nd na).eval (mhPt L0 hu i j N Z m nc nd na xp e bi bj vb vc vd w) =
    gPhat Z.G i Z.T Z.L (l3aq (shortAtlas L0 hu) N) (Fin.append xp e) := by
  rw [mhPhatPsi_eval, mhYs_eq]
  simp only [lmPt_p]
  have hord : (fun l => xp (mbLO L0 hu N Z l)) = gord (G := Z.G) (Fin.append xp e) := by
    funext l; rw [mb_gord]
  rw [hord, bOp_bArg, ← mb_gA L0 hu N Z xp e]
  simp only [gPhat, gBhat, gXsL, complexifyLinear_apply]
  rfl

#print axioms mhPhat_eq

end Hilbert16.TerminalAnnuli
