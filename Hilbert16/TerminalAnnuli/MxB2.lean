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
import Hilbert16.TerminalAnnuli.LGBase
import Hilbert16.TerminalAnnuli.LGGraph
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogLayerField
import Hilbert16.TerminalAnnuli.LogLayerSpec
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalAnnuli.MxB1
import Hilbert16.TerminalAnnuli.MxBIdx
import Hilbert16.TerminalAnnuli.MxBOp
import Hilbert16.TerminalAnnuli.ShortSys
/-!
# Straightened short letters: tie values at letter points

At the system point over a letter base point (chart blocks and logarithmic
ties from the graph), the straightened-state ties are the straightened
states of the atlas at both ends, and the slope tie is the straightened
slope of the letter.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Metric

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : LiteralChartPresentation P) {P' : ScalarIdentityPiece A}
  (hu : LitWitness L0 P')
variable (i j : Fin L0.count)
variable {ε : ℝ} (N : AnnulusData P' ε) (Z : L3CellData (shortAtlas L0 hu) N)
variable (xp : Space (mbP L0 hu N Z)) (e : Space 4)

/-- The logarithmic tie values of a base point. -/
abbrev mbLg : Space 4 := lgLgv L0 hu i j (mbι L0 hu N Z) (Fin.append xp e)

theorem mb_lg0 : mbLg L0 hu i j N Z xp e 0 = gΘL (G := Z.G) i (Fin.append xp e) := by
  have h := (lgLgv_val L0 hu i j (mbι L0 hu N Z) (Fin.append xp e)).1
  rw [← mb_cpt_left] at h
  exact h

theorem mb_lg1 : mbLg L0 hu i j N Z xp e 1 =
    (shortAtlas L0 hu).state i (cpt (gleftPt (G := Z.G) (Fin.append xp e))) := by
  have h := (lgLgv_val L0 hu i j (mbι L0 hu N Z) (Fin.append xp e)).2.1
  rw [← mb_cpt_left] at h
  exact h

theorem mb_lg2 : mbLg L0 hu i j N Z xp e 2 = gΘR (G := Z.G) j (Fin.append xp e) := by
  have h := (lgLgv_val L0 hu i j (mbι L0 hu N Z) (Fin.append xp e)).2.2.1
  rw [← mb_cpt_right] at h
  exact h

theorem mb_lg3 : mbLg L0 hu i j N Z xp e 3 =
    (shortAtlas L0 hu).state j (cpt (grightPt (G := Z.G) (Fin.append xp e))) := by
  have h := (lgLgv_val L0 hu i j (mbι L0 hu N Z) (Fin.append xp e)).2.2.2
  rw [← mb_cpt_right] at h
  exact h

variable (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (v : Space 3) (w : Space (0 + 1))

/-- The system point over a base point. -/
abbrev mbPt : Space (mbDim L0 hu i j N Z) :=
  lgPt L0 i j (mbP L0 hu N Z) 3 0 xp e bi bj (mbLg L0 hu i j N Z xp e) v w

theorem mbSPt_left : mbSPt L0 hu i j N Z (mbPt L0 hu i j N Z xp e bi bj v w) 1 =
    shiftReal (shortAtlas L0 hu) Z.T i (gleftPt (G := Z.G) (Fin.append xp e)) := by
  funext c
  refine Fin.addCases (fun l => ?_) (fun s => ?_) c
  · simp only [mbSPt, Fin.append_left, lgPt_p]
    rw [← mb_ordBlk_left L0 hu N Z xp e l]
    simp only [shiftReal, Fin.append_left]
  · simp only [mbSPt, Fin.append_right, lgPt_p, lgPt_tie]
    rw [← mb_chiBlk_left L0 hu N Z xp e, mb_lg1]
    simp only [shiftReal, Fin.append_right]
    rfl

theorem mbSPt_right : mbSPt L0 hu i j N Z (mbPt L0 hu i j N Z xp e bi bj v w) 3 =
    shiftReal (shortAtlas L0 hu) Z.T j (grightPt (G := Z.G) (Fin.append xp e)) := by
  funext c
  refine Fin.addCases (fun l => ?_) (fun s => ?_) c
  · simp only [mbSPt, Fin.append_left, lgPt_p]
    rw [← mb_ordBlk_right L0 hu N Z xp e l]
    simp only [shiftReal, Fin.append_left]
  · simp only [mbSPt, Fin.append_right, lgPt_p, lgPt_tie]
    rw [← mb_chiBlk_right L0 hu N Z xp e, mb_lg3]
    simp only [shiftReal, Fin.append_right]
    rfl

theorem mbSt_left : (mbStPsi L0 hu i j N Z 1).eval (mbPt L0 hu i j N Z xp e bi bj v w) =
    gΥL (G := Z.G) i (Fin.append xp e) := by
  rw [mbStPsi_eval, mbSPt_left]
  simp only [lgPt_tie]
  rw [mb_lg1]
  exact (l3state_eq (shortAtlas L0 hu) Z.T i (gleftPt (G := Z.G) (Fin.append xp e))).symm

theorem mbSt_right : (mbStPsi L0 hu i j N Z 3).eval (mbPt L0 hu i j N Z xp e bi bj v w) =
    gΥR (G := Z.G) j (Fin.append xp e) := by
  rw [mbStPsi_eval, mbSPt_right]
  simp only [lgPt_tie]
  rw [mb_lg3]
  exact (l3state_eq (shortAtlas L0 hu) Z.T j (grightPt (G := Z.G) (Fin.append xp e))).symm

theorem mbYs_eq : mbYs L0 hu i j N Z (mbPt L0 hu i j N Z xp e bi bj v w) =
    gYsL Z.G i Z.L (l3aq (shortAtlas L0 hu) N) (Fin.append xp e) := by
  funext s
  have hst := mbSt_left L0 hu i j N Z xp e bi bj v w
  rw [mbStPsi_eval] at hst
  simp only [lgPt_tie] at hst
  simp only [mbYs, gYsL, lgPt_p, lgPt_tie]
  rw [mb_gchi, ← hst, mb_lg0, ← Real.exp_add]
  congr 2
  ring

theorem mbPhat_eq : (mbPhatPsi L0 hu i j N Z).eval (mbPt L0 hu i j N Z xp e bi bj v w) =
    gPhat Z.G i Z.T Z.L (l3aq (shortAtlas L0 hu) N) (Fin.append xp e) := by
  rw [mbPhatPsi_eval, mbYs_eq]
  simp only [lgPt_p]
  have hord : (fun l => xp (mbLO L0 hu N Z l)) = gord (G := Z.G) (Fin.append xp e) := by
    funext l; rw [mb_gord]
  rw [hord, bOp_bArg, ← mb_gA L0 hu N Z xp e]
  simp only [gPhat, gBhat, gXsL, complexifyLinear_apply]
  rfl

#print axioms mbPhat_eq

end Hilbert16.TerminalAnnuli
