import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.GenAtlas
import Hilbert16.TerminalAnnuli.GenLayerArgs
import Hilbert16.TerminalAnnuli.L3GenAtlas
import Hilbert16.TerminalAnnuli.L3Zero
import Hilbert16.TerminalAnnuli.LGBase
import Hilbert16.TerminalAnnuli.LGData
import Hilbert16.TerminalAnnuli.LGLetter
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.MxBOp
import Hilbert16.TerminalAnnuli.ShortSys
/-!
# Indices and readings of straightened short-letter systems

The letter base of a straightened short letter is the generalized letter
parameter (the straightened-atlas parameter, whose head is the literal
chart parameter followed by the ordinary and profile cell blocks, then the
letter ordinary block with the amplitude, then the letter profile block)
plus the proposed endpoints. This file names these positions and reads the
atlas quantities off a base point.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : LiteralChartPresentation P) {P' : ScalarIdentityPiece A}
  (hu : LitWitness L0 P')
variable {ε : ℝ} (N : AnnulusData P' ε) (Z : L3CellData (shortAtlas L0 hu) N)

/-- The letter parameter dimension. -/
abbrev mbP : ℕ := genParamCount Z.G (k := N.factor.ordinaryCount) (r := N.profiles.count)

/-- The literal chart parameter positions. -/
def mbι (s : Fin L0.paramCount) : Fin (mbP L0 hu N Z) :=
  Fin.castAdd ((N.factor.ordinaryCount + 1) + N.profiles.count)
    (Fin.castAdd (N.factor.ordinaryCount + N.profiles.count) s)

/-- The atlas ordinary positions. -/
def mbAO (l : Fin N.factor.ordinaryCount) : Fin (mbP L0 hu N Z) :=
  Fin.castAdd ((N.factor.ordinaryCount + 1) + N.profiles.count)
    (Fin.natAdd L0.paramCount (Fin.castAdd N.profiles.count l))

/-- The atlas profile positions. -/
def mbAC (c : Fin N.profiles.count) : Fin (mbP L0 hu N Z) :=
  Fin.castAdd ((N.factor.ordinaryCount + 1) + N.profiles.count)
    (Fin.natAdd L0.paramCount (Fin.natAdd N.factor.ordinaryCount c))

/-- The letter ordinary positions. -/
def mbLO (l : Fin N.factor.ordinaryCount) : Fin (mbP L0 hu N Z) :=
  Fin.natAdd Z.G.paramCount (Fin.castAdd N.profiles.count (Fin.castSucc l))

/-- The letter amplitude position. -/
def mbLA : Fin (mbP L0 hu N Z) :=
  Fin.natAdd Z.G.paramCount (Fin.castAdd N.profiles.count (Fin.last N.factor.ordinaryCount))

/-- The letter profile positions. -/
def mbLC (c : Fin N.profiles.count) : Fin (mbP L0 hu N Z) :=
  Fin.natAdd Z.G.paramCount (Fin.natAdd (N.factor.ordinaryCount + 1) c)

variable (xp : Space (mbP L0 hu N Z)) (e : Space 4)

theorem mb_gat (c : Fin Z.G.paramCount) :
    gat (G := Z.G) (Fin.append xp e) c = xp (Fin.castAdd _ c) :=
  Fin.append_left _ _ _

theorem mb_gend : gend (G := Z.G) (k := N.factor.ordinaryCount) (r := N.profiles.count)
    (Fin.append xp e) = e := by
  funext q
  exact Fin.append_right _ _ _

theorem mb_ordBlk_left (l : Fin N.factor.ordinaryCount) :
    ordBlk (gleftPt (G := Z.G) (Fin.append xp e)) l = xp (mbAO L0 hu N Z l) := by
  have h1 : ordBlk (gleftPt (G := Z.G) (Fin.append xp e)) l =
      gat (G := Z.G) (Fin.append xp e) (Fin.natAdd L0.paramCount (Fin.castAdd _ l)) :=
    Fin.append_left _ _ _
  rw [h1]
  exact mb_gat L0 hu N Z xp e _

theorem mb_ordBlk_right (l : Fin N.factor.ordinaryCount) :
    ordBlk (grightPt (G := Z.G) (Fin.append xp e)) l = xp (mbAO L0 hu N Z l) := by
  have h1 : ordBlk (grightPt (G := Z.G) (Fin.append xp e)) l =
      gat (G := Z.G) (Fin.append xp e) (Fin.natAdd L0.paramCount (Fin.castAdd _ l)) :=
    Fin.append_left _ _ _
  rw [h1]
  exact mb_gat L0 hu N Z xp e _

theorem mb_chiBlk_left (c : Fin N.profiles.count) :
    chiBlk (gleftPt (G := Z.G) (Fin.append xp e)) c = xp (mbAC L0 hu N Z c) := by
  have h1 : chiBlk (gleftPt (G := Z.G) (Fin.append xp e)) c =
      gat (G := Z.G) (Fin.append xp e) (Fin.natAdd L0.paramCount (Fin.natAdd _ c)) :=
    Fin.append_left _ _ _
  rw [h1]
  exact mb_gat L0 hu N Z xp e _

theorem mb_chiBlk_right (c : Fin N.profiles.count) :
    chiBlk (grightPt (G := Z.G) (Fin.append xp e)) c = xp (mbAC L0 hu N Z c) := by
  have h1 : chiBlk (grightPt (G := Z.G) (Fin.append xp e)) c =
      gat (G := Z.G) (Fin.append xp e) (Fin.natAdd L0.paramCount (Fin.natAdd _ c)) :=
    Fin.append_left _ _ _
  rw [h1]
  exact mb_gat L0 hu N Z xp e _

theorem mb_cpt_left : cpt (gleftPt (G := Z.G) (Fin.append xp e)) =
    lgChL L0 (mbι L0 hu N Z) (Fin.append xp e) := by
  rw [lgChL_append]
  funext c
  refine Fin.addCases (fun s => ?_) (fun q => ?_) c
  · have h2 : cpt (gleftPt (G := Z.G) (Fin.append xp e)) (Fin.castAdd 2 s) =
        cblk (gleftPt (G := Z.G) (Fin.append xp e)) s := Fin.append_left _ _ _
    have h3 : cblk (gleftPt (G := Z.G) (Fin.append xp e)) s =
        gat (G := Z.G) (Fin.append xp e) (Fin.castAdd _ s) := Fin.append_left _ _ _
    rw [h2, h3]
    exact (mb_gat L0 hu N Z xp e _).trans
      (Fin.append_left (fun s => xp (mbι L0 hu N Z s)) (leftPlaneL e) s).symm
  · have h2 : cpt (gleftPt (G := Z.G) (Fin.append xp e)) (Fin.natAdd _ q) =
        eblk (gleftPt (G := Z.G) (Fin.append xp e)) q := Fin.append_right _ _ _
    have h3 : eblk (gleftPt (G := Z.G) (Fin.append xp e)) q =
        leftPlaneL (gend (G := Z.G) (k := N.factor.ordinaryCount) (r := N.profiles.count)
          (Fin.append xp e)) q := Fin.append_right _ _ _
    rw [h2, h3, mb_gend]
    exact (Fin.append_right _ _ _).symm

theorem mb_cpt_right : cpt (grightPt (G := Z.G) (Fin.append xp e)) =
    lgChR L0 (mbι L0 hu N Z) (Fin.append xp e) := by
  rw [lgChR_append]
  funext c
  refine Fin.addCases (fun s => ?_) (fun q => ?_) c
  · have h2 : cpt (grightPt (G := Z.G) (Fin.append xp e)) (Fin.castAdd 2 s) =
        cblk (grightPt (G := Z.G) (Fin.append xp e)) s := Fin.append_left _ _ _
    have h3 : cblk (grightPt (G := Z.G) (Fin.append xp e)) s =
        gat (G := Z.G) (Fin.append xp e) (Fin.castAdd _ s) := Fin.append_left _ _ _
    rw [h2, h3]
    exact (mb_gat L0 hu N Z xp e _).trans
      (Fin.append_left (fun s => xp (mbι L0 hu N Z s)) (rightPlaneL e) s).symm
  · have h2 : cpt (grightPt (G := Z.G) (Fin.append xp e)) (Fin.natAdd _ q) =
        eblk (grightPt (G := Z.G) (Fin.append xp e)) q := Fin.append_right _ _ _
    have h3 : eblk (grightPt (G := Z.G) (Fin.append xp e)) q =
        rightPlaneL (gend (G := Z.G) (k := N.factor.ordinaryCount) (r := N.profiles.count)
          (Fin.append xp e)) q := Fin.append_right _ _ _
    rw [h2, h3, mb_gend]
    exact (Fin.append_right _ _ _).symm

theorem mb_gord (l : Fin N.factor.ordinaryCount) :
    gord (G := Z.G) (Fin.append xp e) l = xp (mbLO L0 hu N Z l) := by
  have h1 : gord (G := Z.G) (k := N.factor.ordinaryCount) (r := N.profiles.count)
      (Fin.append xp e) l = Fin.append xp e (Fin.castAdd 4 (mbLO L0 hu N Z l)) := rfl
  rw [h1, Fin.append_left]

theorem mb_gA : gA (G := Z.G) (k := N.factor.ordinaryCount) (r := N.profiles.count)
    (Fin.append xp e) = xp (mbLA L0 hu N Z) := by
  have h1 : gA (G := Z.G) (k := N.factor.ordinaryCount) (r := N.profiles.count)
      (Fin.append xp e) = Fin.append xp e (Fin.castAdd 4 (mbLA L0 hu N Z)) := rfl
  rw [h1, Fin.append_left]

theorem mb_gchi (c : Fin N.profiles.count) :
    gchi (G := Z.G) (Fin.append xp e) c = xp (mbLC L0 hu N Z c) := by
  have h1 : gchi (G := Z.G) (k := N.factor.ordinaryCount) (r := N.profiles.count)
      (Fin.append xp e) c = Fin.append xp e (Fin.castAdd 4 (mbLC L0 hu N Z c)) := rfl
  rw [h1, Fin.append_left]

#print axioms mb_cpt_left

end Hilbert16.TerminalAnnuli
