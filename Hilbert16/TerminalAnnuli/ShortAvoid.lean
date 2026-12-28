import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LitExpr
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.ShortIdx
import Hilbert16.TerminalAnnuli.ShortSys
import Hilbert16.TerminalAnnuli.ShortTower
import Hilbert16.TerminalAnnuli.StepBundle
import Hilbert16.TerminalAnnuli.StepFlow
import Hilbert16.TerminalAnnuli.StepIdentity
import Hilbert16.TerminalAnnuli.StepOp
/-!
# The output coordinate is not read by the short-letter expressions

The output expression and the tower margins of a short letter read only the
logarithmic tie coordinates and the letter parameter, never the output
coordinate. Changing the output coordinate therefore changes neither the
output expression nor any margin.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Filter
open scoped Topology

section Generic

variable {S : MixedSpec} {D c : ℕ} {P : Fin c → PrimitiveCall D}

/-- A room bundle whose expressions avoid a coordinate. -/
structure BundleAvoids (G : StepBundle P S) (s : Fin D) : Prop where
  len : AvoidsCoord G.LE s
  slope : AvoidsCoord G.WE s
  left : ∀ j, AvoidsCoord (G.EE j) s
  right : ∀ j, AvoidsCoord (G.HE j) s
  input : AvoidsCoord G.IE s
  param : ∀ j, AvoidsCoord (G.PE j) s

theorem bundleRoom_avoid {G : StepBundle P S} {s : Fin D} (hG : BundleAvoids G s)
    {x y : Space D} (hxy : ∀ t, t ≠ s → x t = y t) : bundleRoom G x = bundleRoom G y := by
  simp only [bundleRoom, hG.len x y hxy, hG.slope x y hxy, hG.input x y hxy,
    fun j => hG.left j x y hxy, fun j => hG.right j x y hxy, fun j => hG.param j x y hxy]

theorem iterExprX_avoid (B : StepBox S) {G : StepBundle P S} {s : Fin D} (hG : BundleAvoids G s)
    (R : ℝ) (hR : 0 < R) (N : ℕ) (hN : (N : ℝ) ≠ 0) (m : ℕ) :
    AvoidsCoord (iterExprX (P := P) B G R hR N m) s := by
  intro x y hxy
  rw [iterExprX_eval B G R hR N hN x m, iterExprX_eval B G R hR N hN y m,
    bundleRoom_avoid hG hxy]

end Generic

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : LiteralChartPresentation P) {P' : ScalarIdentityPiece A} (hu : LitWitness L0 P')
variable (i j : Fin L0.count)
variable {nL nR r k : ℕ} (D : LogSpecData nL nR r k)
variable (B : StepBox D.spec) (R : ℝ) (hR : 0 < R) (N : ℕ)
variable {cc : ℕ} {Qc : Fin cc → PrimitiveCall (shortDim L0 hu i j (k := k) (r := r))}

theorem tieIdx_ne_out (t : Fin 4) : tieIdx L0 hu i j (k := k) (r := r) t ≠ outIdx L0 hu i j := by
  rw [tieIdx_eq, outIdx_eq]
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

theorem a0Idx_ne_out : a0Idx L0 hu i j (k := k) (r := r) ≠ outIdx L0 hu i j := by
  rw [outIdx_eq]
  intro h
  have := congrArg Fin.val h
  simp [a0Idx, Fin.val_natAdd, shortPDim, logParamCount] at this
  omega

theorem chiIdx_ne_out (c : Fin r) : chiIdx L0 hu i j (k := k) (r := r) c ≠ outIdx L0 hu i j := by
  rw [outIdx_eq]
  intro h
  have := congrArg Fin.val h
  simp [chiIdx, Fin.val_natAdd, shortPDim, logParamCount] at this
  omega

theorem ordIdx_ne_out (s : Fin k) : ordIdx L0 hu i j (k := k) (r := r) s ≠ outIdx L0 hu i j := by
  rw [outIdx_eq]
  intro h
  have := congrArg Fin.val h
  simp [ordIdx, Fin.val_natAdd, shortPDim, logParamCount] at this
  omega

theorem shortSupp_out (t : Fin 4) (v : ℝ) :
    shortSupp L0 hu i j (tieIdx L0 hu i j (k := k) (r := r) t) v (outIdx L0 hu i j) = 0 := by
  simp [shortSupp, Ne.symm (tieIdx_ne_out L0 hu i j t)]

theorem lenE_avoid : AvoidsCoord (lenE (Qc := Qc) L0 hu i j) (outIdx L0 hu i j) :=
  avoidsCoord_add (avoidsCoord_coordinate (tieIdx_ne_out L0 hu i j 2))
    (avoidsCoord_mul (avoidsCoord_constant _ _) (avoidsCoord_coordinate (tieIdx_ne_out L0 hu i j 0)))

theorem slopeE_avoid : AvoidsCoord (slopeE (Qc := Qc) L0 hu i j D) (outIdx L0 hu i j) :=
  avoidsCoord_mul (avoidsCoord_constant _ _)
    (avoidsCoord_mul (avoidsCoord_coordinate (a0Idx_ne_out L0 hu i j)) (lenE_avoid L0 hu i j))

theorem driftRateE_avoid (l : Fin D.spec.right.count) :
    AvoidsCoord (driftRateE (Qc := Qc) L0 hu i j D l) (outIdx L0 hu i j) :=
  avoidsCoord_mul (avoidsCoord_constant _ _)
    (avoidsCoord_mul (avoidsCoord_coordinate (a0Idx_ne_out L0 hu i j)) (lenE_avoid L0 hu i j))

theorem bundleShort_avoid :
    BundleAvoids (bundleShort (Qc := Qc) L0 hu i j D R hR) (outIdx L0 hu i j) where
  len := lenE_avoid L0 hu i j
  slope := slopeE_avoid L0 hu i j D
  left := fun l => avoidsCoord_mul (avoidsCoord_coordinate (chiIdx_ne_out L0 hu i j _))
    (avoidsCoord_affine (by
      simp only [Pi.add_apply, shortSupp_out, add_zero]))
  right := fun l => avoidsCoord_mul (avoidsCoord_coordinate (chiIdx_ne_out L0 hu i j _))
    (avoidsCoord_mul (avoidsCoord_affine (by
      simp only [Pi.add_apply, shortSupp_out, add_zero]))
      (avoidsCoord_analytic (fun _ => driftRateE_avoid L0 hu i j D l)))
  input := avoidsCoord_constant _ _
  param := fun s => by
    show AvoidsCoord (paramE (Qc := Qc) L0 hu i j D s) (outIdx L0 hu i j)
    unfold paramE
    apply avoidsCoord_coordinate
    induction Fin.cast (specOrdDim D) s using Fin.lastCases with
    | last => simpa using a0Idx_ne_out L0 hu i j
    | cast t => simpa using ordIdx_ne_out L0 hu i j t

theorem outputE_avoid (hN : 0 < N) :
    AvoidsCoord (outputE (Qc := Qc) L0 hu i j D B R hR N) (outIdx L0 hu i j) := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  exact avoidsCoord_add
    (avoidsCoord_add (avoidsCoord_coordinate (tieIdx_ne_out L0 hu i j 3))
      (avoidsCoord_mul (avoidsCoord_constant _ _) (avoidsCoord_coordinate (tieIdx_ne_out L0 hu i j 1))))
    (avoidsCoord_add (avoidsCoord_mul (avoidsCoord_constant _ _)
        (avoidsCoord_mul (avoidsCoord_coordinate (a0Idx_ne_out L0 hu i j)) (lenE_avoid L0 hu i j)))
      (avoidsCoord_mul (avoidsCoord_constant _ _)
        (iterExprX_avoid B (bundleShort_avoid L0 hu i j D R hR) R hR N hNr N)))

/-- The tower margins avoid the output coordinate. -/
theorem towerM_avoid (hN : 0 < N) (ι) :
    AvoidsCoord (towerM (Qc := Qc) L0 hu i j D B R hR N ι) (outIdx L0 hu i j) := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hGa := bundleShort_avoid (Qc := Qc) L0 hu i j D R hR
  intro x y hxy
  have hL := hGa.len x y hxy
  have hW := hGa.slope x y hxy
  have hE := fun l => hGa.left l x y hxy
  have hH := fun l => hGa.right l x y hxy
  have hPr := fun l => hGa.param l x y hxy
  have hDr := fun l => driftRateE_avoid (Qc := Qc) L0 hu i j D l x y hxy
  have hIt := fun m => iterExprX_avoid B hGa R hR N hNr m x y hxy
  rcases ι with (l | l | ml | ml | ml | ml | u | u | u | u | ml | ml | ml | ml | l | l | m | m)
  · show ((towerM (Qc := Qc) L0 hu i j D B R hR N _)).eval x = ((towerM (Qc := Qc) L0 hu i j D B R hR N _)).eval y
    simp only [towerM, mDriftNeg_eval, hDr l]
  · show ((towerM (Qc := Qc) L0 hu i j D B R hR N _)).eval x = ((towerM (Qc := Qc) L0 hu i j D B R hR N _)).eval y
    simp only [towerM, mDriftPos_eval, hDr l]
  · show ((towerM (Qc := Qc) L0 hu i j D B R hR N _)).eval x = ((towerM (Qc := Qc) L0 hu i j D B R hR N _)).eval y
    simp only [towerM, mRateLNeg_eval, rateLeftX_eval, hL, hW]
  · show ((towerM (Qc := Qc) L0 hu i j D B R hR N _)).eval x = ((towerM (Qc := Qc) L0 hu i j D B R hR N _)).eval y
    simp only [towerM, mRateLPos_eval, rateLeftX_eval, hL, hW]
  · show ((towerM (Qc := Qc) L0 hu i j D B R hR N _)).eval x = ((towerM (Qc := Qc) L0 hu i j D B R hR N _)).eval y
    simp only [towerM, mRateRNeg_eval, rateRightX_eval, hL, hW]
  · show ((towerM (Qc := Qc) L0 hu i j D B R hR N _)).eval x = ((towerM (Qc := Qc) L0 hu i j D B R hR N _)).eval y
    simp only [towerM, mRateRPos_eval, rateRightX_eval, hL, hW]
  · show ((towerM (Qc := Qc) L0 hu i j D B R hR N _)).eval x = ((towerM (Qc := Qc) L0 hu i j D B R hR N _)).eval y
    simp only [towerM, mLenNegX_eval, lenX_eval B _ N hNr, hL]
  · show ((towerM (Qc := Qc) L0 hu i j D B R hR N _)).eval x = ((towerM (Qc := Qc) L0 hu i j D B R hR N _)).eval y
    simp only [towerM, mLenPosX_eval, lenX_eval B _ N hNr, hL]
  · show ((towerM (Qc := Qc) L0 hu i j D B R hR N _)).eval x = ((towerM (Qc := Qc) L0 hu i j D B R hR N _)).eval y
    simp only [towerM, mSlopeNegX_eval, slopeX_eval B _ N hNr, hW]
  · show ((towerM (Qc := Qc) L0 hu i j D B R hR N _)).eval x = ((towerM (Qc := Qc) L0 hu i j D B R hR N _)).eval y
    simp only [towerM, mSlopePosX_eval, slopeX_eval B _ N hNr, hW]
  · show ((towerM (Qc := Qc) L0 hu i j D B R hR N _)).eval x = ((towerM (Qc := Qc) L0 hu i j D B R hR N _)).eval y
    simp only [towerM, mLeftNegX_eval, leftX_eval, rateLeftX_eval, hL, hW, hE ml.2]
  · show ((towerM (Qc := Qc) L0 hu i j D B R hR N _)).eval x = ((towerM (Qc := Qc) L0 hu i j D B R hR N _)).eval y
    simp only [towerM, mLeftPosX_eval, leftX_eval, rateLeftX_eval, hL, hW, hE ml.2]
  · show ((towerM (Qc := Qc) L0 hu i j D B R hR N _)).eval x = ((towerM (Qc := Qc) L0 hu i j D B R hR N _)).eval y
    simp only [towerM, mRightNegX_eval, rightX_eval, rateRightX_eval, hL, hW, hH ml.2]
  · show ((towerM (Qc := Qc) L0 hu i j D B R hR N _)).eval x = ((towerM (Qc := Qc) L0 hu i j D B R hR N _)).eval y
    simp only [towerM, mRightPosX_eval, rightX_eval, rateRightX_eval, hL, hW, hH ml.2]
  · show ((towerM (Qc := Qc) L0 hu i j D B R hR N _)).eval x = ((towerM (Qc := Qc) L0 hu i j D B R hR N _)).eval y
    simp only [towerM, mParamNegX_eval, paramX_eval, hPr l]
  · show ((towerM (Qc := Qc) L0 hu i j D B R hR N _)).eval x = ((towerM (Qc := Qc) L0 hu i j D B R hR N _)).eval y
    simp only [towerM, mParamPosX_eval, paramX_eval, hPr l]
  · show ((towerM (Qc := Qc) L0 hu i j D B R hR N _)).eval x = ((towerM (Qc := Qc) L0 hu i j D B R hR N _)).eval y
    simp only [towerM, mInputNegX_eval, inputX_eval, hIt m.val]
  · show ((towerM (Qc := Qc) L0 hu i j D B R hR N _)).eval x = ((towerM (Qc := Qc) L0 hu i j D B R hR N _)).eval y
    simp only [towerM, mInputPosX_eval, inputX_eval, hIt m.val]

/-- Changing the output coordinate of a system point changes no avoiding
expression. -/
theorem eval_out_irrel {E : TerminalExpression Qc} (hE : AvoidsCoord E (outIdx L0 hu i j))
    (xp : Space (shortPDim L0 hu (k := k) (r := r))) (e : Space 4)
    (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4) (o o' : ℝ) :
    E.eval (shortPt L0 hu i j xp e bi bj lg o) = E.eval (shortPt L0 hu i j xp e bi bj lg o') := by
  apply hE
  intro t ht
  rw [shortPt_update L0 hu i j xp e bi bj lg o o', Function.update_of_ne ht]

end Hilbert16.TerminalAnnuli
