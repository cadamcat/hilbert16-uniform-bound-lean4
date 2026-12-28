import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LitGraph
import Hilbert16.TerminalAnnuli.LitStage
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogArgs
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.ShortGraph
import Hilbert16.TerminalAnnuli.ShortIdx
import Hilbert16.TerminalAnnuli.ShortSys
import Hilbert16.TerminalAnnuli.StepAct
import Hilbert16.TerminalAnnuli.StepBundle
import Hilbert16.TerminalAnnuli.StepFlow
import Hilbert16.TerminalAnnuli.StepOp
/-!
# Short-letter graph points

At a point of the chart product, the first stage adds the logarithms of the
chart clock and state slots, which are the logarithmic clock and state of the
atlas. The room-argument bundle of the short letter, evaluated at the
resulting system point, is the room point of the letter's logarithmic
arguments.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : LiteralChartPresentation P) {P' : ScalarIdentityPiece A} (hu : LitWitness L0 P')
variable (i j : Fin L0.count)
variable {nL nR r k : ℕ} (D : LogSpecData nL nR r k)

section Branch

variable (x : Space (shortPDim L0 hu (k := k) (r := r) + 4))

theorem piL_eq : piL L0 hu (k := k) (r := r) x = leftPt (C := shortAtlas L0 hu) x := by
  simp [piL, leftPt, latl, lend]

theorem piR_eq : piR L0 hu (k := k) (r := r) x = rightPt (C := shortAtlas L0 hu) x := by
  simp [piR, rightPt, latl, lend]

/-- Left chart block of the product branch. -/
def bI : Space (L0.aux i) := (L0.chart i).graph.branch (piL L0 hu (k := k) (r := r) x)

/-- Right chart block of the product branch. -/
def bJ : Space (L0.aux j) := (L0.chart j).graph.branch (piR L0 hu (k := k) (r := r) x)

/-- The four logarithmic tie values. -/
def lgv : Space 4 := fun t =>
  stageInv (some (shortCoef L0 hu t))
    (shortTie L0 hu i j t (Fin.append x (Fin.append (bI L0 hu i x) (bJ L0 hu j x))))

theorem chartsProd_branch :
    (chartsProd L0 hu i j (k := k) (r := r)).branch x =
      Fin.append (bI L0 hu i x) (bJ L0 hu j x) := rfl

theorem shortStage1_branch :
    (shortStage1 L0 hu i j (k := k) (r := r)).branch x =
      Fin.append (Fin.append (bI L0 hu i x) (bJ L0 hu j x)) (lgv L0 hu i j x) := rfl

theorem shortTie_val (u : Space (L0.aux i)) (v : Space (L0.aux j)) :
    shortTie L0 hu i j (k := k) (r := r) 0 (Fin.append x (Fin.append u v)) = u (L0.slotA hu.T i) ∧
    shortTie L0 hu i j (k := k) (r := r) 1 (Fin.append x (Fin.append u v)) = u (L0.slotB hu.T i) ∧
    shortTie L0 hu i j (k := k) (r := r) 2 (Fin.append x (Fin.append u v)) = v (L0.slotA hu.T j) ∧
    shortTie L0 hu i j (k := k) (r := r) 3 (Fin.append x (Fin.append u v)) = v (L0.slotB hu.T j) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [shortTie, shortSlot]

theorem lgv_val :
    lgv L0 hu i j x 0 = lΘL (C := shortAtlas L0 hu) (k := k) (r := r) i x ∧
    lgv L0 hu i j x 1 = lΥL (C := shortAtlas L0 hu) (k := k) (r := r) i x ∧
    lgv L0 hu i j x 2 = lΘR (C := shortAtlas L0 hu) (k := k) (r := r) j x ∧
    lgv L0 hu i j x 3 = lΥR (C := shortAtlas L0 hu) (k := k) (r := r) j x := by
  obtain ⟨h0, h1, h2, h3⟩ := shortTie_val L0 hu i j x (bI L0 hu i x) (bJ L0 hu j x)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [lgv, stageInv]
    rw [h0]
    show Real.log _ / (hu.T.cA : ℝ) = _
    rw [log_div_sign hu.T.hA]
    simp only [bI, piL_eq]
    rfl
  · simp only [lgv, stageInv]
    rw [h1]
    show Real.log _ / (hu.T.cB : ℝ) = _
    rw [log_div_sign hu.T.hB]
    simp only [bI, piL_eq]
    rfl
  · simp only [lgv, stageInv]
    rw [h2]
    show Real.log _ / (hu.T.cA : ℝ) = _
    rw [log_div_sign hu.T.hA]
    simp only [bJ, piR_eq]
    rfl
  · simp only [lgv, stageInv]
    rw [h3]
    show Real.log _ / (hu.T.cB : ℝ) = _
    rw [log_div_sign hu.T.hB]
    simp only [bJ, piR_eq]
    rfl

/-- The system point of the first-stage graph point. -/
theorem shortSys_actual (xp : Space (shortPDim L0 hu (k := k) (r := r))) (e : Space 4) :
    shortSysL L0 hu i j (Fin.append (Fin.append xp e)
      ((shortStage1 L0 hu i j (k := k) (r := r)).branch (Fin.append xp e))) =
      shortPt L0 hu i j xp e (bI L0 hu i (Fin.append xp e)) (bJ L0 hu j (Fin.append xp e))
        (lgv L0 hu i j (Fin.append xp e)) 0 := by
  rw [shortSysL_append, shortStage1_branch]
  rfl

end Branch

section Bundle

variable {cc : ℕ} {Qc : Fin cc → PrimitiveCall (shortDim L0 hu i j (k := k) (r := r))}
variable (R : ℝ) (hR : 0 < R)
variable (xp : Space (shortPDim L0 hu (k := k) (r := r))) (e : Space 4)
  (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4) (o : ℝ)

theorem lenE_at : ((lenE (Qc := Qc) L0 hu i j)).eval (shortPt L0 hu i j xp e bi bj lg o) =
    lg 2 + -1 * lg 0 := by
  simp [lenE, TerminalExpression.eval]

theorem slopeE_at : ((slopeE (Qc := Qc) L0 hu i j D)).eval (shortPt L0 hu i j xp e bi bj lg o) =
    (D.κ : ℝ) * (xp (Fin.natAdd (shortAtlas L0 hu).paramCount (Fin.castAdd r (Fin.last k))) *
      (lg 2 + -1 * lg 0)) := by
  simp [slopeE, lenE, TerminalExpression.eval]

theorem ampLE_at (l : Fin D.spec.left.count) :
    ((ampLE (Qc := Qc) L0 hu i j D l)).eval (shortPt L0 hu i j xp e bi bj lg o) =
      xp (Fin.natAdd (shortAtlas L0 hu).paramCount (Fin.natAdd (k + 1) (D.σ (.inl l)))) *
        Real.exp ((D.a (D.σ (.inl l)) : ℝ) * lg 0 + (D.β (D.σ (.inl l)) : ℝ) * lg 1) := by
  simp only [ampLE, TerminalExpression.eval, shortPt_chi, Pi.add_apply, add_mul,
    Finset.sum_add_distrib, shortSupp_sum, shortPt_tie, zero_add]

theorem ampHE_at (l : Fin D.spec.right.count) :
    ((ampHE (Qc := Qc) L0 hu i j D R hR l)).eval (shortPt L0 hu i j xp e bi bj lg o) =
      xp (Fin.natAdd (shortAtlas L0 hu).paramCount (Fin.natAdd (k + 1) (D.σ (.inr l)))) *
        Real.exp ((D.a (D.σ (.inr l)) : ℝ) * lg 2 + (D.β (D.σ (.inr l)) : ℝ) * lg 1 +
          (D.β (D.σ (.inr l)) : ℝ) *
            (xp (Fin.natAdd (shortAtlas L0 hu).paramCount (Fin.castAdd r (Fin.last k))) *
              (lg 2 + -1 * lg 0))) := by
  simp only [ampHE, ampHA, driftRateE, lenE, TerminalExpression.eval, expOp_eval,
    shortPt_chi, shortPt_a0, Pi.add_apply, add_mul, Finset.sum_add_distrib, shortSupp_sum,
    shortPt_tie, zero_add, Real.exp_add]

theorem paramE_at (s : Fin D.spec.ordinaryDimension) :
    ((paramE (Qc := Qc) L0 hu i j D s)).eval (shortPt L0 hu i j xp e bi bj lg o) =
      xp (Fin.natAdd (shortAtlas L0 hu).paramCount
        (Fin.castAdd r (Fin.cast (specOrdDim D) s))) := by
  simp only [paramE, TerminalExpression.eval]
  induction Fin.cast (specOrdDim D) s using Fin.lastCases with
  | last => simp
  | cast t => simp

end Bundle

section Room

variable {cc : ℕ} {Qc : Fin cc → PrimitiveCall (shortDim L0 hu i j (k := k) (r := r))}
variable (R : ℝ) (hR : 0 < R)
variable (xp : Space (shortPDim L0 hu (k := k) (r := r))) (e : Space 4) (o : ℝ)

theorem leta_append (s : Fin (k + 1)) :
    leta (C := shortAtlas L0 hu) (r := r) (Fin.append xp e) s =
      xp (Fin.natAdd (shortAtlas L0 hu).paramCount (Fin.castAdd r s)) := by
  simp [leta, blk1, blk2]

theorem lchi_append (c : Fin r) :
    lchi (C := shortAtlas L0 hu) (k := k) (Fin.append xp e) c =
      xp (Fin.natAdd (shortAtlas L0 hu).paramCount (Fin.natAdd (k + 1) c)) := by
  simp [lchi, blk1, blk2]

/-- At the system point of a graph point, the bundle room point is the room
point of the logarithmic arguments. -/
theorem bundleRoom_actual :
    bundleRoom (bundleShort (Qc := Qc) L0 hu i j D R hR)
      (shortPt L0 hu i j xp e (bI L0 hu i (Fin.append xp e)) (bJ L0 hu j (Fin.append xp e))
        (lgv L0 hu i j (Fin.append xp e)) o) =
      logArgsOf (shortAtlas L0 hu) i j D (Fin.append xp e) := by
  obtain ⟨h0, h1, h2, h3⟩ := lgv_val L0 hu i j (k := k) (r := r) (Fin.append xp e)
  have hA0 : lA0 (C := shortAtlas L0 hu) (k := k) (r := r) (Fin.append xp e) =
      xp (Fin.natAdd (shortAtlas L0 hu).paramCount (Fin.castAdd r (Fin.last k))) := by
    simp only [lA0, leta_append]
  set y := Fin.append xp e
  have eL : sLen D.spec (logArgsOf (shortAtlas L0 hu) i j D y) =
      lLen (C := shortAtlas L0 hu) (k := k) (r := r) i j y := mixedLength_logArgs y
  have eW : sSl D.spec (logArgsOf (shortAtlas L0 hu) i j D y) =
      (D.κ : ℝ) * lA0 (C := shortAtlas L0 hu) (k := k) (r := r) y *
        lLen (C := shortAtlas L0 hu) (k := k) (r := r) i j y := mixedSlope_logArgs y
  have eE : sE D.spec (logArgsOf (shortAtlas L0 hu) i j D y) = lE (shortAtlas L0 hu) i D y :=
    mixedLeft_logArgs y
  have eH : sH D.spec (logArgsOf (shortAtlas L0 hu) i j D y) = lH (shortAtlas L0 hu) i j D y :=
    mixedRight_logArgs y
  have eI : sIn D.spec (logArgsOf (shortAtlas L0 hu) i j D y) = 0 := mixedInput_logArgs y
  have eP : sPar D.spec (logArgsOf (shortAtlas L0 hu) i j D y) =
      leta (C := shortAtlas L0 hu) (r := r) y := mixedParam_logArgs y
  apply mixed_ext
  · rw [bundleLen, eL]
    show ((lenE (Qc := Qc) L0 hu i j)).eval _ = _
    rw [lenE_at, h0, h2]
    simp only [lLen]
    ring
  · rw [bundleSlope, eW]
    show ((slopeE (Qc := Qc) L0 hu i j D)).eval _ = _
    rw [slopeE_at, h0, h2, hA0]
    simp only [lLen]
    ring
  · funext l
    rw [bundleLeft, eE]
    show ((ampLE (Qc := Qc) L0 hu i j D l)).eval _ = _
    rw [ampLE_at, h0, h1]
    simp only [lE, lchi_append, y]
  · funext l
    rw [bundleRight, eH]
    show ((ampHE (Qc := Qc) L0 hu i j D R hR l)).eval _ = _
    rw [ampHE_at, h0, h1, h2]
    simp only [lH, lchi_append, hA0, lLen, y]
    ring_nf
  · rw [bundleInput, eI]
    rfl
  · funext s
    rw [bundleParam, eP]
    show ((paramE (Qc := Qc) L0 hu i j D s)).eval _ = _
    rw [paramE_at]
    exact (leta_append L0 hu xp e _).symm

end Room

end Hilbert16.TerminalAnnuli
