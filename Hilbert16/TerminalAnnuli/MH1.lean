import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ArgsBundle
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3InverseUse
import Hilbert16.TerminalAnnuli.L3ShiftOp
import Hilbert16.TerminalAnnuli.L3Zero
import Hilbert16.TerminalAnnuli.LMAvoid
import Hilbert16.TerminalAnnuli.LMGraph
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogLayerField
import Hilbert16.TerminalAnnuli.LogLayerSpec
import Hilbert16.TerminalAnnuli.MxB1
import Hilbert16.TerminalAnnuli.MxBIdx
import Hilbert16.TerminalAnnuli.MxBOp
import Hilbert16.TerminalAnnuli.ShortSys
/-!
# Straightened letters with three auxiliary stages: positions and operation ties

The systems of the straightened letters with trims have, besides the three
operation ties (straightened states at both ends and the straightened
slope), `m` further auxiliary ties and `na` kernel arguments, and may call
primitives. This file repeats the operation ties of the short letters over
such systems.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Metric

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : LiteralChartPresentation P) {P' : ScalarIdentityPiece A}
  (hu : LitWitness L0 P')
variable (i j : Fin L0.count)
variable {ε : ℝ} (N : AnnulusData P' ε) (Z : L3CellData (shortAtlas L0 hu) N)
variable (m nc nd na : ℕ)

/-- The system dimension. -/
abbrev mhDim : ℕ := lmDim L0 i j (mbP L0 hu N Z) (3 + m) nc nd na

/-- Positions of the system. -/
abbrev mhT (t : Fin 4) : Fin (mhDim L0 hu i j N Z m nc nd na) :=
  lmTieI L0 i j (mbP L0 hu N Z) (3 + m) nc nd na t
abbrev mhX (s : Fin (mbP L0 hu N Z)) : Fin (mhDim L0 hu i j N Z m nc nd na) :=
  lmP L0 i j (mbP L0 hu N Z) (3 + m) nc nd na s
abbrev mhB (q : Fin 3) : Fin (mhDim L0 hu i j N Z m nc nd na) :=
  lmB L0 i j (mbP L0 hu N Z) (3 + m) nc nd na (Fin.castAdd m q)

variable {cc : ℕ} {Qc : Fin cc → PrimitiveCall (mhDim L0 hu i j N Z m nc nd na)}

section Exprs

/-- The cell-block slow-curve point at the end with logarithmic state tie `t`. -/
def mhSArgs (t : Fin 4) : Fin (N.factor.ordinaryCount + Z.S0.card) → TerminalExpression Qc :=
  fun c => Fin.addCases (fun l => .coordinate (mhX L0 hu i j N Z m nc nd na (mbAO L0 hu N Z l)))
    (fun s => .mul (.coordinate (mhX L0 hu i j N Z m nc nd na (mbAC L0 hu N Z (mbτ L0 hu N Z s))))
      (.affineExponential 0 (supp1 (mhT L0 hu i j N Z m nc nd na t) (slowBeta Z.S0 Z.T.D Z.T.Ws s)))) c

/-- The straightened-state tie at the end with logarithmic state tie `t`. -/
def mhStPsi (t : Fin 4) : TerminalExpression Qc :=
  .add (.coordinate (mhT L0 hu i j N Z m nc nd na t)) (.analytic _ (shiftOp Z.T) (mhSArgs L0 hu i j N Z m nc nd na t))

/-- The straightened slow amplitude at the left end. -/
def mhYsE (s : Fin Z.S0.card) : TerminalExpression Qc :=
  .mul (.coordinate (mhX L0 hu i j N Z m nc nd na (mbLC L0 hu N Z (mbτL L0 hu N Z s))))
    (.mul (.affineExponential 0
      (supp1 (mhT L0 hu i j N Z m nc nd na 0) ((l3aq (shortAtlas L0 hu) N (mbτL L0 hu N Z s) : ℚ) : ℝ) +
        supp1 (mhT L0 hu i j N Z m nc nd na 1) ((Z.L.I.β (mbτL L0 hu N Z s) : ℚ) : ℝ)))
      (.analytic _ (expShiftOp Z.T ((Z.L.I.β (mbτL L0 hu N Z s) : ℚ) : ℝ)) (mhSArgs L0 hu i j N Z m nc nd na 1)))

/-- The rescaled average argument. -/
def mhBArgs : Fin (N.factor.ordinaryCount + Z.S0.card) → TerminalExpression Qc :=
  fun c => Fin.addCases
    (fun l => .mul (.constant (2 / Z.T.δ))
      (.add (.coordinate (mhX L0 hu i j N Z m nc nd na (mbLO L0 hu N Z l))) (.constant (-(o0Real Z.T l)))))
    (fun s => .mul (.constant (1 / Z.T.r0)) (mhYsE L0 hu i j N Z m nc nd na s)) c

/-- The straightened-slope tie. -/
def mhPhatPsi : TerminalExpression Qc :=
  .mul (.coordinate (mhX L0 hu i j N Z m nc nd na (mbLA L0 hu N Z)))
    (.inv (.analytic _ (bOp Z.T) (mhBArgs L0 hu i j N Z m nc nd na)))

/-- The auxiliary ties. -/
def mhψ3 : Fin 3 → TerminalExpression Qc :=
  ![mhStPsi L0 hu i j N Z m nc nd na 1, mhStPsi L0 hu i j N Z m nc nd na 3, mhPhatPsi L0 hu i j N Z m nc nd na]

end Exprs

section Eval

variable (z : Space (mhDim L0 hu i j N Z m nc nd na))

/-- The real slow-curve point read from a system point. -/
def mhSPt (t : Fin 4) : Space (N.factor.ordinaryCount + Z.S0.card) :=
  Fin.append (fun l => z (mhX L0 hu i j N Z m nc nd na (mbAO L0 hu N Z l)))
    (fun s => z (mhX L0 hu i j N Z m nc nd na (mbAC L0 hu N Z (mbτ L0 hu N Z s))) *
      Real.exp (slowBeta Z.S0 Z.T.D Z.T.Ws s * z (mhT L0 hu i j N Z m nc nd na t)))

theorem mhSArgs_eval (t : Fin 4) :
    (fun c => (mhSArgs (Qc := Qc) L0 hu i j N Z m nc nd na t c).eval z) = mhSPt L0 hu i j N Z m nc nd na z t := by
  funext c
  refine Fin.addCases (fun l => ?_) (fun s => ?_) c
  · simp [mhSArgs, mhSPt, TerminalExpression.eval]
  · simp [mhSArgs, mhSPt, TerminalExpression.eval, supp1_sum]

theorem mhStPsi_eval (t : Fin 4) :
    (mhStPsi (Qc := Qc) L0 hu i j N Z m nc nd na t).eval z =
      z (mhT L0 hu i j N Z m nc nd na t) + (shiftOp Z.T).value (mhSPt L0 hu i j N Z m nc nd na z t) := by
  simp only [mhStPsi, TerminalExpression.eval]
  rw [mhSArgs_eval]

/-- The straightened slow amplitudes read from a system point. -/
def mhYs : Space Z.S0.card := fun s =>
  z (mhX L0 hu i j N Z m nc nd na (mbLC L0 hu N Z (mbτL L0 hu N Z s))) *
    (Real.exp (((l3aq (shortAtlas L0 hu) N (mbτL L0 hu N Z s) : ℚ) : ℝ) * z (mhT L0 hu i j N Z m nc nd na 0) +
      ((Z.L.I.β (mbτL L0 hu N Z s) : ℚ) : ℝ) * z (mhT L0 hu i j N Z m nc nd na 1)) *
    Real.exp (((Z.L.I.β (mbτL L0 hu N Z s) : ℚ) : ℝ) * (shiftOp Z.T).value (mhSPt L0 hu i j N Z m nc nd na z 1)))

theorem mhYsE_eval (s : Fin Z.S0.card) :
    (mhYsE (Qc := Qc) L0 hu i j N Z m nc nd na s).eval z = mhYs L0 hu i j N Z m nc nd na z s := by
  simp only [mhYsE, mhYs, TerminalExpression.eval, Pi.add_apply, add_mul,
    Finset.sum_add_distrib, supp1_sum, zero_add]
  rw [mhSArgs_eval]
  rfl

theorem mhBArgs_eval :
    (fun c => (mhBArgs (Qc := Qc) L0 hu i j N Z m nc nd na c).eval z) =
      bArg Z.T (fun l => z (mhX L0 hu i j N Z m nc nd na (mbLO L0 hu N Z l))) (mhYs L0 hu i j N Z m nc nd na z) := by
  funext c
  refine Fin.addCases (fun l => ?_) (fun s => ?_) c
  · simp only [mhBArgs, bArg, Fin.addCases_left, Fin.append_left, TerminalExpression.eval]
    ring
  · simp only [mhBArgs, bArg, Fin.addCases_right, Fin.append_right, TerminalExpression.eval,
      mhYsE_eval]
    ring

theorem mhPhatPsi_eval :
    (mhPhatPsi (Qc := Qc) L0 hu i j N Z m nc nd na).eval z =
      z (mhX L0 hu i j N Z m nc nd na (mbLA L0 hu N Z)) *
        ((bOp Z.T).value (bArg Z.T (fun l => z (mhX L0 hu i j N Z m nc nd na (mbLO L0 hu N Z l)))
          (mhYs L0 hu i j N Z m nc nd na z)))⁻¹ := by
  simp only [mhPhatPsi, TerminalExpression.eval]
  rw [mhBArgs_eval]

end Eval

end Hilbert16.TerminalAnnuli
