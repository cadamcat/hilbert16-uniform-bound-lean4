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
import Hilbert16.TerminalAnnuli.LGGraph
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogLayerField
import Hilbert16.TerminalAnnuli.LogLayerSpec
import Hilbert16.TerminalAnnuli.MxB1
import Hilbert16.TerminalAnnuli.MxBIdx
import Hilbert16.TerminalAnnuli.MxBOp
import Hilbert16.TerminalAnnuli.ShortSys
/-!
# Straightened letters with further ties: positions and operation ties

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
variable (m na : ℕ)

/-- The system dimension. -/
abbrev mgDim : ℕ := lgDim L0 i j (mbP L0 hu N Z) (3 + m) na

/-- Positions of the system. -/
abbrev mgT (t : Fin 4) : Fin (mgDim L0 hu i j N Z m na) :=
  lgTieI L0 i j (mbP L0 hu N Z) (3 + m) na t
abbrev mgX (s : Fin (mbP L0 hu N Z)) : Fin (mgDim L0 hu i j N Z m na) :=
  lgP L0 i j (mbP L0 hu N Z) (3 + m) na s
abbrev mgB (q : Fin 3) : Fin (mgDim L0 hu i j N Z m na) :=
  lgB L0 i j (mbP L0 hu N Z) (3 + m) na (Fin.castAdd m q)

variable {cc : ℕ} {Qc : Fin cc → PrimitiveCall (mgDim L0 hu i j N Z m na)}

section Exprs

/-- The cell-block slow-curve point at the end with logarithmic state tie `t`. -/
def mgSArgs (t : Fin 4) : Fin (N.factor.ordinaryCount + Z.S0.card) → TerminalExpression Qc :=
  fun c => Fin.addCases (fun l => .coordinate (mgX L0 hu i j N Z m na (mbAO L0 hu N Z l)))
    (fun s => .mul (.coordinate (mgX L0 hu i j N Z m na (mbAC L0 hu N Z (mbτ L0 hu N Z s))))
      (.affineExponential 0 (supp1 (mgT L0 hu i j N Z m na t) (slowBeta Z.S0 Z.T.D Z.T.Ws s)))) c

/-- The straightened-state tie at the end with logarithmic state tie `t`. -/
def mgStPsi (t : Fin 4) : TerminalExpression Qc :=
  .add (.coordinate (mgT L0 hu i j N Z m na t)) (.analytic _ (shiftOp Z.T) (mgSArgs L0 hu i j N Z m na t))

/-- The straightened slow amplitude at the left end. -/
def mgYsE (s : Fin Z.S0.card) : TerminalExpression Qc :=
  .mul (.coordinate (mgX L0 hu i j N Z m na (mbLC L0 hu N Z (mbτL L0 hu N Z s))))
    (.mul (.affineExponential 0
      (supp1 (mgT L0 hu i j N Z m na 0) ((l3aq (shortAtlas L0 hu) N (mbτL L0 hu N Z s) : ℚ) : ℝ) +
        supp1 (mgT L0 hu i j N Z m na 1) ((Z.L.I.β (mbτL L0 hu N Z s) : ℚ) : ℝ)))
      (.analytic _ (expShiftOp Z.T ((Z.L.I.β (mbτL L0 hu N Z s) : ℚ) : ℝ)) (mgSArgs L0 hu i j N Z m na 1)))

/-- The rescaled average argument. -/
def mgBArgs : Fin (N.factor.ordinaryCount + Z.S0.card) → TerminalExpression Qc :=
  fun c => Fin.addCases
    (fun l => .mul (.constant (2 / Z.T.δ))
      (.add (.coordinate (mgX L0 hu i j N Z m na (mbLO L0 hu N Z l))) (.constant (-(o0Real Z.T l)))))
    (fun s => .mul (.constant (1 / Z.T.r0)) (mgYsE L0 hu i j N Z m na s)) c

/-- The straightened-slope tie. -/
def mgPhatPsi : TerminalExpression Qc :=
  .mul (.coordinate (mgX L0 hu i j N Z m na (mbLA L0 hu N Z)))
    (.inv (.analytic _ (bOp Z.T) (mgBArgs L0 hu i j N Z m na)))

/-- The auxiliary ties. -/
def mgψ3 : Fin 3 → TerminalExpression Qc :=
  ![mgStPsi L0 hu i j N Z m na 1, mgStPsi L0 hu i j N Z m na 3, mgPhatPsi L0 hu i j N Z m na]

end Exprs

section Eval

variable (z : Space (mgDim L0 hu i j N Z m na))

/-- The real slow-curve point read from a system point. -/
def mgSPt (t : Fin 4) : Space (N.factor.ordinaryCount + Z.S0.card) :=
  Fin.append (fun l => z (mgX L0 hu i j N Z m na (mbAO L0 hu N Z l)))
    (fun s => z (mgX L0 hu i j N Z m na (mbAC L0 hu N Z (mbτ L0 hu N Z s))) *
      Real.exp (slowBeta Z.S0 Z.T.D Z.T.Ws s * z (mgT L0 hu i j N Z m na t)))

theorem mgSArgs_eval (t : Fin 4) :
    (fun c => (mgSArgs (Qc := Qc) L0 hu i j N Z m na t c).eval z) = mgSPt L0 hu i j N Z m na z t := by
  funext c
  refine Fin.addCases (fun l => ?_) (fun s => ?_) c
  · simp [mgSArgs, mgSPt, TerminalExpression.eval]
  · simp [mgSArgs, mgSPt, TerminalExpression.eval, supp1_sum]

theorem mgStPsi_eval (t : Fin 4) :
    (mgStPsi (Qc := Qc) L0 hu i j N Z m na t).eval z =
      z (mgT L0 hu i j N Z m na t) + (shiftOp Z.T).value (mgSPt L0 hu i j N Z m na z t) := by
  simp only [mgStPsi, TerminalExpression.eval]
  rw [mgSArgs_eval]

/-- The straightened slow amplitudes read from a system point. -/
def mgYs : Space Z.S0.card := fun s =>
  z (mgX L0 hu i j N Z m na (mbLC L0 hu N Z (mbτL L0 hu N Z s))) *
    (Real.exp (((l3aq (shortAtlas L0 hu) N (mbτL L0 hu N Z s) : ℚ) : ℝ) * z (mgT L0 hu i j N Z m na 0) +
      ((Z.L.I.β (mbτL L0 hu N Z s) : ℚ) : ℝ) * z (mgT L0 hu i j N Z m na 1)) *
    Real.exp (((Z.L.I.β (mbτL L0 hu N Z s) : ℚ) : ℝ) * (shiftOp Z.T).value (mgSPt L0 hu i j N Z m na z 1)))

theorem mgYsE_eval (s : Fin Z.S0.card) :
    (mgYsE (Qc := Qc) L0 hu i j N Z m na s).eval z = mgYs L0 hu i j N Z m na z s := by
  simp only [mgYsE, mgYs, TerminalExpression.eval, Pi.add_apply, add_mul,
    Finset.sum_add_distrib, supp1_sum, zero_add]
  rw [mgSArgs_eval]
  rfl

theorem mgBArgs_eval :
    (fun c => (mgBArgs (Qc := Qc) L0 hu i j N Z m na c).eval z) =
      bArg Z.T (fun l => z (mgX L0 hu i j N Z m na (mbLO L0 hu N Z l))) (mgYs L0 hu i j N Z m na z) := by
  funext c
  refine Fin.addCases (fun l => ?_) (fun s => ?_) c
  · simp only [mgBArgs, bArg, Fin.addCases_left, Fin.append_left, TerminalExpression.eval]
    ring
  · simp only [mgBArgs, bArg, Fin.addCases_right, Fin.append_right, TerminalExpression.eval,
      mgYsE_eval]
    ring

theorem mgPhatPsi_eval :
    (mgPhatPsi (Qc := Qc) L0 hu i j N Z m na).eval z =
      z (mgX L0 hu i j N Z m na (mbLA L0 hu N Z)) *
        ((bOp Z.T).value (bArg Z.T (fun l => z (mgX L0 hu i j N Z m na (mbLO L0 hu N Z l)))
          (mgYs L0 hu i j N Z m na z)))⁻¹ := by
  simp only [mgPhatPsi, TerminalExpression.eval]
  rw [mgBArgs_eval]

end Eval

end Hilbert16.TerminalAnnuli
