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
import Hilbert16.TerminalAnnuli.LGAvoid
import Hilbert16.TerminalAnnuli.LGGraph
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogLayerField
import Hilbert16.TerminalAnnuli.LogLayerSpec
import Hilbert16.TerminalAnnuli.MxBIdx
import Hilbert16.TerminalAnnuli.MxBOp
import Hilbert16.TerminalAnnuli.ShortSys
/-!
# Straightened short letters: tie expressions

The system of a straightened short letter has three auxiliary ties: the
straightened states at both ends (logarithmic state plus the straightening
shift, one bounded operation of the cell-block slow curve) and the
straightened slope (amplitude over the orbit average of the un-straightened
point, one bounded operation of the rescaled ordinary block and straightened
slow amplitudes). The passage bundle reads the logarithmic clocks, the left
straightened state and the slope; the output tie is the straightened
displacement minus the slope drift and the substituted passage.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Metric

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : LiteralChartPresentation P) {P' : ScalarIdentityPiece A}
  (hu : LitWitness L0 P')
variable (i j : Fin L0.count)
variable {ε : ℝ} (N : AnnulusData P' ε) (Z : L3CellData (shortAtlas L0 hu) N)

/-- The system dimension. -/
abbrev mbDim : ℕ := lgDim L0 i j (mbP L0 hu N Z) 3 0

/-- No primitive calls. -/
def mbQ : Fin 0 → PrimitiveCall (mbDim L0 hu i j N Z) := Fin.elim0

local notation "Q" => mbQ L0 hu i j N Z

/-- Positions of the system. -/
abbrev mbT (t : Fin 4) : Fin (mbDim L0 hu i j N Z) := lgTieI L0 i j (mbP L0 hu N Z) 3 0 t
abbrev mbX (s : Fin (mbP L0 hu N Z)) : Fin (mbDim L0 hu i j N Z) := lgP L0 i j (mbP L0 hu N Z) 3 0 s
abbrev mbB (q : Fin 3) : Fin (mbDim L0 hu i j N Z) := lgB L0 i j (mbP L0 hu N Z) 3 0 q
abbrev mbO : Fin (mbDim L0 hu i j N Z) := lgS2 L0 i j (mbP L0 hu N Z) 3 0 0

/-- The slow profile of a slow index. -/
abbrev mbτ (s : Fin Z.S0.card) : Fin N.profiles.count := (Z.S0.orderIsoOfFin rfl s).1

/-- The layer slow profile of a slow index. -/
abbrev mbτL (s : Fin Z.S0.card) : Fin N.profiles.count := Z.L.I.τ (.inr (.inr s))

section Exprs

/-- The cell-block slow-curve point at the end with logarithmic state tie `t`. -/
def mbSArgs (t : Fin 4) : Fin (N.factor.ordinaryCount + Z.S0.card) → TerminalExpression Q :=
  fun c => Fin.addCases (fun l => .coordinate (mbX L0 hu i j N Z (mbAO L0 hu N Z l)))
    (fun s => .mul (.coordinate (mbX L0 hu i j N Z (mbAC L0 hu N Z (mbτ L0 hu N Z s))))
      (.affineExponential 0 (supp1 (mbT L0 hu i j N Z t) (slowBeta Z.S0 Z.T.D Z.T.Ws s)))) c

/-- The straightened-state tie at the end with logarithmic state tie `t`. -/
def mbStPsi (t : Fin 4) : TerminalExpression Q :=
  .add (.coordinate (mbT L0 hu i j N Z t)) (.analytic _ (shiftOp Z.T) (mbSArgs L0 hu i j N Z t))

/-- The straightened slow amplitude at the left end. -/
def mbYsE (s : Fin Z.S0.card) : TerminalExpression Q :=
  .mul (.coordinate (mbX L0 hu i j N Z (mbLC L0 hu N Z (mbτL L0 hu N Z s))))
    (.mul (.affineExponential 0
      (supp1 (mbT L0 hu i j N Z 0) ((l3aq (shortAtlas L0 hu) N (mbτL L0 hu N Z s) : ℚ) : ℝ) +
        supp1 (mbT L0 hu i j N Z 1) ((Z.L.I.β (mbτL L0 hu N Z s) : ℚ) : ℝ)))
      (.analytic _ (expShiftOp Z.T ((Z.L.I.β (mbτL L0 hu N Z s) : ℚ) : ℝ)) (mbSArgs L0 hu i j N Z 1)))

/-- The rescaled average argument. -/
def mbBArgs : Fin (N.factor.ordinaryCount + Z.S0.card) → TerminalExpression Q :=
  fun c => Fin.addCases
    (fun l => .mul (.constant (2 / Z.T.δ))
      (.add (.coordinate (mbX L0 hu i j N Z (mbLO L0 hu N Z l))) (.constant (-(o0Real Z.T l)))))
    (fun s => .mul (.constant (1 / Z.T.r0)) (mbYsE L0 hu i j N Z s)) c

/-- The straightened-slope tie. -/
def mbPhatPsi : TerminalExpression Q :=
  .mul (.coordinate (mbX L0 hu i j N Z (mbLA L0 hu N Z)))
    (.inv (.analytic _ (bOp Z.T) (mbBArgs L0 hu i j N Z)))

/-- The auxiliary ties. -/
def mbψB : Fin 3 → TerminalExpression Q :=
  ![mbStPsi L0 hu i j N Z 1, mbStPsi L0 hu i j N Z 3, mbPhatPsi L0 hu i j N Z]

end Exprs

section Eval

variable (z : Space (mbDim L0 hu i j N Z))

/-- The real slow-curve point read from a system point. -/
def mbSPt (t : Fin 4) : Space (N.factor.ordinaryCount + Z.S0.card) :=
  Fin.append (fun l => z (mbX L0 hu i j N Z (mbAO L0 hu N Z l)))
    (fun s => z (mbX L0 hu i j N Z (mbAC L0 hu N Z (mbτ L0 hu N Z s))) *
      Real.exp (slowBeta Z.S0 Z.T.D Z.T.Ws s * z (mbT L0 hu i j N Z t)))

theorem mbSArgs_eval (t : Fin 4) :
    (fun c => (mbSArgs L0 hu i j N Z t c).eval z) = mbSPt L0 hu i j N Z z t := by
  funext c
  refine Fin.addCases (fun l => ?_) (fun s => ?_) c
  · simp [mbSArgs, mbSPt, TerminalExpression.eval]
  · simp [mbSArgs, mbSPt, TerminalExpression.eval, supp1_sum]

theorem mbStPsi_eval (t : Fin 4) :
    (mbStPsi L0 hu i j N Z t).eval z =
      z (mbT L0 hu i j N Z t) + (shiftOp Z.T).value (mbSPt L0 hu i j N Z z t) := by
  simp only [mbStPsi, TerminalExpression.eval]
  rw [mbSArgs_eval]

/-- The straightened slow amplitudes read from a system point. -/
def mbYs : Space Z.S0.card := fun s =>
  z (mbX L0 hu i j N Z (mbLC L0 hu N Z (mbτL L0 hu N Z s))) *
    (Real.exp (((l3aq (shortAtlas L0 hu) N (mbτL L0 hu N Z s) : ℚ) : ℝ) * z (mbT L0 hu i j N Z 0) +
      ((Z.L.I.β (mbτL L0 hu N Z s) : ℚ) : ℝ) * z (mbT L0 hu i j N Z 1)) *
    Real.exp (((Z.L.I.β (mbτL L0 hu N Z s) : ℚ) : ℝ) * (shiftOp Z.T).value (mbSPt L0 hu i j N Z z 1)))

theorem mbYsE_eval (s : Fin Z.S0.card) :
    (mbYsE L0 hu i j N Z s).eval z = mbYs L0 hu i j N Z z s := by
  simp only [mbYsE, mbYs, TerminalExpression.eval, Pi.add_apply, add_mul,
    Finset.sum_add_distrib, supp1_sum, zero_add]
  rw [mbSArgs_eval]
  rfl

theorem mbBArgs_eval :
    (fun c => (mbBArgs L0 hu i j N Z c).eval z) =
      bArg Z.T (fun l => z (mbX L0 hu i j N Z (mbLO L0 hu N Z l))) (mbYs L0 hu i j N Z z) := by
  funext c
  refine Fin.addCases (fun l => ?_) (fun s => ?_) c
  · simp only [mbBArgs, bArg, Fin.addCases_left, Fin.append_left, TerminalExpression.eval]
    ring
  · simp only [mbBArgs, bArg, Fin.addCases_right, Fin.append_right, TerminalExpression.eval,
      mbYsE_eval]
    ring

theorem mbPhatPsi_eval :
    (mbPhatPsi L0 hu i j N Z).eval z =
      z (mbX L0 hu i j N Z (mbLA L0 hu N Z)) *
        ((bOp Z.T).value (bArg Z.T (fun l => z (mbX L0 hu i j N Z (mbLO L0 hu N Z l)))
          (mbYs L0 hu i j N Z z)))⁻¹ := by
  simp only [mbPhatPsi, TerminalExpression.eval]
  rw [mbBArgs_eval]

end Eval

end Hilbert16.TerminalAnnuli
