import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.DampedMixed.Kernel
import Hilbert16.BoxKernels.DampedMixed.Margins
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.BoxKernels.PowerNozero.ShortSys
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.MixLetter
import Hilbert16.BoxKernels.SimpleZero.MixRaw
import Hilbert16.BoxKernels.SimpleZero.MixedPath
import Hilbert16.BoxKernels.SimpleZero.MixedSpec
import Hilbert16.BoxKernels.SimpleZero.Ops
import Hilbert16.BoxKernels.Ties.TieGraph
import Hilbert16.TerminalAnnuli.ArgsBundle
import Hilbert16.TerminalAnnuli.MixedLayout
/-!
# Damped mixed letters of a linearized zero-exponent box: letter systems

The system ties both clocks logarithmically and both states plainly. The
kernel arguments and the output are explicit expressions: field coordinates
times affine exponentials of the logarithmic clocks, and the bounded analytic
operations `H / b̄`, `exp(r_j H / b̄)`, `b̄` and `ψ` on the two endpoint balls.
The kernel row calls the damped mixed library kernel once. The admitted set
is cut out by the ball margins of both endpoint arguments, the admitted
kernel arguments by the room margins.
Source: 10-terminal.tex:220–252; 11-counting.tex:315–434.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Filter Metric
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε}

variable (N) in
/-- The kernel argument count of a damped mixed letter. -/
abbrev mxNA : ℕ := 1 + (1 + (N.profiles.count + (N.profiles.count + (1 + N.factor.ordinaryCount))))

namespace MixData

variable {Fm : SimpleZeroForm N} (G : MixData Fm)
variable (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)

local notation "DM" => tgDim L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (mxNA N)

/-- Kernel argument positions in the system. -/
def mxArgIdx (q : Fin (mxNA N)) : Fin DM :=
  tgS2 L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (mxNA N) (Fin.castAdd 1 q)

/-- The library call of a damped mixed letter. -/
def mxQ (lib : RetestablePrimitiveLibrary (.mixed (simpleZeroSpec Fm G.κ G.ω0 G.hω0)
    (G.M.certificate rfl))) : Fin 1 → PrimitiveCall DM :=
  fun _ => ⟨mxNA N, G.M.admitted rfl lib,
    ⟨mxArgIdx L0 i j, fun q q' h => by simpa [mxArgIdx, tgS2, Fin.ext_iff] using h⟩⟩

variable (lib : RetestablePrimitiveLibrary (.mixed (simpleZeroSpec Fm G.κ G.ω0 G.hω0)
    (G.M.certificate rfl)))

local notation "Q" => mxQ G L0 i j lib

abbrev mxT (t : Fin 4) : Fin DM :=
  tgTieI L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (mxNA N) t
abbrev mxP (s : Fin (lpDim L0 N.profiles.count N.factor.ordinaryCount)) : Fin DM :=
  tgP L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (mxNA N) s

/-- Tie positions of the logarithmic clock and state of an end (`true` = left). -/
def endT (e : Bool) : Fin 4 := if e then 0 else 2
def endZ (e : Bool) : Fin 4 := if e then 1 else 3

/-- The ball of an end. -/
def endC (e : Bool) : Space (N.factor.ordinaryCount + N.profiles.count + 1) :=
  if e then G.cL else G.cR
def endρ (e : Bool) : ℝ := if e then G.ρL else G.ρR

theorem endρ_pos (e : Bool) : 0 < G.endρ e := by
  unfold endρ; cases e
  · exact G.ρR_pos
  · exact G.ρL_pos

theorem endBall (e : Bool) : ball (G.endC e) (2 * G.endρ e) ⊆ Fm.dom := by
  unfold endC endρ; cases e
  · exact G.ballR
  · exact G.ballL

theorem ratio_dom : AnalyticOnNhd ℝ (fun w => Fm.pot w / Fm.bbar w) Fm.dom := fun w hw =>
  (Fm.pot_analytic w hw).div (Fm.bbar_analytic w hw) (Fm.bbar_ne w hw)

/-- The operations of an end. -/
def opT (e : Bool) : BoundedAnalyticOperation (N.factor.ordinaryCount + N.profiles.count + 1) :=
  opOn _ (ratio_dom (Fm := Fm)) (G.endC e) (G.endρ e) (G.endρ_pos e) (G.endBall e)
def opE (e : Bool) (jj : Fin N.profiles.count) :
    BoundedAnalyticOperation (N.factor.ordinaryCount + N.profiles.count + 1) :=
  opOn (fun w => Real.exp ((N.profiles.clockPower jj : ℝ) * (Fm.pot w / Fm.bbar w)))
    (fun w hw => analyticAt_rexp.comp (analyticAt_const.mul (ratio_dom w hw)))
    (G.endC e) (G.endρ e) (G.endρ_pos e) (G.endBall e)
def opB (e : Bool) : BoundedAnalyticOperation (N.factor.ordinaryCount + N.profiles.count + 1) :=
  opOn Fm.bbar Fm.bbar_analytic (G.endC e) (G.endρ e) (G.endρ_pos e) (G.endBall e)
def opV (e : Bool) : BoundedAnalyticOperation (N.factor.ordinaryCount + N.profiles.count + 1) :=
  opOn Fm.lin Fm.lin_analytic (G.endC e) (G.endρ e) (G.endρ_pos e) (G.endBall e)

/-- The factor argument expressions of an end. -/
def argE (e : Bool) : Fin (N.factor.ordinaryCount + N.profiles.count + 1) → TerminalExpression Q :=
  Fin.append (Fin.append
    (fun l => .coordinate (mxP L0 i j (lpIdxO L0 _ _ l)))
    (fun jj => .mul (.coordinate (mxP L0 i j (lpIdxC L0 _ _ jj)))
      (.affineExponential 0 (supp1 (mxT L0 i j (endT e)) (N.profiles.clockPower jj : ℝ)))))
    (fun _ : Fin 1 => .coordinate (mxT L0 i j (endZ e)))

theorem argE_eval (e : Bool) (z : Space DM) :
    (fun l => (argE G L0 i j lib e l).eval z) =
      zArgLg N (fun jj => z (mxP L0 i j (lpIdxC L0 _ _ jj)))
        (fun l => z (mxP L0 i j (lpIdxO L0 _ _ l))) (z (mxT L0 i j (endT e)))
        (z (mxT L0 i j (endZ e))) := by
  funext idx
  refine Fin.addCases (fun m => ?_) (fun m => ?_) idx
  · refine Fin.addCases (fun l => ?_) (fun jj => ?_) m
    · simp only [argE, zArgLg, mkArg, Fin.append_left, TerminalExpression.eval]
    · simp only [argE, zArgLg, mkArg, Fin.append_left, Fin.append_right, TerminalExpression.eval,
        supp1_sum, zero_add]
  · simp only [argE, zArgLg, mkArg, Fin.append_right, TerminalExpression.eval]

theorem argE_reg (e : Bool) (z : Space DM) (l) : (argE G L0 i j lib e l).RegularAt z := by
  refine Fin.addCases (fun m => ?_) (fun m => ?_) l
  · refine Fin.addCases (fun l => ?_) (fun jj => ?_) m
    · simp only [argE, Fin.append_left]; trivial
    · simp only [argE, Fin.append_left, Fin.append_right]; exact ⟨trivial, trivial⟩
  · simp only [argE, Fin.append_right]; trivial

/-- The clock of an end. -/
def thetaE (e : Bool) : TerminalExpression Q :=
  .add (.coordinate (mxT L0 i j (endT e))) (.analytic _ (G.opT e) (argE G L0 i j lib e))

/-- The profile `j` of an end. -/
def yE (e : Bool) (jj : Fin N.profiles.count) : TerminalExpression Q :=
  .mul (.mul (.coordinate (mxP L0 i j (lpIdxC L0 _ _ jj)))
    (.affineExponential 0 (supp1 (mxT L0 i j (endT e)) (N.profiles.clockPower jj : ℝ))))
    (.analytic _ (G.opE e jj) (argE G L0 i j lib e))

/-- The clock length. -/
def lenE : TerminalExpression Q :=
  .mul (.constant G.κ) (.add (thetaE G L0 i j lib (!G.fwd))
    (.mul (.constant (-1)) (thetaE G L0 i j lib G.fwd)))

/-- The kernel argument expressions. -/
def kargE : Fin (mxNA N) → TerminalExpression Q :=
  Fin.append (fun _ : Fin 1 => lenE G L0 i j lib)
    (Fin.append (fun _ : Fin 1 => .mul (.mul (.mul (.coordinate (mxP L0 i j (lpIdxB L0 _ _)))
        (.constant G.s0)) (.analytic _ (G.opB G.fwd) (argE G L0 i j lib G.fwd))) (lenE G L0 i j lib))
      (Fin.append (fun jj => if G.κ * (N.profiles.clockPower jj : ℝ) < 0 then
          yE G L0 i j lib G.fwd jj else .constant 0)
        (Fin.append (fun jj => if G.κ * (N.profiles.clockPower jj : ℝ) < 0 then .constant 0 else
            yE G L0 i j lib (!G.fwd) jj)
          (Fin.append (fun _ : Fin 1 => .analytic _ (G.opV G.fwd) (argE G L0 i j lib G.fwd))
            (fun l => .coordinate (mxP L0 i j (lpIdxO L0 _ _ l)))))))

/-- The output expression. -/
def outE : TerminalExpression Q := .analytic _ (G.opV (!G.fwd)) (argE G L0 i j lib (!G.fwd))

theorem thetaE_eval (e : Bool) (z : Space DM) :
    (thetaE G L0 i j lib e).eval z = thetaLg Fm (z (mxT L0 i j (endT e)))
      (zArgLg N (fun jj => z (mxP L0 i j (lpIdxC L0 _ _ jj)))
        (fun l => z (mxP L0 i j (lpIdxO L0 _ _ l))) (z (mxT L0 i j (endT e)))
        (z (mxT L0 i j (endZ e)))) := by
  simp only [thetaE, TerminalExpression.eval, thetaLg]
  rw [argE_eval]
  rfl

theorem yE_eval (e : Bool) (jj : Fin N.profiles.count) (z : Space DM) :
    (yE G L0 i j lib e jj).eval z = yLg Fm (fun jj => z (mxP L0 i j (lpIdxC L0 _ _ jj)))
      (z (mxT L0 i j (endT e)))
      (zArgLg N (fun jj => z (mxP L0 i j (lpIdxC L0 _ _ jj)))
        (fun l => z (mxP L0 i j (lpIdxO L0 _ _ l))) (z (mxT L0 i j (endT e)))
        (z (mxT L0 i j (endZ e)))) jj := by
  simp only [yE, TerminalExpression.eval, yLg, supp1_sum, zero_add]
  rw [argE_eval]
  rfl

theorem kargE_eval (z : Space DM) :
    (fun q => (kargE G L0 i j lib q).eval z) =
      G.kargRaw (z (mxP L0 i j (lpIdxB L0 _ _))) (fun jj => z (mxP L0 i j (lpIdxC L0 _ _ jj)))
        (fun l => z (mxP L0 i j (lpIdxO L0 _ _ l)))
        (z (mxT L0 i j (endT G.fwd))) (z (mxT L0 i j (endZ G.fwd)))
        (z (mxT L0 i j (endT (!G.fwd)))) (z (mxT L0 i j (endZ (!G.fwd)))) := by
  have hsymm : ∀ v : MixedArguments N.profiles.count N.profiles.count N.factor.ordinaryCount,
      (mixedEquiv N.profiles.count N.profiles.count N.factor.ordinaryCount).symm v =
      Fin.append (fun _ : Fin 1 => v.1) (Fin.append (fun _ : Fin 1 => v.2.1)
        (Fin.append v.2.2.1 (Fin.append v.2.2.2.1
          (Fin.append (fun _ : Fin 1 => v.2.2.2.2.1) v.2.2.2.2.2)))) := fun v => rfl
  have hlen : (lenE G L0 i j lib).eval z = G.κ *
      (thetaLg Fm (z (mxT L0 i j (endT (!G.fwd))))
        (zArgLg N (fun jj => z (mxP L0 i j (lpIdxC L0 _ _ jj)))
          (fun l => z (mxP L0 i j (lpIdxO L0 _ _ l))) (z (mxT L0 i j (endT (!G.fwd))))
          (z (mxT L0 i j (endZ (!G.fwd))))) -
       thetaLg Fm (z (mxT L0 i j (endT G.fwd)))
        (zArgLg N (fun jj => z (mxP L0 i j (lpIdxC L0 _ _ jj)))
          (fun l => z (mxP L0 i j (lpIdxO L0 _ _ l))) (z (mxT L0 i j (endT G.fwd)))
          (z (mxT L0 i j (endZ G.fwd))))) := by
    simp only [lenE, TerminalExpression.eval]
    rw [thetaE_eval, thetaE_eval]
    ring
  rw [kargRaw, zeroMixedPoint, hsymm]
  funext q
  refine Fin.addCases (fun m => ?_) (fun m => ?_) q
  · simp only [kargE, Fin.append_left]
    exact hlen
  · refine Fin.addCases (fun m => ?_) (fun m => ?_) m
    · simp only [kargE, Fin.append_left, Fin.append_right, TerminalExpression.eval]
      rw [hlen, argE_eval]
      rfl
    · refine Fin.addCases (fun jj => ?_) (fun m => ?_) m
      · simp only [kargE, Fin.append_left, Fin.append_right, leftAmpK]
        split_ifs
        · exact yE_eval G L0 i j lib _ jj z
        · rfl
      · refine Fin.addCases (fun jj => ?_) (fun m => ?_) m
        · simp only [kargE, Fin.append_left, Fin.append_right, rightAmpK]
          split_ifs
          · rfl
          · exact yE_eval G L0 i j lib _ jj z
        · refine Fin.addCases (fun m => ?_) (fun l => ?_) m
          · simp only [kargE, Fin.append_left, Fin.append_right, TerminalExpression.eval]
            rw [argE_eval]
            rfl
          · simp only [kargE, Fin.append_right, TerminalExpression.eval]

theorem outE_eval (z : Space DM) :
    (outE G L0 i j lib).eval z = Fm.lin (zArgLg N (fun jj => z (mxP L0 i j (lpIdxC L0 _ _ jj)))
      (fun l => z (mxP L0 i j (lpIdxO L0 _ _ l))) (z (mxT L0 i j (endT (!G.fwd))))
      (z (mxT L0 i j (endZ (!G.fwd))))) := by
  simp only [outE, TerminalExpression.eval]
  rw [argE_eval]
  rfl

end MixData

end Hilbert16.BoxKernels
