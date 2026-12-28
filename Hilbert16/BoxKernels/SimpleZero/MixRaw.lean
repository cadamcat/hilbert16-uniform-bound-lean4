import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.MixLetter
import Hilbert16.BoxKernels.SimpleZero.MixedPath
/-!
# Damped mixed letters: raw kernel arguments in logarithmic clocks

The kernel arguments of a damped mixed letter as a function of the field
block and the logarithmic clocks and states at the input and output
endpoints. At a letter base point they are the letter's kernel arguments.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε}

/-- The factor argument from a logarithmic clock. -/
def zArgLg (N : TerminalBoxForm P ε) (C : Space N.profiles.count)
    (O : Space N.factor.ordinaryCount) (lg z : ℝ) :
    Space (N.factor.ordinaryCount + N.profiles.count + 1) :=
  mkArg O (fun j => C j * Real.exp ((N.profiles.clockPower j : ℝ) * lg)) z

theorem zArgAt_eq_lg (C : Space N.profiles.count) (O : Space N.factor.ordinaryCount) (τ z : ℝ) :
    zArgAt N C O τ z = zArgLg N C O (Real.log τ) z := rfl

/-- The clock reading from a logarithmic clock. -/
def thetaLg (Fm : SimpleZeroForm N) (lg : ℝ)
    (w : Space (N.factor.ordinaryCount + N.profiles.count + 1)) : ℝ :=
  lg + Fm.pot w / Fm.bbar w

/-- The profiles from a logarithmic clock. -/
def yLg (Fm : SimpleZeroForm N) (C : Space N.profiles.count) (lg : ℝ)
    (w : Space (N.factor.ordinaryCount + N.profiles.count + 1)) : Space N.profiles.count :=
  fun j => C j * Real.exp ((N.profiles.clockPower j : ℝ) * lg) *
    Real.exp ((N.profiles.clockPower j : ℝ) * (Fm.pot w / Fm.bbar w))

namespace MixData

variable {Fm : SimpleZeroForm N} (G : MixData Fm)

/-- Raw kernel arguments from the field block and the logarithmic clocks and
states at the input and output endpoints. -/
def kargRaw (B : ℝ) (C : Space N.profiles.count) (O : Space N.factor.ordinaryCount)
    (lgI zI lgO zO : ℝ) : Space (1 + (1 + (N.profiles.count + (N.profiles.count +
      (1 + N.factor.ordinaryCount))))) :=
  zeroMixedPoint N G.κ
    (G.κ * (thetaLg Fm lgO (zArgLg N C O lgO zO) - thetaLg Fm lgI (zArgLg N C O lgI zI)))
    (B * G.s0 * Fm.bbar (zArgLg N C O lgI zI) *
      (G.κ * (thetaLg Fm lgO (zArgLg N C O lgO zO) - thetaLg Fm lgI (zArgLg N C O lgI zI))))
    (yLg Fm C lgI (zArgLg N C O lgI zI)) (yLg Fm C lgO (zArgLg N C O lgO zO))
    (Fm.lin (zArgLg N C O lgI zI)) O

variable (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)

/-- Input and output chart states. -/
def stateIn (x : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)) : ℝ :=
  if G.fwd then rdStateL L0 _ _ i x else rdStateR L0 _ _ j x
def stateOut (x : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)) : ℝ :=
  if G.fwd then rdStateR L0 _ _ j x else rdStateL L0 _ _ i x

theorem argIn_eq (x : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)) :
    G.argIn L0 i j x = zArgLg N (rdC L0 _ _ x) (rdO L0 _ _ x) (Real.log (G.tauIn L0 i j x))
      (G.stateIn L0 i j x) := by
  unfold argIn tauIn stateIn mixArgL mixArgR
  cases G.fwd <;> rfl

theorem argOut_eq (x : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)) :
    G.argOut L0 i j x = zArgLg N (rdC L0 _ _ x) (rdO L0 _ _ x) (Real.log (G.tauOut L0 i j x))
      (G.stateOut L0 i j x) := by
  unfold argOut tauOut stateOut mixArgL mixArgR
  cases G.fwd <;> rfl

theorem kargs_eq_raw (x : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)) :
    G.kargs L0 i j x = G.kargRaw (rdB L0 _ _ x) (rdC L0 _ _ x) (rdO L0 _ _ x)
      (Real.log (G.tauIn L0 i j x)) (G.stateIn L0 i j x)
      (Real.log (G.tauOut L0 i j x)) (G.stateOut L0 i j x) := by
  unfold kargs kargRaw lenOf
  rw [G.argIn_eq L0 i j, G.argOut_eq L0 i j]
  rfl

theorem output_eq_raw (x : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)) :
    G.output L0 i j x = Fm.lin (zArgLg N (rdC L0 _ _ x) (rdO L0 _ _ x)
      (Real.log (G.tauOut L0 i j x)) (G.stateOut L0 i j x)) := by
  unfold output
  rw [G.argOut_eq L0 i j]

end MixData

end Hilbert16.BoxKernels
