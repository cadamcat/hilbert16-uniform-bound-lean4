import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.PowerNozero.Bounds
import Hilbert16.BoxKernels.PowerNozero.ClockFlow
import Hilbert16.BoxKernels.PowerNozero.ShortPres
import Hilbert16.TerminalAnnuli.LogAtlas
/-!
# Power-clock passage argument sets of a nozero box

The packed arguments of power-clock passages with bounded increment and
ratio whose normalized profiles and start state keep the room of the factor.
Source: 10-terminal.tex:143-194.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Filter Metric
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable (N : TerminalBoxForm P ε)

/-- The ordinary-and-profile part of the factor center. -/
def boxOrdCenter : ComplexSpace (N.factor.ordinaryCount + N.profiles.count) :=
  fun i => N.factor.center (Fin.castAdd 1 i)

/-- The exponent ratios of the power clock. -/
def boxμ : Fin N.profiles.count → ℝ := fun j => (N.profiles.clockPower j : ℝ) / N.clockPower

/-- Packed passage arguments with bounded increment and ratio whose profiles and
start state keep the factor room. -/
def clockSet (inc0 Λ : ℝ) : Set (Space (1 + 1 + N.profiles.count + N.factor.ordinaryCount + 1)) :=
  {y | |cpInc (blk1 _ 1 y)| ≤ inc0 ∧ cpRatio (blk1 _ 1 y) ∈ Icc (Real.exp (-Λ)) (Real.exp Λ) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ‖complexify (Fin.append (cpOrd (blk1 _ 1 y))
      (clockProfiles (boxμ N) (cpRatio (blk1 _ 1 y)) s (cpStart (blk1 _ 1 y)))) -
        boxOrdCenter N‖ ≤ N.factor.radius) ∧
    ‖((blk2 _ 1 y 0 : ℝ) : ℂ) - N.factor.center (Fin.last _)‖ ≤ N.factor.radius}

end Hilbert16.BoxKernels
