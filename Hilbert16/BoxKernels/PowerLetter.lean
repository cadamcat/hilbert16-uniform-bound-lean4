import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Subdivision.Templates.PhysicalClock
import Hilbert16.BoxKernels.LocalScaleFreeLetter
import Hilbert16.BoxKernels.PowerLetterGraph
/-!
# Equal-end clock-power terminal letter

The parameter block is the profile coefficients and the amplitude. The four
endpoint coordinates carry the two clocks and the two chart states. On
positive clocks the argument branch is the equal-end packing, and the letter
graph records that packing by exponential ties `exp u = t` rather than by a
logarithm. The presentation kernel is an ordinary equal-end kernel on a ball,
read on the concentric half-radius ball.
Source: 10-terminal.tex:180–195; 11-counting.tex:315–434.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.TerminalModels.Literal
open Hilbert16.MatchingSystems
open Set Metric Filter
open scoped Topology

variable {r : ℕ}

/-- Argument slots together with the output coordinate. -/
abbrev powerAux (r : ℕ) := (r + 4) + 1

/-- Coefficient coordinate in the chart block. -/
def powerChartCoeff {r : ℕ} (j : Fin r) : Fin (powerLetterDim r) :=
  Fin.castAdd 4 j.castSucc

/-- Amplitude coordinate in the chart block. -/
def powerChartAmplitude {r : ℕ} : Fin (powerLetterDim r) :=
  Fin.castAdd 4 (Fin.last r)

/-- Endpoint coordinate in the chart block. -/
def powerChartEndpoint {r : ℕ} (i : Fin 4) : Fin (powerLetterDim r) :=
  Fin.natAdd (r + 1) i

@[simp] theorem powerLetterCoeff_chart (x : Space (powerLetterDim r)) (j : Fin r) :
    powerLetterCoeff x j = x (powerChartCoeff j) := rfl

@[simp] theorem powerLetterAmplitude_chart (x : Space (powerLetterDim r)) :
    powerLetterAmplitude x = x powerChartAmplitude := rfl

@[simp] theorem powerLetterEndpoint_chart (x : Space (powerLetterDim r)) (i : Fin 4) :
    powerLetterEndpoint x i = x (powerChartEndpoint i) := rfl

/-- Difference of an auxiliary coordinate and a chart coordinate. -/
def powerDiffAt {r : ℕ} (z : Space (powerLetterDim r + powerAux r))
    (slot : Fin (powerAux r)) (source : Fin (powerLetterDim r)) : ℝ :=
  z (Fin.natAdd (powerLetterDim r) slot) - z (Fin.castAdd (powerAux r) source)

/-- Exponential tie of an auxiliary coordinate to a chart coordinate. -/
def powerExpAt {r : ℕ} (z : Space (powerLetterDim r + powerAux r))
    (slot : Fin (powerAux r)) (source : Fin (powerLetterDim r)) : ℝ :=
  Real.exp (z (Fin.natAdd (powerLetterDim r) slot)) - z (Fin.castAdd (powerAux r) source)

@[simp] theorem powerDiffAt_append (x : Space (powerLetterDim r)) (y : Space (powerAux r))
    (slot : Fin (powerAux r)) (source : Fin (powerLetterDim r)) :
    powerDiffAt (Fin.append x y) slot source = y slot - x source := by
  unfold powerDiffAt
  rw [Fin.append_right, Fin.append_left]

@[simp] theorem powerExpAt_append (x : Space (powerLetterDim r)) (y : Space (powerAux r))
    (slot : Fin (powerAux r)) (source : Fin (powerLetterDim r)) :
    powerExpAt (Fin.append x y) slot source = Real.exp (y slot) - x source := by
  unfold powerExpAt
  rw [Fin.append_right, Fin.append_left]

end Hilbert16.BoxKernels
