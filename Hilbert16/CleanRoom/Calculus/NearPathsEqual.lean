import Mathlib.Analysis.Complex.Schwarz
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Dynamics
import Hilbert16.CleanRoom.Calculus.EntireFreePath
/-! # Explicit free paths which stay extremely near are equal

The free nodes are compared from the last one. The last logarithm is the exponential. A node below a dependent
node is a tower in one later node, which the signature fixes, and one amplitude, which is read at the end of the
real ray. A free gap has an amplitude and at most one cap. The cap changes the gap by half the square of the
uncapped gap over the cap, so the scale of the cap is read at a distance smaller than its inverse, and the scales
at different free nodes have different growth.
Source: `02-flags.tex:288–336`; `04-calculus.tex:223–241`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k}

/-! ## A gap with a cap on the reals -/

/-- A free gap with amplitude `x` and the inverse `σ` of its cap, where no cap is the inverse zero.
Source: `02-flags.tex:305–322`. -/
def gapValue (x σ : ℝ) : ℝ := if σ = 0 then x else (1 - Real.exp (-(x * σ))) / σ

/-- The inverse of a cap at a later free node, in the real logarithms of the free nodes. -/
def capInverse (a : Fin k → ℝ → ℝ) : Option (Fin k × ℝ) → ℝ → ℝ
  | none, _ => 0
  | some e, u => Real.exp (-(a e.1 u)) / e.2

/-! ## The rules of the free nodes with their amplitudes -/

/-- A free gap with its amplitude and its cap at every complex time. Source: `02-flags.tex:288–336`. -/
def gapTerm (log : ℂ → Fin k → ℂ) (c : ℝ) : Option (Fin k × ℝ) → ℂ → ℂ
  | none, z => (c : ℂ) * Complex.exp z
  | some e, z => (e.2 : ℂ) * Complex.exp (log z e.1) *
      (1 - Complex.exp (-((c : ℂ) * Complex.exp z / ((e.2 : ℂ) * Complex.exp (log z e.1)))))

/-! ## The paths -/

end Hilbert16.CleanRoom
