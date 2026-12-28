import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.PowerNozero.ClockFlow
import Hilbert16.PowerAnnuli.Large.ProdStep
import Hilbert16.PowerAnnuli.Short.StepFlow
/-!
# Product-step trims as maps of the logarithmic state

For fixed product, step length, profile constants and ordinary block, the
product-step trim from the logarithmic state `v` has parameters
`(π e^{e v}, ℓ, χ ⊙ e^{β v}, O)`, and the trim map is `v + total`.
Source: 10-terminal.tex:519-530, 764-844.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Hilbert16.Blueprint
open Hilbert16.BoxKernels (ClockPar clockPar)

variable {r k : ℕ}

namespace StepData

variable (S : StepData r k)

/-- The product-step trim parameters at the logarithmic state `v`. -/
def ptrimPar (π ℓ : ℝ) (χ : Space r) (O : Space k) (v : ℝ) : ClockPar r k :=
  clockPar (π * Real.exp (S.e * v)) ℓ (fun j => χ j * Real.exp (S.β j * v)) O

/-- The product-step trim map of the logarithmic state. -/
def ptrimMap (n : ℕ) (π ℓ : ℝ) (χ : Space r) (O : Space k) (v : ℝ) : ℝ :=
  v + S.ptotal n (S.ptrimPar π ℓ χ O v)

end StepData

end Hilbert16.PowerAnnuli
