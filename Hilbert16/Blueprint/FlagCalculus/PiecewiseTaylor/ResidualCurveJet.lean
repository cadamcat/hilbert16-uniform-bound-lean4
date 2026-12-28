import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.Controls

/-!
# `residualCurveJet`

One declaration of `Hilbert16.Blueprint.FlagCalculus.PiecewiseTaylor`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

def residualCurveJet {q : ℕ} (a : ℕ) (f : ℝ → ComplexSpace q) : ℝ → ComplexSpace q :=
  ((fun g : ℝ → ComplexSpace q => deriv g)^[a]) f
