import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Taylor
import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.PackageProofs.ChronologicalReplayDomains.RegularReplay.Blocks
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth

/-!
# `FloorNegligible`

One declaration of `Hilbert16.Blueprint.Elimination.DeferredFloor`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

/-- Negligibility relative to every fixed positive floor power. -/
def FloorNegligible {E : Type} [NormedAddCommGroup E]
    (δ : NumericalWidth) (v : ℕ → E) : Prop :=
  ∀ N : ℕ, ∀ᶠ q in atTop, ‖v q‖ ≤ δ.value q ^ N
