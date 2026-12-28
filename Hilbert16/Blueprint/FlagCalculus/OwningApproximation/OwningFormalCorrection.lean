import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ImplicitFormal
import Hilbert16.Blueprint.PacketTests

/-!
# `OwningFormalCorrection`

One declaration of `Hilbert16.Blueprint.FlagCalculus.OwningApproximation`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/-- At one owning scale, formal coefficients are actual functions of the
remaining source inputs. The recursion uses their genuine pointwise ring.
The subsequent packet construction supplies their tail coefficient data.
Source: 04-calculus.tex:1033–1048. -/
structure OwningFormalCorrection (p q : ℕ) where
  seeds : PositiveImplicitSeeds 1
  factory : PositiveImplicitRecursionFactory.{0} seeds
  equation : PositiveImplicitEquation seeds (ComplexSpace p → ℂ) q
  solution : PositiveImplicitSolution equation factory.geometry factory.depth
