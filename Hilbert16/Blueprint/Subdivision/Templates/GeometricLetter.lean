import Hilbert16.Blueprint.Subdivision.LiteralCharts

/-!
# `GeometricLetter`

One declaration of `Hilbert16.Blueprint.Subdivision.Templates`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

inductive GeometricLetter (pieces : ℕ) where
  | interior (piece : Fin pieces) (forwardClock : Bool)
  | connector (horizontalClock : Bool) (forwardClock : Bool)
  deriving DecidableEq, Fintype
