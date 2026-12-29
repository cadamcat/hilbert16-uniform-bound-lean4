import Hilbert16.CleanRoom.Calculus.DependentColumnJets
import Hilbert16.CleanRoom.Calculus.TrialRealColumn
import Hilbert16.CleanRoom.Calculus.PreparedExceptionalUniformModulus
/-! # Provisional marks of the free nodes

The contour construction reads the marks of a path only through its exceptional costs. On a ray with
real columns, the values of the free logarithms at the start are marks for which these costs are
paid uniformly, whatever the tunings of the capped nodes are.
Source: `02-flags.tex:289–336,409–493,793–835`.
-/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open Hilbert16.PackageProofs.PathEstimates (plog)
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k}

/-- The same path with other marks. -/
def FreePath.withMarks (P : FreePath F) (mark : Fin m → Option ℝ)
    (positive : ∀ i x, mark i = some x → 0 < x) : FreePath F :=
  { P with uncappedAnchor := mark, uncapped_positive := positive }

end Hilbert16.CleanRoom
