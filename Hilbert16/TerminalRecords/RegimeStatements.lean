import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.Matching.JetLifts.BoundedTerminalJetCorner
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
/-!
# Finite kernel regimes: dichotomy statements

A fixed finite terminal system on a generated total-zero sequence either
retains one common bounded old-jet corner or compiles to a divergent finite
regular graph with exact retained residual formulas. The helpers below split
that dichotomy into per-kernel reductions, a finite diagonal combination, a
classical bounded-or-divergent alternative, simultaneous kernel graphs, and
the two assemblies. Sources: `11-counting.tex:704-836`;
`10-terminal.tex:846-1134`.
-/

noncomputable section

namespace Hilbert16.TerminalRecords

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

/-- At total zeros, every used primitive call receives arguments in its
independent kernel domain, through the retained terminal identities. -/
def KernelArgumentRegularStatement : Prop :=
  ∀ {a n m extra : ℕ} {S : OpenSystem a n m} (E : TerminalSystem S)
    (G : OpenSystem.Generated S extra)
    (sequence : ℕ → Space (a + n + extra)),
    (∀ q, sequence q ∈ G.zeros) →
    ∀ (j : Fin E.callCount), j ∈ E.usedCalls →
      ∀ q, (E.call j).arguments (S.original extra (sequence q)) ∈
        (E.call j).primitive.kernel.domain

end Hilbert16.TerminalRecords
