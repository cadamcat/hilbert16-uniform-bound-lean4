import Hilbert16.Blueprint.Matching.AbsoluteZeros
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.FramePolynomial.Pending.CanonicalFramePolyPath.Design.PreparedRouteScheduledTerminal
import Hilbert16.FramePolynomial.Pending.CanonicalFramePolyPath.Design.PreparedTerminalCalculusProof
import Hilbert16.FramePolynomial.Pending.CanonicalFramePolyPath.Design.RouteLedger
/-! # Terminal sequential resolution on the constructed library

The bounded clock has its own analytic alternative. On a divergent clock the exact elimination
and the packet calculus act on the prepared terminal start.
Source: `05-elimination.tex:1038–1135`, `11-counting.tex:704–936`. -/

set_option autoImplicit false

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.CleanRoom.Route

/-- **Terminal sequential resolution through the constructed library.** Each fixed generated zero
sequence gives the bounded analytic alternative, or a raw family on the constructed library whose
common scalar, by exact packet elimination, recovers a nonisolated original total zero.
Source: 05-elimination.tex:1053–1135; 11-counting.tex:704–936. -/
theorem terminal_sequential_resolution_of_transport (a n m : ℕ) (S : OpenSystem a n m)
    (E : TerminalSystem S) : TerminalSequentialResolution S :=
  terminal_sequential_resolution_of_route_ledger
    preparedTerminalExactElimination_proof preparedTerminalCalculus_proof a n m S E

#print axioms terminal_sequential_resolution_of_transport

end Hilbert16.FramePolynomial
