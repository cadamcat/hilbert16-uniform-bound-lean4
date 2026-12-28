import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Transport
import Hilbert16.Graphs.RegularGraphRecovery
import Hilbert16.Preparation.Isolation
import Hilbert16.Preparation.Statements
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum

/-!
# `regular_graph_recovery`

One declaration of `Hilbert16.Blueprint.Interfaces`, in its own module so that it can import the module that proves it.
-/

noncomputable section

namespace Hilbert16.Blueprint.Packages

/-- Isolation is preserved and recovered through a regular graph with all
original restrictions retained. The inverse is the original-coordinate
projection. Source: 11-counting.tex:669–702. -/
theorem regular_graph_recovery {n k : ℕ} (G : RegularGraph n k)
    (S : Set (Space n)) (x : Space n) (hx : x ∈ G.base) :
    IsIsolated ((fun y => Fin.append y (G.branch y)) '' (S ∩ G.base))
      (Fin.append x (G.branch x)) ↔ IsIsolated (S ∩ G.base) x := by apply @_root_.Hilbert16.Blueprint.Packages.regular_graph_recovery_proof <;> assumption
