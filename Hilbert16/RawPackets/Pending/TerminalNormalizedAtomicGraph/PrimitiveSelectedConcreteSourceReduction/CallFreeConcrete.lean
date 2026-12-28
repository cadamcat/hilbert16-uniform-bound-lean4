import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
/-! # Call-free reductions carry no library obligation

A rewriting with no primitive call has an empty call index. Concrete plan
sources on that index are vacuous, for every bounded-clock extension.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:772–789.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint

theorem kernelBoundary_callFree_concretePlanSources {a : ℕ} {K : ScalarKernel a}
    {words : Finset (List (Fin a))} {sequence : ℕ → Space a}
    {R : KernelBoundaryReduction K words sequence} (hcount : R.rewriting.callCount = 0) :
    ∀ j, PrimitiveLibraryConcretePlanSources (R.rewriting.call j).primitive.library := by
  intro j
  exact Fin.elim0 (hcount ▸ j)

theorem kernelBoundary_callFree_forwardPlanSources {a : ℕ} {K : ScalarKernel a}
    {words : Finset (List (Fin a))} {sequence : ℕ → Space a}
    {R : KernelBoundaryReduction K words sequence} (hcount : R.rewriting.callCount = 0) :
    ∀ j, PrimitiveLibraryForwardPlanSources (R.rewriting.call j).primitive.library := by
  intro j
  exact Fin.elim0 (hcount ▸ j)

end Hilbert16.RawPackets
