import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `DivergentKernelCorner`

One declaration of `Hilbert16.Blueprint.Terminal.Boundary`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

/-- An unbounded coordinate introduced at a corner is explicitly retained,
so it is available for the subsequent common logarithmic-flag test.
Source: 10-terminal.tex:34–45,948–958. -/
structure DivergentKernelCorner {a : ℕ} {K : ScalarKernel a}
    {words : Finset (List (Fin a))} (R : KernelJetRewriting K words)
    (sequence : ℕ → Space (a + R.extra)) where
  coordinate : Fin (a + R.extra)
  diverges : Tendsto (fun q => |sequence q coordinate|) atTop atTop
