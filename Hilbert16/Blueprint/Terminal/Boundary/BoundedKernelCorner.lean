import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `BoundedKernelCorner`

One declaration of `Hilbert16.Blueprint.Terminal.Boundary`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

/-- At a bounded enlarged tuple, all kernel factors and graph equations
extend analytically. Jacobians and declared divisors may vanish at the limit;
they remain nonzero at the actual selected points through RegularGraph.
Source: 10-terminal.tex:948–1134; 11-counting.tex:611–666. -/
structure BoundedKernelCorner {a : ℕ} {K : ScalarKernel a}
    {words : Finset (List (Fin a))} (R : KernelJetRewriting K words)
    (sequence : ℕ → Space (a + R.extra)) where
  limit : Space (a + R.extra)
  converges : Tendsto sequence atTop (𝓝 limit)
  graph_analytic : AnalyticAt ℝ R.graph.equation limit
  primitive_extension : ∀ j, ∃ (U : Set (Space (R.call j).argumentCount))
    (f : Space (R.call j).argumentCount → ℝ),
    IsOpen U ∧ (R.call j).arguments limit ∈ U ∧ AnalyticOnNhd ℝ f U ∧
      ∀ x ∈ U ∩ (R.call j).primitive.kernel.domain,
        f x = (R.call j).primitive.kernel.transfer x
