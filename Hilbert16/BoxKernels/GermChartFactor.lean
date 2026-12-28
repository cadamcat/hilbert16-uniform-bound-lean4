import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.AnalyticFactor
import Hilbert16.BoxKernels.GermMismatch
import Hilbert16.Challenge
/-!
# Analytic factor of a germ chart gap

An analytic scalar that vanishes wherever the transverse mismatch vanishes
is an analytic multiple of that mismatch. The transverse derivative of the
mismatch is one when the flow depends on the proposed endpoint only through
its left endpoint, so the division applies at every zero of the mismatch.
Source: 10-terminal.tex:764–844.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Filter
open scoped Topology

variable {V : PolynomialVectorField}

/-- A chart gap that vanishes on the zero-mismatch set is an analytic
multiple of the transverse mismatch. -/
theorem germ_chart_gap_factor {e : Space 4} (G : EndpointFlowGerm V e)
    (hleft : ∀ e₁ ∈ G.room, ∀ e₂ ∈ G.room, leftEndpoint e₁ = leftEndpoint e₂ →
      ∀ t, G.flow e₁ t = G.flow e₂ t)
    {x : Space 4} (hx : x ∈ G.room) (hzero : G.mismatch x = 0)
    (f : Space 4 → ℝ) (hf : AnalyticAt ℝ f x)
    (hvanish : ∀ᶠ y in 𝓝 x, G.mismatch y = 0 → f y = 0) :
    ∃ u : Space 4 → ℝ, AnalyticAt ℝ u x ∧ ∀ᶠ y in 𝓝 x, f y = G.mismatch y * u y :=
  analytic_factor_of_vanish_on_level f G.mismatch x
    (transverseRightIndex G.horizontalClock) hf (germ_mismatch_analytic G hx) hzero
    (germ_mismatch_transverse_partial_of_left G hleft hx) hvanish

#print axioms germ_chart_gap_factor

end Hilbert16.BoxKernels
