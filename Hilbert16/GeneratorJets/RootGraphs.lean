import Hilbert16.Blueprint.Systems
import Hilbert16.GeneratorJets.GraphCombinators
/-!
# Positive rational-root graphs and root convergence.

For each `rationalPower` node, a positive B-th root is adjoined with the
polynomial equation `u ^ B = t`, regular on the positive domain. Positive
roots converge along convergent positive bases. These eliminate fractional
powers from the compiled jet expressions while keeping every enlarged tuple
bounded.
-/

noncomputable section

namespace Hilbert16.GeneratorJets

open Hilbert16.Blueprint Filter
open scoped Topology

namespace RootGraph

variable {N : ℕ}

end RootGraph

/-- M4 bridge: positive roots converge. -/
theorem M4_proof : rootConvergeStatement := by
  intro t t₀ B hB hpos ht₀ ht
  have hnn : (0 : ℝ) ≤ (1 : ℝ) / B := by positivity
  exact ((Real.continuous_rpow_const hnn).tendsto _).comp ht

end Hilbert16.GeneratorJets
