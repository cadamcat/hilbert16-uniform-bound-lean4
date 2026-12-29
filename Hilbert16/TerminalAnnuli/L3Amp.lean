import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.TerminalAnnuli.GenAtlas
import Hilbert16.TerminalAnnuli.L3Factor
/-!
# The orbit-average amplitude of a straightening cell

At ordinary block `o` and slow amplitudes `Xs`, the orbit average `b` is the
torus average of the reciprocal slow factor at the slow-curve point. It is
real analytic (restriction of scalars, complexification, real part) wherever
the point lies in the uniform straightening ball, and within a third of one,
hence nonzero, there.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Metric
open scoped Topology

variable {k r : ℕ} {S0 : Finset (Fin r)} (T : L3Setup k r S0)

namespace L3Setup

/-- The uniform straightening ball. -/
def bhatU : Set (ComplexSpace (k + S0.card)) :=
  ball (Fin.append T.o0 (0 : ComplexSpace S0.card))
    (min (T.ρ / 2) (T.ρ / (32 * T.F.bound)))

theorem bhatU_facts :
    AnalyticOnNhd ℂ (straightAvg (slowWeights T.Ws)
      (fun w => (slowFactor T.F S0 w)⁻¹)) T.bhatU ∧
    ∀ x ∈ T.bhatU,
      ‖straightAvg (slowWeights T.Ws)
        (fun w => (slowFactor T.F S0 w)⁻¹) x - 1‖ ≤ 1 / 3 := by
  obtain ⟨_, hAn, _, _, _, hbound, _⟩ := slow_straightening T.F S0 T.c T.ρ T.ρ_pos
    T.room (Fin.append T.o0 (0 : ComplexSpace S0.card)) T.center T.norm
    (fun i => by simp) T.Ws
  exact ⟨hAn, hbound⟩

end L3Setup

end Hilbert16.TerminalAnnuli
