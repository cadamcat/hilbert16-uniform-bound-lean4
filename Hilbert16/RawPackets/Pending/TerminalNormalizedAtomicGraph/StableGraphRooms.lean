import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualRewriting
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Retaining independent stable rooms on enlarged graphs -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- Coordinate insertion and one common subsequence preserve the ordinary
ball, strict independent clock chamber and its positive margins on the SAME
actual stable primitive. No graph relation enters its admission assertion.
Source: 10-terminal.tex:973–1029; 11-counting.tex:724–778,838–871. -/
def stableResidualGraphCallRoom {a : ℕ} {S : StableSpec} {η : Space S.ordinaryDimension}
    {b : StableResidualField S η} (Q : StableResidualSource b)
    (z : ℕ → Space (a + ((S.ordinaryDimension + 1) + 1 + 1)))
    (y : ℕ → Space ((S.ordinaryDimension + 1) + 1 + 1))
    (room : LargeTerminalCallRoom Q.call y) (σ : ℕ → ℕ)
    (hσ : Tendsto σ atTop atTop)
    (harg : ∀ n, (stableResidualGraphCall Q).arguments (z n) = y (σ n)) :
    LargeTerminalCallRoom (stableResidualGraphCall Q) z := by
  have hord (n : ℕ) : (stableResidualGraphCall Q).primitive.model.withoutClocks
      ((stableResidualGraphCall Q).arguments (z n)) =
        Q.call.primitive.model.withoutClocks (Q.call.arguments (y (σ n))) :=
    congrArg Q.primitive.model.withoutClocks (harg n)
  have hclock (n : ℕ) (j : Fin 2) : (stableResidualGraphCall Q).primitive.model.clock j
      ((stableResidualGraphCall Q).arguments (z n)) =
        Q.call.primitive.model.clock j (Q.call.arguments (y (σ n))) :=
    congrArg (Q.primitive.model.clock j) (harg n)
  refine {
    ordinaryLimit := room.ordinaryLimit
    radius := room.radius
    radius_positive := room.radius_positive
    ordinary_converges := (room.ordinary_converges.comp hσ).congr'
      (Eventually.of_forall fun n => (hord n).symm)
    constraintCount := room.constraintCount
    coefficient := room.coefficient
    lower := room.lower
    admitted := room.admitted
    margin := ?_
    regime := ?_ }
  · intro i
    obtain ⟨ε, hε, hmargin⟩ := room.margin i
    refine ⟨ε, hε, ?_⟩
    filter_upwards [hσ.eventually hmargin] with n hn
    have hsum : (∑ j, room.coefficient i j * (stableResidualGraphCall Q).primitive.model.clock j
        ((stableResidualGraphCall Q).arguments (z n))) =
          ∑ j, room.coefficient i j * Q.call.primitive.model.clock j
            (Q.call.arguments (y (σ n))) :=
      Finset.sum_congr rfl fun j _ => congrArg (fun t => room.coefficient i j * t) (hclock n j)
    rw [hsum]
    exact hn
  · have hreg : Tendsto (fun n => Q.call.primitive.model.clock 0 (Q.call.arguments (y n)))
        atTop atTop := room.regime
    change Tendsto (fun n => (stableResidualGraphCall Q).primitive.model.clock 0
      ((stableResidualGraphCall Q).arguments (z n))) atTop atTop
    exact (hreg.comp hσ).congr' (Eventually.of_forall fun n => (hclock n 0).symm)

end Hilbert16.RawPackets
