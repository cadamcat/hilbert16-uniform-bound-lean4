import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerGraphExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerGraphRewriting
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.LayerField
/-! # The same mixed source room on its explicit argument graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

/-- Inserting actual composed arguments as graph coordinates preserves
the SAME source library's full independent ball/chamber and positive margins.
Source: 10-terminal.tex:973–1029; 11-counting.tex:724–778,838–871. -/
def mixedIntegerGraphCallRoom {a : ℕ} {S : MixedSpec} {v : ℝ}
    {ξ : Space (mixedBoundedWParameterCount S)} {R : MixedBoundedWFieldRoom S v ξ}
    {N : MixedChargeNormalization S} (Q : MixedIntegerSource R N)
    (z : ℕ → Space (a+MixedIntegerArity S)) (y : ℕ → LayerPoint (R.integerSpec N))
    (room : LargeTerminalCallRoom Q.call y) (σ : ℕ → ℕ) (hσ : Tendsto σ atTop atTop)
    (harg : ∀ n, (mixedIntegerGraphCall (a := a) Q).arguments (z n) = y (σ n)) :
    LargeTerminalCallRoom (mixedIntegerGraphCall (a := a) Q) z := by
  have hord (n : ℕ) : (mixedIntegerGraphCall (a := a) Q).primitive.model.withoutClocks
      ((mixedIntegerGraphCall Q).arguments (z n)) =
        Q.call.primitive.model.withoutClocks (Q.call.arguments (y (σ n))) :=
    congrArg Q.primitive.model.withoutClocks (harg n)
  have hclock (n : ℕ) (j : Fin 2) : (mixedIntegerGraphCall (a := a) Q).primitive.model.clock j
      ((mixedIntegerGraphCall Q).arguments (z n)) =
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
    obtain ⟨ε,hε,hmargin⟩ := room.margin i
    refine ⟨ε,hε,?_⟩
    filter_upwards [hσ.eventually hmargin] with n hn
    have hsum : (∑ j, room.coefficient i j * (mixedIntegerGraphCall (a := a) Q).primitive.model.clock j
        ((mixedIntegerGraphCall Q).arguments (z n))) =
        ∑ j, room.coefficient i j * Q.call.primitive.model.clock j (Q.call.arguments (y (σ n))) :=
      Finset.sum_congr rfl fun j _ => congrArg (fun t => room.coefficient i j*t) (hclock n j)
    rwa [hsum]
  · have hreg : Tendsto (fun n => Q.call.primitive.model.clock 0 (Q.call.arguments (y n))) atTop atTop := room.regime
    change Tendsto (fun n => (mixedIntegerGraphCall (a := a) Q).primitive.model.clock 0
      ((mixedIntegerGraphCall Q).arguments (z n))) atTop atTop
    exact (hreg.comp hσ).congr' (Eventually.of_forall fun n => (hclock n 0).symm)

end Hilbert16.RawPackets
