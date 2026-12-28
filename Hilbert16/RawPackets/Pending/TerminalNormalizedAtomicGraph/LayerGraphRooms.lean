import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerGraphExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerKernelRewriting
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedSpec
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.LayerField
/-! # The same independent layer chamber on the enlarged explicit graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Filter Hilbert16.Blueprint
open scoped Topology

/-- Graph insertion and one further subsequence preserve the same actual
source's ordinary ball, independent clock chamber and positive margins.
No graph identity enters independent source admission.
Source: 10-terminal.tex:973–1029; 11-counting.tex:724–778,838–871. -/
def layerRectifiedGraphCallRoom {a : ℕ} {S : LayerSpec} {η : Space S.ordinaryDimension}
    {W : Set (ComplexSpace (S.ordinaryDimension + 3))}
    {V : ComplexSpace (S.ordinaryDimension + 3) → ℂ} {R : LayerRectifiedFieldRoom S η W V}
    (Q : LayerRectifiedSource R) (z : ℕ → Space (a + LayerRectifiedArity S))
    (y : ℕ → Hilbert16.TerminalAnnuli.LayerPoint R.spec)
    (room : LargeTerminalCallRoom Q.call y) (σ : ℕ → ℕ) (hσ : Tendsto σ atTop atTop)
    (harg : ∀ n, (layerRectifiedGraphCall (a := a) Q).arguments (z n) = y (σ n)) :
    LargeTerminalCallRoom (layerRectifiedGraphCall Q) z := by
  have hord (n : ℕ) : (layerRectifiedGraphCall Q).primitive.model.withoutClocks
      ((layerRectifiedGraphCall Q).arguments (z n)) =
        Q.call.primitive.model.withoutClocks (Q.call.arguments (y (σ n))) :=
    congrArg Q.primitive.model.withoutClocks (harg n)
  have hclock (n : ℕ) (j : Fin 2) : (layerRectifiedGraphCall Q).primitive.model.clock j
      ((layerRectifiedGraphCall Q).arguments (z n)) =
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
    have hsum : (∑ j, room.coefficient i j * (layerRectifiedGraphCall Q).primitive.model.clock j
        ((layerRectifiedGraphCall Q).arguments (z n))) =
          ∑ j, room.coefficient i j * Q.call.primitive.model.clock j
            (Q.call.arguments (y (σ n))) :=
      Finset.sum_congr rfl fun j _ => congrArg (fun t => room.coefficient i j * t) (hclock n j)
    rw [hsum]
    exact hn
  · have hreg : Tendsto (fun n => Q.call.primitive.model.clock 0 (Q.call.arguments (y n)))
        atTop atTop := room.regime
    change Tendsto (fun n => (layerRectifiedGraphCall Q).primitive.model.clock 0
      ((layerRectifiedGraphCall Q).arguments (z n))) atTop atTop
    exact (hreg.comp hσ).congr' (Eventually.of_forall fun n => (hclock n 0).symm)

end Hilbert16.RawPackets
