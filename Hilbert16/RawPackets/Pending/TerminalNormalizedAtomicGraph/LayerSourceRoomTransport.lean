import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedSpec
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.LayerField
/-! # Retaining the same independent layer source room under selection -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Filter Hilbert16.Blueprint
open scoped Topology

/-- A further subsequence retains the same ordinary ball, independent
clock inequalities and source library. Source: 10-terminal.tex:973–1029;
11-counting.tex:724–778,838–871. -/
def layerRectifiedCallRoomSubsequence {S : LayerSpec} {η : Space S.ordinaryDimension}
    {W : Set (ComplexSpace (S.ordinaryDimension + 3))}
    {V : ComplexSpace (S.ordinaryDimension + 3) → ℂ} {R : LayerRectifiedFieldRoom S η W V}
    (Q : LayerRectifiedSource R) (y : ℕ → Hilbert16.TerminalAnnuli.LayerPoint R.spec)
    (room : LargeTerminalCallRoom Q.call y) (σ : ℕ → ℕ) (hσ : Tendsto σ atTop atTop) :
    LargeTerminalCallRoom Q.call (y ∘ σ) where
  ordinaryLimit := room.ordinaryLimit
  radius := room.radius
  radius_positive := room.radius_positive
  ordinary_converges := room.ordinary_converges.comp hσ
  constraintCount := room.constraintCount
  coefficient := room.coefficient
  lower := room.lower
  admitted := room.admitted
  margin := fun i => by
    obtain ⟨ε, hε, hmargin⟩ := room.margin i
    exact ⟨ε, hε, hσ.eventually hmargin⟩
  regime := (show Tendsto (fun n => Q.call.primitive.model.clock 0 (Q.call.arguments (y n)))
    atTop atTop from room.regime).comp hσ

end Hilbert16.RawPackets
