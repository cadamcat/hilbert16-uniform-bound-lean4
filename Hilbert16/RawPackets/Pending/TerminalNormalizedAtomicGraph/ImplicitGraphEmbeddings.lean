import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.GraphExtensionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphPullback
/-! # Literal inner coordinate slots of a regular graph pullback -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.Graphs Hilbert16.TerminalRecords

variable {a d b r : ℕ}

def terminalSlotProjection (ι : Fin b ↪ Fin (a+d)) : Space (a+d) →L[ℝ] Space b :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (ι j)

def terminalImplicitInnerEmbedding (ι : Fin b ↪ Fin (a+d)) : Fin (b+r) ↪ Fin (a+(d+r)) :=
  (((finSumFinEquiv : Fin b ⊕ Fin r ≃ Fin (b+r)).symm.toEmbedding).trans
    ((ι.sumMap (Function.Embedding.refl (Fin r))).trans
      (finSumFinEquiv : Fin (a+d) ⊕ Fin r ≃ Fin ((a+d)+r)).toEmbedding)).trans
        (terminalFlattenEmbedding a d r)

@[simp] theorem terminalImplicitInnerEmbedding_left (ι : Fin b ↪ Fin (a+d)) (j : Fin b) :
    terminalImplicitInnerEmbedding (r := r) ι (j.castAdd r) = terminalExtensionOldEmbedding a d r (ι j) := by
  simp [terminalImplicitInnerEmbedding,terminalExtensionOldEmbedding,Function.Embedding.sumMap]

@[simp] theorem terminalImplicitInnerEmbedding_right (ι : Fin b ↪ Fin (a+d)) (j : Fin r) :
    terminalImplicitInnerEmbedding ι (j.natAdd b) = terminalExtensionNewEmbedding a d r j := by
  simp [terminalImplicitInnerEmbedding,terminalExtensionNewEmbedding,Function.Embedding.sumMap]

/-- Precomposition with the inner coordinate embedding is exactly the
full original inner tuple, including every auxiliary graph coordinate.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778,838–871. -/
theorem terminalImplicitInnerEmbedding_projection (ι : Fin b ↪ Fin (a+d)) (z : Space (a+(d+r))) :
    (fun j => z (terminalImplicitInnerEmbedding ι j)) =
      terminalImplicitGraphProjection (terminalSlotProjection ι) z := by
  ext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · rw [terminalImplicitInnerEmbedding_left]
    rw [terminalImplicitGraphProjection,terminalAppendCLM_apply,Fin.append_left,ContinuousLinearMap.comp_apply]
    exact congrFun (terminalExtensionOldEmbedding_projection z) (ι j)
  · rw [terminalImplicitInnerEmbedding_right]
    rw [terminalImplicitGraphProjection,terminalAppendCLM_apply,Fin.append_right]
    exact congrFun (terminalExtensionNewEmbedding_projection z) j

end Hilbert16.RawPackets
