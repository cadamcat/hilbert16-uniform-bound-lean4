import Hilbert16.Blueprint.Systems
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphDirection
/-! # Two invertible diagonal blocks in an implicit triangular graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.Graphs

def terminalImplicitTriangularMap {d r : ℕ}
    (J : Space d →L[ℝ] Space d) (B : Space (d+r) →L[ℝ] Space r) :
    Space (d+r) →L[ℝ] Space (d+r) :=
  terminalAppendCLM (J.comp (firstBlockCLM d r)) B

/-- The second diagonal block is the restriction to the new-coordinate
subspace. Both diagonal blocks may be arbitrary invertible maps; no
uniform inverse bound or identity-block hypothesis is needed.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778. -/
theorem terminalImplicitTriangularMap_bijective {d r : ℕ}
    (J : Space d →L[ℝ] Space d) (B : Space (d+r) →L[ℝ] Space r)
    (hJ : Function.Bijective J) (hB : Function.Bijective (fun w => B (Fin.append (0 : Space d) w))) :
    Function.Bijective (terminalImplicitTriangularMap J B) := by
  have hsplit (v : Space (d+r)) :
      v = Fin.append (firstBlockCLM d r v) (0 : Space r) +
        Fin.append (0 : Space d) (lastBlockCLM d r v) := by
    ext j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp [firstBlockCLM,lastBlockCLM]
  constructor
  · intro v w h
    have hfirst := congrArg (firstBlockCLM d r) h
    have hlast := congrArg (lastBlockCLM d r) h
    simp only [terminalImplicitTriangularMap,terminalAppendCLM_apply,
      terminal_firstBlock_append,terminal_lastBlock_append,ContinuousLinearMap.comp_apply] at hfirst hlast
    have hold := hJ.1 hfirst
    have hnew : lastBlockCLM d r v = lastBlockCLM d r w := by
      apply hB.1
      rw [hsplit v,hsplit w,map_add,map_add,hold] at hlast
      exact add_left_cancel hlast
    rw [← terminal_append_blocks v,← terminal_append_blocks w,hold,hnew]
  · intro v
    obtain ⟨y,hy⟩ := hJ.2 (firstBlockCLM d r v)
    obtain ⟨z,hz⟩ := hB.2 (lastBlockCLM d r v-B (Fin.append y (0 : Space r)))
    refine ⟨Fin.append y z,?_⟩
    rw [terminalImplicitTriangularMap,terminalAppendCLM_apply,ContinuousLinearMap.comp_apply,
      terminal_firstBlock_append,hy]
    have hs : Fin.append y z = Fin.append y (0 : Space r) + Fin.append (0 : Space d) z := by
      ext j
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp
    change B (Fin.append (0 : Space d) z) = _ at hz
    rw [hs,map_add,hz]
    have hcancel : B (Fin.append y (0 : Space r)) +
        (lastBlockCLM d r v-B (Fin.append y (0 : Space r))) = lastBlockCLM d r v := by abel
    rw [hcancel,terminal_append_blocks]

/-- Restricting a full derivative to the appended-state subspace is
exactly the derivative with the previous coordinates held fixed.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778. -/
theorem terminalAppendedState_fderiv {d r b : ℕ}
    (f : Space (d+r) → Space b) (y : Space d) (z v : Space r)
    (hf : DifferentiableAt ℝ f (Fin.append y z)) :
    fderiv ℝ f (Fin.append y z) (Fin.append (0 : Space d) v) =
      fderiv ℝ (fun w => f (Fin.append y w)) z v := by
  have hc := (hf.hasFDerivAt.comp z (terminalAppend_hasFDerivAt y z)).fderiv
  change fderiv ℝ (fun w => f (Fin.append y w)) z = _ at hc
  rw [hc,ContinuousLinearMap.comp_apply,terminalAddedInjection_apply]

end Hilbert16.RawPackets
