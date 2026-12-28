import Hilbert16.Blueprint.Systems
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
/-! # Regularity of triangular explicit extensions of finite graphs -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.Graphs

def terminalTriangularExtension {d r : ℕ} (J : Space d →L[ℝ] Space d) (D : Space d →L[ℝ] Space r) :
    Space (d + r) →L[ℝ] Space (d + r) :=
  terminalAppendCLM (J.comp (firstBlockCLM d r)) (lastBlockCLM d r - D.comp (firstBlockCLM d r))

@[simp] theorem terminalTriangularExtension_apply {d r : ℕ}
    (J : Space d →L[ℝ] Space d) (D : Space d →L[ℝ] Space r) (y : Space d) (z : Space r) :
    terminalTriangularExtension J D (Fin.append y z) = Fin.append (J y) (z - D y) := by
  simp [terminalTriangularExtension]

theorem terminalTriangularExtension_bijective {d r : ℕ} (J : Space d →L[ℝ] Space d)
    (D : Space d →L[ℝ] Space r) (hJ : Function.Bijective J) :
    Function.Bijective (terminalTriangularExtension J D) := by
  constructor
  · intro x y h
    have hx := terminal_append_blocks x
    have hy := terminal_append_blocks y
    rw [← hx, ← hy, terminalTriangularExtension_apply, terminalTriangularExtension_apply] at h
    have hfirst := congrArg (firstBlockCLM d r) h
    have hlast := congrArg (lastBlockCLM d r) h
    simp only [terminal_firstBlock_append, terminal_lastBlock_append] at hfirst hlast
    have he := hJ.1 hfirst
    have hz : lastBlockCLM d r x = lastBlockCLM d r y := by
      rw [he] at hlast
      simpa using hlast
    rw [← hx, ← hy, he, hz]
  · intro v
    obtain ⟨y, hy⟩ := hJ.2 (firstBlockCLM d r v)
    refine ⟨Fin.append y (lastBlockCLM d r v + D y), ?_⟩
    rw [terminalTriangularExtension_apply, hy, add_sub_cancel_right, terminal_append_blocks]

/-- An explicit extension adds an identity diagonal block to the old
graph Jacobian. The old graph remains regular without any uniform bound
on the inverse of that Jacobian.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778. -/
theorem terminalTriangularExtension_hasFDerivAt {d r : ℕ}
    (E : Space d → Space d) (f : Space d → Space r) (y : Space d) (z : Space r)
    (J : Space d →L[ℝ] Space d) (D : Space d →L[ℝ] Space r)
    (hE : HasFDerivAt E J y) (hf : HasFDerivAt f D y) :
    HasFDerivAt (fun v : Space (d + r) =>
      Fin.append (E (firstBlockCLM d r v)) (lastBlockCLM d r v - f (firstBlockCLM d r v)))
      (terminalTriangularExtension J D) (Fin.append y z) := by
  have hfirst := (firstBlockCLM d r).hasFDerivAt (x := Fin.append y z)
  have hlast := (lastBlockCLM d r).hasFDerivAt (x := Fin.append y z)
  have hE' : HasFDerivAt (fun v => E (firstBlockCLM d r v)) (J.comp (firstBlockCLM d r)) (Fin.append y z) := by
    exact (show HasFDerivAt E J (firstBlockCLM d r (Fin.append y z)) by simpa using hE).comp _ hfirst
  have hf' : HasFDerivAt (fun v => f (firstBlockCLM d r v)) (D.comp (firstBlockCLM d r)) (Fin.append y z) := by
    exact (show HasFDerivAt f D (firstBlockCLM d r (Fin.append y z)) by simpa using hf).comp _ hfirst
  exact terminalAppendFunctions_hasFDerivAt _ _ _ _ _ hE' (hlast.sub hf')

end Hilbert16.RawPackets
