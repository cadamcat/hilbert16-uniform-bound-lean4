import Hilbert16.Blueprint.Systems
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphDerivative
/-! # Finite block coordinates and their analytic linear maps -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.Graphs

@[simp] theorem terminal_firstBlock_append {a d : ℕ} (x : Space a) (y : Space d) :
    firstBlockCLM a d (Fin.append x y) = x := by
  ext j
  exact Fin.append_left _ _ j

@[simp] theorem terminal_lastBlock_append {a d : ℕ} (x : Space a) (y : Space d) :
    lastBlockCLM a d (Fin.append x y) = y := by
  ext j
  exact Fin.append_right _ _ j

@[simp] theorem terminal_append_blocks {a d : ℕ} (z : Space (a + d)) :
    Fin.append (firstBlockCLM a d z) (lastBlockCLM a d z) = z := by
  ext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · exact Fin.append_left _ _ i
  · exact Fin.append_right _ _ i

def terminalAppendCLM {b a d : ℕ} (F : Space b →L[ℝ] Space a) (G : Space b →L[ℝ] Space d) :
    Space b →L[ℝ] Space (a + d) :=
  ContinuousLinearMap.pi (Fin.append (fun j => (ContinuousLinearMap.proj j).comp F)
    (fun j => (ContinuousLinearMap.proj j).comp G))

@[simp] theorem terminalAppendCLM_apply {b a d : ℕ}
    (F : Space b →L[ℝ] Space a) (G : Space b →L[ℝ] Space d) (x : Space b) :
    terminalAppendCLM F G x = Fin.append (F x) (G x) := by
  ext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
    simp [terminalAppendCLM]

theorem terminalAppend_analytic {b a d : ℕ} (f : Space b → Space a) (g : Space b → Space d)
    (x : Space b) (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun y => Fin.append (f y) (g y)) x := by
  apply AnalyticAt.pi
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simpa only [Fin.append_left] using analyticAt_pi_iff.mp hf i
  · simpa only [Fin.append_right] using analyticAt_pi_iff.mp hg i

theorem terminalAppendFunctions_hasFDerivAt {b a d : ℕ} (f : Space b → Space a) (g : Space b → Space d)
    (F : Space b →L[ℝ] Space a) (G : Space b →L[ℝ] Space d) (x : Space b)
    (hf : HasFDerivAt f F x) (hg : HasFDerivAt g G x) :
    HasFDerivAt (fun y => Fin.append (f y) (g y)) (terminalAppendCLM F G) x := by
  apply hasFDerivAt_pi.mpr
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simpa only [Fin.append_left, terminalAppendCLM, Function.comp_def, ContinuousLinearMap.proj_apply] using
      ((ContinuousLinearMap.proj i : Space a →L[ℝ] ℝ).hasFDerivAt.comp x hf)
  · simpa only [Fin.append_right, terminalAppendCLM, Function.comp_def, ContinuousLinearMap.proj_apply] using
      ((ContinuousLinearMap.proj i : Space d →L[ℝ] ℝ).hasFDerivAt.comp x hg)

def terminalExtensionOldProjection (a d r : ℕ) : Space (a + (d + r)) →L[ℝ] Space (a + d) :=
  terminalAppendCLM (firstBlockCLM a (d + r))
    ((firstBlockCLM d r).comp (lastBlockCLM a (d + r)))

def terminalExtensionNewProjection (a d r : ℕ) : Space (a + (d + r)) →L[ℝ] Space r :=
  (lastBlockCLM d r).comp (lastBlockCLM a (d + r))

@[simp] theorem terminalExtensionOldProjection_append {a d r : ℕ} (x : Space a) (y : Space d) (z : Space r) :
    terminalExtensionOldProjection a d r (Fin.append x (Fin.append y z)) = Fin.append x y := by
  simp [terminalExtensionOldProjection]

@[simp] theorem terminalExtensionNewProjection_append {a d r : ℕ} (x : Space a) (y : Space d) (z : Space r) :
    terminalExtensionNewProjection a d r (Fin.append x (Fin.append y z)) = z := by
  simp [terminalExtensionNewProjection]

end Hilbert16.RawPackets
