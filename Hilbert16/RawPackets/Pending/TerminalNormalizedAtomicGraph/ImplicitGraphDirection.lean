import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphDerivative
/-! # Differentiating the actual equations of an implicit regular graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

def terminalAddedInjection (a d : ℕ) : Space d →L[ℝ] Space (a + d) :=
  ContinuousLinearMap.pi (Fin.append (fun _ : Fin a => 0)
    (fun j : Fin d => (ContinuousLinearMap.proj j : Space d →L[ℝ] ℝ)))

theorem terminalAddedInjection_apply (a d : ℕ) (v : Space d) :
    terminalAddedInjection a d v = Fin.append 0 v := by
  ext k
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k <;> simp [terminalAddedInjection]

theorem terminalAppend_hasFDerivAt {a d : ℕ} (x : Space a) (y : Space d) :
    HasFDerivAt (fun w => Fin.append x w) (terminalAddedInjection a d) y := by
  apply hasFDerivAt_pi.mpr
  intro k
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · simpa [terminalAddedInjection] using hasFDerivAt_const (x j) y
  · simpa [terminalAddedInjection] using! (ContinuousLinearMap.proj j : Space d →L[ℝ] ℝ).hasFDerivAt (x := y)

/-- Differentiating the actual graph equations on their open base gives
the full implicit derivative equation. The old coordinate direction is
kept independent until this chain rule has been established.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778. -/
theorem terminalRegularGraph_direction {a d : ℕ} (G : RegularGraph a d)
    (x v : Space a) (hx : x ∈ G.base) :
    fderiv ℝ G.equation (terminalBranchLift G.branch x) (Fin.append v 0) +
      fderiv ℝ (fun y => G.equation (Fin.append x y)) (G.branch x) (fderiv ℝ G.branch x v) = 0 := by
  have hg := G.branch_analytic x hx
  have hE := G.equation_analytic _ (G.tied x hx).1
  have hnear : (fun y => G.equation (terminalBranchLift G.branch y)) =ᶠ[𝓝 x]
      (fun _ => (0 : Space d)) := by
    filter_upwards [G.base_open.mem_nhds hx] with y hy
    exact (G.tied y hy).2
  have hzero : fderiv ℝ (fun y => G.equation (terminalBranchLift G.branch y)) x v = 0 := by
    rw [hnear.fderiv_eq, fderiv_const_apply]
    rfl
  have hc := fderiv_comp x hE.differentiableAt (terminalBranchLift_analytic G.branch x hg).differentiableAt
  change fderiv ℝ (G.equation ∘ terminalBranchLift G.branch) x v = 0 at hzero
  rw [hc, ContinuousLinearMap.comp_apply, terminalBranchLift_direction G.branch x v hg] at hzero
  have hsplit : Fin.append v (fderiv ℝ G.branch x v) =
      Fin.append v (0 : Space d) + Fin.append (0 : Space a) (fderiv ℝ G.branch x v) := by
    ext k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k <;> simp
  rw [hsplit, map_add] at hzero
  have hstate := (hE.differentiableAt.hasFDerivAt.comp (G.branch x) (terminalAppend_hasFDerivAt x (G.branch x))).fderiv
  change fderiv ℝ (fun y => G.equation (Fin.append x y)) (G.branch x) = _ at hstate
  rw [hstate, ContinuousLinearMap.comp_apply, terminalAddedInjection_apply]
  exact hzero

end Hilbert16.RawPackets
