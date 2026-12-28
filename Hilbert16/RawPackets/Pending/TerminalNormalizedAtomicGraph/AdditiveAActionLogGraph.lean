import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ActionLogTriangular
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLogCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLogExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddlePhysicalEndpoints
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleClockIdentities
/-! # Regular graph of the actual physical action endpoints -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.Graphs

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

def additiveAActionLogAmbient (A : ℝ) : Set (Space (a + 3)) :=
  (firstBlockCLM a 3 ⁻¹' additiveAMiddleCutDomain C A) ∩
    ({z | (C.layout (firstBlockCLM a 3 z)).1 < Real.exp (z ((1 : Fin 3).natAdd a))} ∩
      {z | (C.layout (firstBlockCLM a 3 z)).1 < Real.exp (z ((2 : Fin 3).natAdd a))})

theorem additiveAActionLogAmbient_open (A : ℝ) : IsOpen (additiveAActionLogAmbient C A) := by
  have hq : Continuous (fun z : Space (a + 3) => (C.layout (firstBlockCLM a 3 z)).1) :=
    continuous_fst.comp (C.layout.continuous.comp (firstBlockCLM a 3).continuous)
  exact ((additiveAMiddleCutDomain_open C A).preimage (firstBlockCLM a 3).continuous).inter
    ((isOpen_lt hq (Real.continuous_exp.comp (continuous_apply _))).inter
      (isOpen_lt hq (Real.continuous_exp.comp (continuous_apply _))))

theorem additiveAActionLogAmbient_append (A : ℝ) (x : Space a) (y : Space 3) :
    Fin.append x y ∈ additiveAActionLogAmbient C A ↔
      x ∈ additiveAMiddleCutDomain C A ∧ (C.layout x).1 < Real.exp (y 1) ∧
        (C.layout x).1 < Real.exp (y 2) := by
  simp [additiveAActionLogAmbient, firstBlockCLM]

theorem additiveAActionLogEquation_append (A : ℝ) (x : Space a) (y : Space 3) :
    additiveAActionLogEquation C A (Fin.append x y) =
      actionLogEquation (C.layout x).1 ((C.layout x).2.2.1 * (C.layout x).1)
        (C.layout x).2.1 ((C.layout x).2.1 / A) y := by
  simp [additiveAActionLogEquation, firstBlockCLM, lastBlockCLM]

/-- The old positive scale and both actual physical action endpoints
have a regular logarithmic graph with finite terminal equations. Its
Jacobian is triangular with nonzero scale/action diagonal. The open
ambient endpoint inequalities select the actual branches uniquely.
Source: 10-terminal.tex:319–347,890–945; 11-counting.tex:724–778. -/
def additiveAActionLogGraph (A : ℝ) (hA : 1 < A) : RegularGraph a 3 where
  base := additiveAMiddleCutDomain C A
  base_open := additiveAMiddleCutDomain_open C A
  branch := additiveAActionLogBranch C A
  branch_analytic := additiveAActionLogBranch_analytic C A hA
  equation := additiveAActionLogEquation C A
  ambient := additiveAActionLogAmbient C A
  ambient_open := additiveAActionLogAmbient_open C A
  equation_analytic := (additiveAActionLogEquation_analytic C A).mono (subset_univ _)
  tied := by
    intro x hx
    have hq := (additiveAAction_admitted C hx.1).1
    have he := additiveAMiddleCutDomain_endpoints C A hA hx
    have hout := hq.trans (C.endpoint x hx.1).1
    have hmid := hq.trans (he.1.trans he.2.1)
    refine ⟨(additiveAActionLogAmbient_append C A x _).mpr ⟨hx, ?_, ?_⟩, ?_⟩
    · simpa [additiveAActionLogBranch, Real.exp_log hout] using (C.endpoint x hx.1).1
    · simpa [additiveAActionLogBranch, Real.exp_log hmid] using he.1.trans he.2.1
    · rw [additiveAActionLogEquation_append]
      exact additiveAActionLogBranch_tied C A hA hx
  regular := by
    intro x hx
    have heq : (fun y => additiveAActionLogEquation C A (Fin.append x y)) =
        actionLogEquation (C.layout x).1 ((C.layout x).2.2.1 * (C.layout x).1)
          (C.layout x).2.1 ((C.layout x).2.1 / A) :=
      funext (additiveAActionLogEquation_append C A x)
    rw [heq]
    exact additiveAActionLogBranch_regular C A hA hx
  unique := by
    intro x hx y hy hz
    have hm := (additiveAActionLogAmbient_append C A x y).mp hy
    apply additiveAActionLogBranch_unique C A hA hx y hm.2.1 hm.2.2
    rwa [additiveAActionLogEquation_append] at hz

theorem additiveAActionLogGraph_finite_equations (A : ℝ) (hA : 1 < A)
    (z : Space (a + 3)) (j : Fin 3) :
    (additiveAActionLogExpressions C A j).RegularAt z ∧
      (additiveAActionLogExpressions C A j).eval z = (additiveAActionLogGraph C A hA).equation z j :=
  ⟨additiveAActionLogExpressions_regular C A z j, additiveAActionLogExpressions_eval C A z j⟩

end Hilbert16.RawPackets
