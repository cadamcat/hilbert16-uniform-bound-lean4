import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.MatchingSystems.TerminalCalculus
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteLinearMatrix
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphDirection
import Hilbert16.TerminalRecords.TerminalFiniteKernelRegimes
/-! # Symbolic partials are the actual independent graph equation derivatives -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.MatchingSystems
open scoped Topology

variable {a d calls : ℕ} {P : Fin calls → PrimitiveCall (a+d)}

def terminalImplicitStateExpressions (E : Fin d → TerminalExpression P) :
    Fin d → Fin d → TerminalExpression P :=
  fun j k => TerminalExpression.partialDeriv (k.natAdd a) (E j)

def terminalImplicitOldColumn (E : Fin d → TerminalExpression P) (i : Fin a) :
    Fin d → TerminalExpression P :=
  fun j => .mul (.constant (-1)) (TerminalExpression.partialDeriv (i.castAdd d) (E j))

theorem terminalImplicitEquationPartial_eval (G : RegularGraph a d) (E : Fin d → TerminalExpression P)
    (hE : ∀ z ∈ G.ambient, ∀ j, (E j).RegularAt z ∧ (E j).eval z = G.equation z j)
    {z : Space (a+d)} (hz : z ∈ G.ambient) (k : Fin (a+d)) (j : Fin d) :
    (TerminalExpression.partialDeriv k (E j)).eval z = fderiv ℝ G.equation z (Pi.single k 1) j := by
  have heq : (E j).eval =ᶠ[𝓝 z] (fun u => G.equation u j) :=
    Eventually.mono (G.ambient_open.mem_nhds hz) fun u hu => (hE u hu j).2
  rw [TerminalExpression.eval_partialDeriv _ _ (hE z hz j).1,heq.fderiv_eq]
  exact (Hilbert16.TerminalRecords.fderiv_pi_component G.equation z _ j
    (fun k => (analyticAt_pi_iff.mp (G.equation_analytic z hz) k).differentiableAt)).symm

private theorem terminalImplicitOldBasis (i : Fin a) :
    Fin.append (Pi.single i (1 : ℝ)) (0 : Space d) = Pi.single (i.castAdd d) 1 := by
  ext k
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · simp [Pi.single_apply]
  · have hn : j.natAdd a ≠ i.castAdd d := by
      intro h
      have hv := congrArg Fin.val h
      change a+j.val=i.val at hv
      omega
    simp [Pi.single_apply,hn,Ne.symm hn]

private theorem terminalImplicitNewBasis (i : Fin d) :
    Fin.append (0 : Space a) (Pi.single i (1 : ℝ)) = Pi.single (i.natAdd a) 1 := by
  ext k
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · have hn : j.castAdd d ≠ i.natAdd a := by
      intro h
      have hv := congrArg Fin.val h
      change j.val=a+i.val at hv
      omega
    simp [Pi.single_apply,hn,Ne.symm hn]
  · simp [Pi.single_apply]

/-- The finite state matrix is the Jacobian of the ORIGINAL state
slice, not a matrix obtained by differentiating a physical specialization.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778. -/
theorem terminalImplicitStateExpressions_matrix (G : RegularGraph a d) (E : Fin d → TerminalExpression P)
    (hE : ∀ z ∈ G.ambient, ∀ j, (E j).RegularAt z ∧ (E j).eval z = G.equation z j)
    {x : Space a} (hx : x ∈ G.base) :
    (fun j k => (terminalImplicitStateExpressions E j k).eval (Fin.append x (G.branch x))) =
      terminalCLMMatrix (fderiv ℝ (fun y => G.equation (Fin.append x y)) (G.branch x)) := by
  have hd := (G.equation_analytic _ (G.tied x hx).1).differentiableAt.hasFDerivAt
  have hs := (hd.comp (G.branch x) (terminalAppend_hasFDerivAt x (G.branch x))).fderiv
  change fderiv ℝ (fun y => G.equation (Fin.append x y)) (G.branch x) = _ at hs
  ext j k
  rw [terminalImplicitStateExpressions,terminalImplicitEquationPartial_eval G E hE (G.tied x hx).1]
  change _ = fderiv ℝ (fun y => G.equation (Fin.append x y)) (G.branch x) (Pi.single k 1) j
  rw [hs,ContinuousLinearMap.comp_apply,terminalAddedInjection_apply,terminalImplicitNewBasis]

theorem terminalImplicitOldColumn_direction (G : RegularGraph a d) (E : Fin d → TerminalExpression P)
    (hE : ∀ z ∈ G.ambient, ∀ j, (E j).RegularAt z ∧ (E j).eval z = G.equation z j)
    {x : Space a} (hx : x ∈ G.base) (i : Fin a) :
    (fun j => (terminalImplicitOldColumn E i j).eval (Fin.append x (G.branch x))) =
      -(fderiv ℝ G.equation (Fin.append x (G.branch x)) (Fin.append (Pi.single i 1) 0)) := by
  ext j
  simp only [terminalImplicitOldColumn,TerminalExpression.eval,neg_one_mul,Pi.neg_apply]
  rw [terminalImplicitEquationPartial_eval G E hE (G.tied x hx).1,terminalImplicitOldBasis]

end Hilbert16.RawPackets
