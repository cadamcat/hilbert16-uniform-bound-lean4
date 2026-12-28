import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.MatchingSystems.TerminalCalculus
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitKernelRewriting
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
/-! # Positive explicit coordinates with regular finite graph equations -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs Hilbert16.MatchingSystems

def terminalPositiveCone (d : ℕ) : Set (Space d) := {y | ∀ j, 0 < y j}

theorem terminalPositiveCone_open (d : ℕ) : IsOpen (terminalPositiveCone d) := by
  have hset : terminalPositiveCone d = ⋂ j : Fin d, {y : Space d | 0 < y j} := by
    ext y
    simp [terminalPositiveCone]
  rw [hset]
  exact isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (continuous_apply _)

def terminalPositiveExpressionDomain {a d : ℕ} (U : Set (Space a))
    (f : Fin d → CallFreeTerminalExpression a) : Set (Space a) :=
  U ∩ terminalExplicitBranch f ⁻¹' terminalPositiveCone d

theorem terminalPositiveExpressionDomain_open {a d : ℕ} (U : Set (Space a)) (hU : IsOpen U)
    (f : Fin d → CallFreeTerminalExpression a) (hf : ∀ x ∈ U, ∀ j, (f j).RegularAt x) :
    IsOpen (terminalPositiveExpressionDomain U f) := by
  have hcont : ContinuousOn (terminalExplicitBranch f) U := fun x hx =>
    (AnalyticAt.pi fun j => TerminalExpression.analyticAt_eval (f j) (hf x hx j)).continuousAt.continuousWithinAt
  exact hcont.isOpen_inter_preimage hU (terminalPositiveCone_open d)

/-- Positive coordinates are adjoined by equations with identity state
Jacobian. Their strict positivity remains an ambient restriction before
any graph tie is used, so rational powers are regular there even when a
selected positive coordinate tends to zero.
Source: 10-terminal.tex:916–945; 11-counting.tex:724–778. -/
def terminalPositiveExplicitGraph {a d : ℕ} (U : Set (Space a)) (hU : IsOpen U)
    (f : Fin d → CallFreeTerminalExpression a) (hf : ∀ x ∈ U, ∀ j, (f j).RegularAt x) :
    RegularGraph a d := by
  let V := terminalPositiveExpressionDomain U f
  let G := terminalExplicitGraph V (terminalPositiveExpressionDomain_open U hU f hf)
    f (fun x hx => hf x hx.1)
  let W := lastBlockCLM a d ⁻¹' terminalPositiveCone d
  have hW : IsOpen W := (terminalPositiveCone_open d).preimage (lastBlockCLM a d).continuous
  refine { G with
    ambient := G.ambient ∩ W
    ambient_open := G.ambient_open.inter hW
    equation_analytic := G.equation_analytic.mono inter_subset_left
    tied := ?_
    unique := fun x hx y hy hz => G.unique x hx y hy.1 hz }
  intro x hx
  refine ⟨⟨(G.tied x hx).1, ?_⟩, (G.tied x hx).2⟩
  change lastBlockCLM a d (Fin.append x (terminalExplicitBranch f x)) ∈ terminalPositiveCone d
  intro j
  change 0 < Fin.append x (terminalExplicitBranch f x) (j.natAdd a)
  rw [Fin.append_right]
  exact hx.2 j

theorem terminalPositiveExplicitGraph_finite_equations {a d : ℕ} (U : Set (Space a)) (hU : IsOpen U)
    (f : Fin d → CallFreeTerminalExpression a) (hf : ∀ x ∈ U, ∀ j, (f j).RegularAt x)
    (z : Space (a + d)) (hz : z ∈ (terminalPositiveExplicitGraph U hU f hf).ambient) (j : Fin d) :
    (terminalExplicitGraphExpression Fin.elim0 f j).RegularAt z ∧
      (terminalExplicitGraphExpression Fin.elim0 f j).eval z =
        (terminalPositiveExplicitGraph U hU f hf).equation z j := by
  refine ⟨terminalExplicitGraphExpression_regular _ f z j (hf _ hz.1.1 j), ?_⟩
  rw [terminalExplicitGraphExpression_eval]
  rfl

end Hilbert16.RawPackets
