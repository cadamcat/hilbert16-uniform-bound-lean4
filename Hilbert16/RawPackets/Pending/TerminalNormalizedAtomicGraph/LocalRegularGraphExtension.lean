import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionRooms
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.GraphExtensionExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.RegularGraphExtension
/-! # Regular finite graph extensions on actual open argument domains -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs

def terminalRegularGraphOn {a d : ℕ} (G : RegularGraph a d)
    (U : Set (Space a)) (hU : IsOpen U) (hsub : U ⊆ G.base) : RegularGraph a d :=
  { G with
    base := U
    base_open := hU
    branch_analytic := G.branch_analytic.mono hsub
    tied := fun x hx => G.tied x (hsub hx)
    regular := fun x hx => G.regular x (hsub hx)
    unique := fun x hx => G.unique x (hsub hx) }

/-- Regularity is required on the actual branch over an open old domain.
Intersecting the independent ambient with the finite regular loci gives
the full analytic room needed by the triangular extension.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778. -/
def terminalRegularGraphExpressionsWithin {a d r : ℕ} (G : RegularGraph a d)
    (f : Fin r → CallFreeTerminalExpression (a + d))
    (U : Set (Space a)) (hU : IsOpen U) (hsub : U ⊆ G.base)
    (hf : ∀ x ∈ U, ∀ j, (f j).RegularAt (Fin.append x (G.branch x))) : RegularGraph a d :=
  terminalRegularGraphWithin (terminalRegularGraphOn G U hU hsub)
    (⋂ j, {z | (f j).RegularAt z})
    (isOpen_iInter_of_finite fun j => terminalExpression_regular_open (f j))
    (fun x hx => mem_iInter.mpr (hf x hx))

def terminalLocalGraphExtension {a d r : ℕ} (G : RegularGraph a d)
    (f : Fin r → CallFreeTerminalExpression (a + d))
    (U : Set (Space a)) (hU : IsOpen U) (hsub : U ⊆ G.base)
    (hf : ∀ x ∈ U, ∀ j, (f j).RegularAt (Fin.append x (G.branch x))) : RegularGraph a (d + r) :=
  terminalRegularGraphExtension (terminalRegularGraphExpressionsWithin G f U hU hsub hf) f
    (fun z hz j => mem_iInter.mp hz.2 j)

theorem terminalLocalGraphExtension_branch {a d r : ℕ} (G : RegularGraph a d)
    (f : Fin r → CallFreeTerminalExpression (a + d))
    (U : Set (Space a)) (hU : IsOpen U) (hsub : U ⊆ G.base)
    (hf : ∀ x ∈ U, ∀ j, (f j).RegularAt (Fin.append x (G.branch x))) (x : Space a) :
    (terminalLocalGraphExtension G f U hU hsub hf).branch x =
      Fin.append (G.branch x) (terminalExplicitBranch f (Fin.append x (G.branch x))) := rfl

theorem terminalLocalGraphExtension_finite {a d r : ℕ} (G : RegularGraph a d)
    (E : Fin d → CallFreeTerminalExpression (a + d))
    (hE : ∀ z ∈ G.ambient, ∀ j, (E j).RegularAt z ∧ (E j).eval z = G.equation z j)
    (f : Fin r → CallFreeTerminalExpression (a + d))
    (U : Set (Space a)) (hU : IsOpen U) (hsub : U ⊆ G.base)
    (hf : ∀ x ∈ U, ∀ j, (f j).RegularAt (Fin.append x (G.branch x)))
    (z : Space (a + (d + r))) (hz : z ∈ (terminalLocalGraphExtension G f U hU hsub hf).ambient) :
    ∀ j, (terminalExtensionEquationExpressions E f j).RegularAt z ∧
      (terminalExtensionEquationExpressions E f j).eval z =
        (terminalLocalGraphExtension G f U hU hsub hf).equation z j :=
  terminalExtensionEquationExpressions_finite (terminalRegularGraphExpressionsWithin G f U hU hsub hf)
    E (fun z hz => hE z hz.1) f (fun z hz j => mem_iInter.mp hz.2 j) z hz

end Hilbert16.RawPackets
