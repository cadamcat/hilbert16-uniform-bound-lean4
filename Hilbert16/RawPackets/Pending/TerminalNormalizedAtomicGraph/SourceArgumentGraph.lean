import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionStateDerivatives
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.RegularGraphExtension
/-! # Appending admitted source arguments to an actual primitive graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs

variable {a d b calls : ℕ} (G : RegularGraph a d) {P : Fin calls → PrimitiveCall (a + d)}
  (source : PrimitiveCall b) (args : Fin b → TerminalExpression P)
  (hreg : ∀ z ∈ G.ambient, ∀ j, (args j).RegularAt z)
  (hadmit : ∀ x ∈ G.base, source.arguments (fun j => (args j).eval (Fin.append x (G.branch x))) ∈
    source.primitive.kernel.domain)

/-- The appended argument coordinates have their own independent source
restriction. The exact old branch is preserved at every point, while all
admitted branch points remain in the restricted ambient domain.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:742–778. -/
def terminalSourceArgumentGraph : RegularGraph a (d + b) := by
  let T := terminalExpressionGraphExtension G args hreg
  let V := (fun z => source.arguments (terminalExtensionNewProjection a d b z)) ⁻¹' source.primitive.kernel.domain
  have hcont : Continuous (fun z => source.arguments (terminalExtensionNewProjection a d b z)) :=
    continuous_pi fun j => (continuous_apply (source.slot j)).comp (terminalExtensionNewProjection a d b).continuous
  have htied (x : Space a) (hx : x ∈ T.base) : Fin.append x (T.branch x) ∈ V := by
    change source.arguments (terminalExtensionNewProjection a d b _) ∈ source.primitive.kernel.domain
    rw [terminalExpressionGraphExtension_branch, terminalExtensionNewProjection_append]
    exact hadmit x hx
  exact terminalRegularGraphWithin T V (source.primitive.kernel.domain_open.preimage hcont) htied

theorem terminalSourceArgumentGraph_branch (x : Space a) :
    (terminalSourceArgumentGraph G source args hreg hadmit).branch x =
      Fin.append (G.branch x) (fun j => (args j).eval (Fin.append x (G.branch x))) := rfl

theorem terminalSourceArgumentGraph_ambient {z : Space (a + (d + b))}
    (hz : z ∈ (terminalSourceArgumentGraph G source args hreg hadmit).ambient) :
    terminalExtensionOldProjection a d b z ∈ G.ambient ∧
      source.arguments (terminalExtensionNewProjection a d b z) ∈ source.primitive.kernel.domain := hz

def terminalSourceArgumentEquations (E : Fin d → TerminalExpression P) :
    Fin (d + b) → TerminalExpression (terminalAppendedCallFamily P source) :=
  fun j => terminalAppendedCallExpression source (terminalStateEquationExpressions E args j)

theorem terminalSourceArgumentEquations_finite (E : Fin d → TerminalExpression P)
    (hE : ∀ z ∈ G.ambient, ∀ j, (E j).RegularAt z ∧ (E j).eval z = G.equation z j)
    (z : Space (a + (d + b))) (hz : z ∈ (terminalSourceArgumentGraph G source args hreg hadmit).ambient) :
    ∀ j, (terminalSourceArgumentEquations source args E j).RegularAt z ∧
      (terminalSourceArgumentEquations source args E j).eval z =
        (terminalSourceArgumentGraph G source args hreg hadmit).equation z j := by
  intro j
  have h := terminalStateEquationExpressions_finite G E hE args hreg z hz.1 j
  exact ⟨(terminalAppendedCallExpression_regular _ _ _).mpr h.1,
    (terminalAppendedCallExpression_eval _ _ _).trans h.2⟩

def terminalSourceArgumentPartials (H : Fin a → Fin d → TerminalExpression P) :
    Fin a → Fin (d + b) → TerminalExpression (terminalAppendedCallFamily P source) :=
  fun i j => terminalAppendedCallExpression source (terminalStateBranchPartials H args i j)

theorem terminalSourceArgumentPartials_regular (H : Fin a → Fin d → TerminalExpression P)
    (hH : ∀ z ∈ G.ambient, ∀ i j, (H i j).RegularAt z)
    (z : Space (a + (d + b))) (hz : z ∈ (terminalSourceArgumentGraph G source args hreg hadmit).ambient)
    (i : Fin a) (j : Fin (d + b)) : (terminalSourceArgumentPartials source args H i j).RegularAt z :=
  (terminalAppendedCallExpression_regular _ _ _).mpr
    (terminalStateBranchPartials_regular H args z (hH _ hz.1) (hreg _ hz.1) i j)

theorem terminalSourceArgumentPartials_derivative (H : Fin a → Fin d → TerminalExpression P)
    (hH : ∀ x ∈ G.base, ∀ i j, (H i j).eval (Fin.append x (G.branch x)) =
      fderiv ℝ G.branch x (Pi.single i 1) j) {x : Space a} (hx : x ∈ G.base)
    (i : Fin a) (j : Fin (d + b)) :
    (terminalSourceArgumentPartials source args H i j).eval
      (Fin.append x ((terminalSourceArgumentGraph G source args hreg hadmit).branch x)) =
        fderiv ℝ (terminalSourceArgumentGraph G source args hreg hadmit).branch x (Pi.single i 1) j := by
  rw [terminalSourceArgumentPartials, terminalAppendedCallExpression_eval]
  exact terminalStateBranchPartials_derivative G H hH args hreg hx i j

theorem terminalSourceArgumentGraph_calls_admitted
    (hP : ∀ z ∈ G.ambient, ∀ j, (P j).arguments z ∈ (P j).primitive.kernel.domain)
    (z : Space (a + (d + b))) (hz : z ∈ (terminalSourceArgumentGraph G source args hreg hadmit).ambient) :
    ∀ j, (terminalAppendedCallFamily P source j).arguments z ∈
      (terminalAppendedCallFamily P source j).primitive.kernel.domain := by
  intro j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · rw [terminalAppendedCallFamily_old, terminalExtendCall_arguments]
    exact hP _ hz.1 k
  · rw [terminalAppendedCallFamily_new, terminalNewArgumentCall_arguments]
    exact hz.2

end Hilbert16.RawPackets
