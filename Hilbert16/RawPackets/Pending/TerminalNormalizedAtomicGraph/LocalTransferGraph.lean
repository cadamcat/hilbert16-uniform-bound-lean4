import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.PacketDesign.Pending.IndependentJetCongr
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.GeneralGraphFlattening
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.GraphExtensionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.GraphExtensionExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LocalRegularGraphExtension
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.NestedGraphJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.RegularGraphExtension
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Finite source-backed transfer expressions on one regular graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.Graphs
open scoped Topology

def TerminalLocalTransferGraph {a old : ℕ} (original : RegularGraph a old)
    (U : Set (Space a)) (value : Space a → ℝ)
    (sequence : ℕ → Space a) : Prop :=
  ∃ (r calls : ℕ) (f : Fin r → CallFreeTerminalExpression (a + old))
    (G : RegularGraph a (old + r)) (P : Fin calls → PrimitiveCall (a + (old + r)))
    (E : Fin (old + r) → TerminalExpression P) (e : TerminalExpression P)
    (jet : List (Fin a) → TerminalExpression P),
    G.base = U ∧
    (∀ x, G.branch x = Fin.append (original.branch x)
      (terminalExplicitBranch f (Fin.append x (original.branch x)))) ∧
    (∀ z ∈ G.ambient, terminalExtensionOldProjection a old r z ∈ original.ambient ∧
      ∀ j, (f j).RegularAt (terminalExtensionOldProjection a old r z)) ∧
    (∀ z ∈ G.ambient, ∀ j, (E j).RegularAt z ∧ (E j).eval z = G.equation z j) ∧
    (∀ z ∈ G.ambient, ∀ j, (P j).arguments z ∈ (P j).primitive.kernel.domain) ∧
    (∀ z ∈ G.ambient, e.RegularAt z ∧ ∀ word, (jet word).RegularAt z) ∧
    (∀ x ∈ U, e.eval (Fin.append x (G.branch x)) = value x) ∧
    (∀ word x, x ∈ U → (jet word).eval (Fin.append x (G.branch x)) = independentJet word value x) ∧
    (∀ j, PrimitiveLibraryChartCohortSources (P j).primitive.library) ∧
    ∀ j, Nonempty (TerminalCallSequenceRegime (P j) (fun n => Fin.append (sequence n) (G.branch (sequence n))))

theorem terminalLocalGraphExtension_flatten {a d r : ℕ} (G : RegularGraph a d)
    (f : Fin r → CallFreeTerminalExpression (a + d))
    (U : Set (Space a)) (hU : IsOpen U) (hsub : U ⊆ G.base)
    (hf : ∀ x ∈ U, ∀ j, (f j).RegularAt (Fin.append x (G.branch x))) (x : Space a) :
    terminalFlattenCoordinates a d r (Fin.append x ((terminalLocalGraphExtension G f U hU hsub hf).branch x)) =
      terminalGraphLift f (terminalBranchLift G.branch x) := by
  rw [terminalLocalGraphExtension_branch, terminalFlattenCoordinates_append]
  rfl

/-- Finite equations, independent primitive restrictions and every old
derivative are retained on one extended graph. The derivative expressions
are transported with their actual calls and use all implicit chain terms.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778,838–871. -/
theorem terminal_local_transfer_graph {a d r calls : ℕ} (G : RegularGraph a d)
    (E : Fin d → CallFreeTerminalExpression (a + d))
    (hE : ∀ z ∈ G.ambient, ∀ j, (E j).RegularAt z ∧ (E j).eval z = G.equation z j)
    (H : Fin a → Fin d → CallFreeTerminalExpression (a + d))
    (hHreg : ∀ z ∈ G.ambient, ∀ i j, (H i j).RegularAt z)
    (hH : ∀ x ∈ G.base, ∀ i j, (H i j).eval (Fin.append x (G.branch x)) =
      fderiv ℝ G.branch x (Pi.single i 1) j)
    (f : Fin r → CallFreeTerminalExpression (a + d))
    (U : Set (Space a)) (hU : IsOpen U) (hsub : U ⊆ G.base)
    (hf : ∀ x ∈ U, ∀ j, (f j).RegularAt (Fin.append x (G.branch x)))
    (V : Set (Space (a + (d + r)))) (hV : IsOpen V)
    (htied : ∀ x ∈ U, Fin.append x ((terminalLocalGraphExtension G f U hU hsub hf).branch x) ∈ V)
    (P : Fin calls → PrimitiveCall ((a + d) + r)) (e : TerminalExpression P)
    (he : ∀ z ∈ (terminalRegularGraphWithin (terminalLocalGraphExtension G f U hU hsub hf) V hV htied).ambient,
      e.RegularAt (terminalFlattenCoordinates a d r z))
    (hp : ∀ z ∈ (terminalRegularGraphWithin (terminalLocalGraphExtension G f U hU hsub hf) V hV htied).ambient,
      ∀ j, (terminalFlattenCall (P j)).arguments z ∈ (P j).primitive.kernel.domain)
    (value : Space a → ℝ)
    (hid : ∀ x ∈ U, e.eval (terminalGraphLift f (terminalBranchLift G.branch x)) = value x)
    (sequence : ℕ → Space a)
    (sources : ∀ j, PrimitiveLibraryChartCohortSources (P j).primitive.library)
    (regimes : ∀ j, Nonempty (TerminalCallSequenceRegime (terminalFlattenCall (P j))
      (fun n => Fin.append (sequence n) ((terminalLocalGraphExtension G f U hU hsub hf).branch (sequence n))))) :
    TerminalLocalTransferGraph G U value sequence := by
  let T := terminalRegularGraphWithin (terminalLocalGraphExtension G f U hU hsub hf) V hV htied
  let P' := fun j => terminalFlattenCall (P j)
  let E' := fun j => liftCallFreeTerminal P' (Function.Embedding.refl _)
    (terminalExtensionEquationExpressions E f j)
  let jet := fun word => terminalFlattenGeneralExpression (terminalNestedGraphJet H f word e)
  have hflat (x : Space a) : terminalFlattenCoordinates a d r (Fin.append x (T.branch x)) =
      terminalGraphLift f (terminalBranchLift G.branch x) := terminalLocalGraphExtension_flatten G f U hU hsub hf x
  have hebranch (x : Space a) (hx : x ∈ U) :
      e.RegularAt (terminalGraphLift f (terminalBranchLift G.branch x)) := by
    rw [← hflat]
    exact he _ (T.tied x hx).1
  refine ⟨r, calls, f, T, P', E', terminalFlattenGeneralExpression e, jet, rfl, ?_, ?_, ?_, hp, ?_, ?_, ?_, sources, regimes⟩
  · exact terminalLocalGraphExtension_branch G f U hU hsub hf
  · intro z hz
    exact ⟨hz.1.1, fun j => mem_iInter.mp hz.1.2 j⟩
  · intro z hz j
    have h := terminalLocalGraphExtension_finite G E hE f U hU hsub hf z hz.1 j
    refine ⟨?_, ?_⟩
    · exact (liftCallFreeTerminal_regular _ _ _ _).mpr h.1
    · change (liftCallFreeTerminal P' (Function.Embedding.refl _) _).eval z = _
      rw [liftCallFreeTerminal_eval]
      exact h.2
  · intro z hz
    refine ⟨(terminalFlattenGeneralExpression_regular _ _).mpr (he z hz), ?_⟩
    intro word
    apply (terminalFlattenGeneralExpression_regular _ _).mpr
    apply terminalNestedGraphJet_regular H f word e
    · rw [terminalFlattenCoordinates_first]
      exact hHreg _ hz.1.1
    · rw [terminalFlattenCoordinates_first]
      exact fun j => mem_iInter.mp hz.1.2 j
    · exact he z hz
  · intro x hx
    rw [terminalFlattenGeneralExpression_eval, hflat]
    exact hid x hx
  · intro word x hx
    rw [terminalFlattenGeneralExpression_eval, hflat]
    have hj := terminalNestedGraphJet_eval G.branch H f word e U hU (G.branch_analytic.mono hsub)
      (fun y hy => hHreg _ (G.tied y (hsub hy)).1)
      (fun y hy => hH y (hsub hy)) hf hebranch x hx
    refine hj.trans (Hilbert16.PacketDesign.independentJet_congr_of_eventuallyEq word _ _ x ?_)
    exact Filter.Eventually.mono (hU.mem_nhds hx) fun y hy => hid y hy

end Hilbert16.RawPackets
