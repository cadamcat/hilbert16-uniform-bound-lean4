import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.PacketDesign.Pending.IndependentJetCongr
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeExtensionDerivatives
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionStateDerivatives
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallRegimes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteCallSources
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.TransferStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.TransferStateGraphDefs
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Concrete plans on the next transfer state

The state graph extends each local-transfer call by one coordinate.
The extension keeps the primitive, so the concrete plan is unchanged
and the stored family is that extension.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778,838–871;
04-calculus.tex:95–158.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.Graphs
open scoped Topology

theorem terminal_transfer_state_graph_concrete_calls {a old r calls : ℕ}
    (original : RegularGraph a old)
    (H₀ : Fin a → Fin old → CallFreeTerminalExpression (a + old))
    (hHreg : ∀ z ∈ original.ambient, ∀ i j, (H₀ i j).RegularAt z)
    (hH : ∀ x ∈ original.base, ∀ i j, (H₀ i j).eval (Fin.append x (original.branch x)) =
      fderiv ℝ original.branch x (Pi.single i 1) j)
    (U : Set (Space a)) (hsub : U ⊆ original.base) (value : Space a → ℝ)
    (sequence : ℕ → Space a)
    (f : Fin r → CallFreeTerminalExpression (a + old))
    (G : RegularGraph a (old + r))
    (P : Fin calls → PrimitiveCall (a + (old + r)))
    (E : Fin (old + r) → TerminalExpression P)
    (e : TerminalExpression P)
    (hbase : G.base = U)
    (hbranch : ∀ x, G.branch x = Fin.append (original.branch x)
      (terminalExplicitBranch f (Fin.append x (original.branch x))))
    (hamb : ∀ z ∈ G.ambient, terminalExtensionOldProjection a old r z ∈ original.ambient ∧
      ∀ j, (f j).RegularAt (terminalExtensionOldProjection a old r z))
    (hE : ∀ z ∈ G.ambient, ∀ j, (E j).RegularAt z ∧ (E j).eval z = G.equation z j)
    (hP : ∀ z ∈ G.ambient, ∀ j, (P j).arguments z ∈ (P j).primitive.kernel.domain)
    (_oldjet : List (Fin a) → TerminalExpression P)
    (hreg : ∀ z ∈ G.ambient, e.RegularAt z ∧ ∀ word, (_oldjet word).RegularAt z)
    (hid : ∀ x ∈ U, e.eval (Fin.append x (G.branch x)) = value x)
    (hsrc : ∀ j, PrimitiveLibraryConcretePlanSources (P j).primitive.library)
    (regimes : ∀ j, Nonempty (TerminalCallSequenceRegime (P j)
      (fun n => Fin.append (sequence n) (G.branch (sequence n))))) :
    ∃ (T : RegularGraph a ((old + r) + 1))
      (P' : Fin calls → PrimitiveCall (a + ((old + r) + 1)))
      (E' : Fin ((old + r) + 1) → TerminalExpression P')
      (H' : Fin a → Fin ((old + r) + 1) → TerminalExpression P')
      (jet' : List (Fin a) → TerminalExpression P'),
      P' = (fun j => terminalExtendCall 1 (P j)) ∧
      (∀ j, PrimitiveLibraryConcretePlanSources (P' j).primitive.library) ∧
      T.base = U ∧
      (∀ x, firstBlockCLM (old + r) 1 (T.branch x) = Fin.append (original.branch x)
        (terminalExplicitBranch f (Fin.append x (original.branch x)))) ∧
      (∀ z ∈ T.ambient,
        let p := terminalExtensionOldProjection a old r (terminalExtensionOldProjection a (old + r) 1 z)
        p ∈ original.ambient ∧ ∀ j, (f j).RegularAt p) ∧
      (∀ z ∈ T.ambient, ∀ j, (E' j).RegularAt z ∧ (E' j).eval z = T.equation z j) ∧
      (∀ z ∈ T.ambient, ∀ j, (P' j).arguments z ∈ (P' j).primitive.kernel.domain) ∧
      (∀ z ∈ T.ambient, ∀ i j, (H' i j).RegularAt z) ∧
      (∀ x ∈ U, ∀ i j, (H' i j).eval (Fin.append x (T.branch x)) = fderiv ℝ T.branch x (Pi.single i 1) j) ∧
      (∀ x ∈ U, lastBlockCLM (old + r) 1 (T.branch x) 0 = value x) ∧
      (∀ z ∈ T.ambient, ∀ word, (jet' word).RegularAt z) ∧
      (∀ word x, x ∈ U → (jet' word).eval (Fin.append x (T.branch x)) = independentJet word value x) ∧
      (∀ j, PrimitiveLibraryChartCohortSources (P' j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (P' j)
        (fun n => Fin.append (sequence n) (T.branch (sequence n)))) := by
  let Hfree := terminalCallFreeExtensionPartials H₀ f
  let H := fun i j => liftCallFreeTerminal P (Function.Embedding.refl _) (Hfree i j)
  have hHfree (z : Space (a + (old + r))) (hz : z ∈ G.ambient) : ∀ i j, (Hfree i j).RegularAt z :=
    terminalCallFreeExtensionPartials_regular H₀ f z (hHreg _ (hamb z hz).1) (hamb z hz).2
  have hHfull (z : Space (a + (old + r))) (hz : z ∈ G.ambient) : ∀ i j, (H i j).RegularAt z :=
    fun i j => (liftCallFreeTerminal_regular _ _ _ _).mpr (hHfree z hz i j)
  have hHderiv (x : Space a) (hx : x ∈ G.base) (i : Fin a) (j : Fin (old + r)) :
      (H i j).eval (Fin.append x (G.branch x)) = fderiv ℝ G.branch x (Pi.single i 1) j := by
    have hxo : x ∈ original.base := hsub (by rwa [← hbase])
    rw [liftCallFreeTerminal_eval]
    exact terminalCallFreeExtensionPartials_derivative original G H₀ f hbranch hx hxo
      (by
        have h := (hamb _ (G.tied x hx).1).2
        rw [hbranch, terminalExtensionOldProjection_append] at h
        exact h) (hH x hxo) i j
  let F := fun _ : Fin 1 => e
  have hF : ∀ z ∈ G.ambient, ∀ j, (F j).RegularAt z := fun z hz _ => (hreg z hz).1
  let T := terminalExpressionGraphExtension G F hF
  let P' := fun j => terminalExtendCall 1 (P j)
  let H' := terminalStateBranchPartials H F
  let output : TerminalExpression P' := terminalStateCoordinate P' (0 : Fin 1)
  let jet := fun word => terminalBranchJet H' word output
  have hTbase : T.base = U := hbase
  have hTbranch (x : Space a) : T.branch x = Fin.append (G.branch x)
      (fun _ : Fin 1 => e.eval (Fin.append x (G.branch x))) := rfl
  have hproject (x : Space a) : terminalExtensionOldProjection a (old + r) 1 (Fin.append x (T.branch x)) =
      Fin.append x (G.branch x) := by rw [hTbranch, terminalExtensionOldProjection_append]
  have hTreg (z : Space (a + ((old + r) + 1))) (hz : z ∈ T.ambient) : ∀ i j, (H' i j).RegularAt z :=
    terminalStateBranchPartials_regular H F z (hHfull _ hz) (hF _ hz)
  have hTderiv (x : Space a) (hx : x ∈ T.base) (i : Fin a) (j : Fin ((old + r) + 1)) :
      (H' i j).eval (Fin.append x (T.branch x)) = fderiv ℝ T.branch x (Pi.single i 1) j :=
    terminalStateBranchPartials_derivative G H hHderiv F hF hx i j
  have hout (x : Space a) (hx : x ∈ U) : output.eval (Fin.append x (T.branch x)) = value x := by
    rw [terminalStateCoordinate_eval, hTbranch, terminalExtensionNewProjection_append]
    exact hid x hx
  refine ⟨T, P', terminalStateEquationExpressions E F, H', jet, rfl, fun j => concretePlan_extendCall 1 (P j) (hsrc j), hTbase, ?_, ?_, ?_, ?_, hTreg, ?_, ?_, ?_, ?_, fun j => (hsrc j).cohortSources, ?_⟩
  · intro x
    rw [hTbranch, terminal_firstBlock_append]
    exact hbranch x
  · intro z hz
    exact hamb _ hz
  · exact terminalStateEquationExpressions_finite G E hE F hF
  · intro z hz j
    rw [terminalExtendCall_arguments]
    exact hP _ hz j
  · intro x hx
    exact hTderiv x (by rwa [hTbase])
  · intro x hx
    rw [hTbranch, terminal_lastBlock_append]
    exact hid x hx
  · intro z hz word
    exact terminalBranchJet_regular H' word output z (hTreg z hz) trivial
  · intro word x hx
    have h := terminalBranchJet_eval T.branch H' word output T.base T.base_open T.branch_analytic
      (fun y hy => hTreg _ (T.tied y hy).1) hTderiv (fun _ _ => trivial) x (by rwa [hTbase])
    refine h.trans (Hilbert16.PacketDesign.independentJet_congr_of_eventuallyEq word _ _ x ?_)
    exact Eventually.mono ((hTbase ▸ T.base_open).mem_nhds hx) fun y hy => hout y hy
  · intro j
    obtain ⟨regime⟩ := regimes j
    exact ⟨terminalExtendedCallRegime 1 (P j) _ _ (fun n => hproject (sequence n)) regime⟩

end Hilbert16.RawPackets
