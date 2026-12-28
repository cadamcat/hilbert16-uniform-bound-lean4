import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.MatchingSystems.TerminalCalculus
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.TerminalRecords.TerminalFiniteKernelRegimes
/-! # Finite chain rules after explicit extensions of an implicit graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs Hilbert16.MatchingSystems

theorem terminalGraphPartial_regular_ambient {b r calls : ℕ} {P : Fin calls → PrimitiveCall (b + r)}
    (f : Fin r → CallFreeTerminalExpression b) (i : Fin b) (e : TerminalExpression P)
    (z : Space (b + r)) (hf : ∀ j, (f j).RegularAt (firstBlockCLM b r z)) (he : e.RegularAt z) :
    (terminalGraphPartial f i e).RegularAt z := by
  refine ⟨TerminalExpression.regularAt_partialDeriv e _ he, ?_⟩
  apply (regularAt_terminalSum _ _).mpr
  intro term hterm
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hterm
  exact ⟨(liftCallFreeTerminal_regular _ _ _ _).mpr
    (TerminalExpression.regularAt_partialDeriv (f j) i (hf j)),
    TerminalExpression.regularAt_partialDeriv e _ he⟩

def terminalNestedGraphPartial {a d r calls : ℕ} {P : Fin calls → PrimitiveCall ((a + d) + r)}
    (H : Fin a → Fin d → CallFreeTerminalExpression (a + d))
    (f : Fin r → CallFreeTerminalExpression (a + d)) (i : Fin a) (e : TerminalExpression P) :
    TerminalExpression P :=
  .add (terminalGraphPartial f (i.castAdd d) e)
    (terminalSum ((List.finRange d).map fun j =>
      .mul (liftCallFreeTerminal P (Fin.castAddEmb r) (H i j))
        (terminalGraphPartial f (j.natAdd a) e)))

theorem terminalNestedGraphPartial_regular {a d r calls : ℕ} {P : Fin calls → PrimitiveCall ((a + d) + r)}
    (H : Fin a → Fin d → CallFreeTerminalExpression (a + d))
    (f : Fin r → CallFreeTerminalExpression (a + d)) (i : Fin a) (e : TerminalExpression P)
    (z : Space ((a + d) + r)) (hH : ∀ j, (H i j).RegularAt (firstBlockCLM (a + d) r z))
    (hf : ∀ j, (f j).RegularAt (firstBlockCLM (a + d) r z)) (he : e.RegularAt z) :
    (terminalNestedGraphPartial H f i e).RegularAt z := by
  refine ⟨terminalGraphPartial_regular_ambient f _ e z hf he, ?_⟩
  apply (regularAt_terminalSum _ _).mpr
  intro term hterm
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hterm
  exact ⟨(liftCallFreeTerminal_regular _ _ _ _).mpr (hH j),
    terminalGraphPartial_regular_ambient f _ e z hf he⟩

/-- An explicit extension retains both the old implicit branch terms
and every new explicit-coordinate chain term. Differentiation is on the
original open independent arguments, before the graph equations are used.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778. -/
theorem terminalNestedGraphPartial_eval {a d r calls : ℕ} {P : Fin calls → PrimitiveCall ((a + d) + r)}
    (g : Space a → Space d) (H : Fin a → Fin d → CallFreeTerminalExpression (a + d))
    (f : Fin r → CallFreeTerminalExpression (a + d)) (i : Fin a) (e : TerminalExpression P)
    (x : Space a) (hg : AnalyticAt ℝ g x)
    (hH : ∀ j, (H i j).eval (terminalBranchLift g x) = fderiv ℝ g x (Pi.single i 1) j)
    (hf : ∀ j, (f j).RegularAt (terminalBranchLift g x))
    (he : e.RegularAt (terminalGraphLift f (terminalBranchLift g x))) :
    (terminalNestedGraphPartial H f i e).eval (terminalGraphLift f (terminalBranchLift g x)) =
      fderiv ℝ (fun y => e.eval (terminalGraphLift f (terminalBranchLift g y))) x (Pi.single i 1) := by
  let γ := terminalBranchLift g
  let F := fun z => e.eval (terminalGraphLift f z)
  have hF : AnalyticAt ℝ F (γ x) :=
    (TerminalExpression.analyticAt_eval e he).comp (terminalGraphLift_analytic f _ hf)
  have hchain : fderiv ℝ (fun y => F (γ y)) x (Pi.single i 1) =
      fderiv ℝ F (γ x) (Fin.append (Pi.single i 1) (fderiv ℝ g x (Pi.single i 1))) := by
    change fderiv ℝ (F ∘ γ) x (Pi.single i 1) = _
    rw [fderiv_comp x hF.differentiableAt (terminalBranchLift_analytic g x hg).differentiableAt,
      ContinuousLinearMap.comp_apply, terminalBranchLift_direction g x _ hg]
  have hfirst : (fun k => terminalGraphLift f (γ x) ((Fin.castAddEmb r) k)) = γ x := by
    ext k
    exact Fin.append_left _ _ k
  have heval : (terminalNestedGraphPartial H f i e).eval (terminalGraphLift f (γ x)) =
      fderiv ℝ F (γ x) (Pi.single (i.castAdd d) 1) +
        ∑ j : Fin d, fderiv ℝ g x (Pi.single i 1) j * fderiv ℝ F (γ x) (Pi.single (j.natAdd a) 1) := by
    change (terminalGraphPartial f (i.castAdd d) e).eval _ + (terminalSum _).eval _ = _
    rw [terminalGraphPartial_eval f _ e _ hf he, eval_terminalSum, List.map_map,
      ← List.ofFn_eq_map, List.sum_ofFn]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    change (liftCallFreeTerminal P (Fin.castAddEmb r) (H i j)).eval _ *
      (terminalGraphPartial f (j.natAdd a) e).eval _ = _
    rw [liftCallFreeTerminal_eval, hfirst, hH j, terminalGraphPartial_eval f _ e _ hf he]
  change (terminalNestedGraphPartial H f i e).eval (terminalGraphLift f (γ x)) = _
  rw [heval, hchain]
  conv_rhs => rw [Hilbert16.TerminalRecords.fderiv_expand_single, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, smul_eq_mul]
  congr 1
  simp [Pi.single_apply]

end Hilbert16.RawPackets
