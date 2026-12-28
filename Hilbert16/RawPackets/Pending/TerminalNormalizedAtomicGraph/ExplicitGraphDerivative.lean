import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.MatchingSystems.TerminalCalculus
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.TerminalRecords.TerminalFiniteKernelRegimes
/-! # Independent differentiation along explicit terminal graphs -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.MatchingSystems

def terminalGraphLift {a d : ℕ} (f : Fin d → CallFreeTerminalExpression a)
    (x : Space a) : Space (a + d) := Fin.append x (terminalExplicitBranch f x)

def terminalGraphPartial {a d calls : ℕ} {P : Fin calls → PrimitiveCall (a + d)}
    (f : Fin d → CallFreeTerminalExpression a) (i : Fin a) (e : TerminalExpression P) :
    TerminalExpression P :=
  .add (TerminalExpression.partialDeriv (i.castAdd d) e)
    (terminalSum ((List.finRange d).map fun j =>
      .mul (liftCallFreeTerminal P (Fin.castAddEmb d)
        (TerminalExpression.partialDeriv i (f j)))
        (TerminalExpression.partialDeriv (j.natAdd a) e)))

theorem terminalGraphLift_analytic {a d : ℕ} (f : Fin d → CallFreeTerminalExpression a)
    (x : Space a) (hf : ∀ j, (f j).RegularAt x) : AnalyticAt ℝ (terminalGraphLift f) x := by
  apply AnalyticAt.pi
  intro k
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · have hfun : (fun y : Space a => terminalGraphLift f y (j.castAdd d)) =
        (ContinuousLinearMap.proj j : Space a →L[ℝ] ℝ) := by
      ext y
      exact Fin.append_left _ _ j
    rw [hfun]
    exact (ContinuousLinearMap.proj j : Space a →L[ℝ] ℝ).analyticAt x
  · simpa only [terminalGraphLift, terminalExplicitBranch, Fin.append_right] using
      TerminalExpression.analyticAt_eval (f j) (hf j)

theorem terminalGraphPartial_regular {a d calls : ℕ} {P : Fin calls → PrimitiveCall (a + d)}
    (f : Fin d → CallFreeTerminalExpression a) (i : Fin a) (e : TerminalExpression P)
    (x : Space a) (hf : ∀ j, (f j).RegularAt x) (he : e.RegularAt (terminalGraphLift f x)) :
    (terminalGraphPartial f i e).RegularAt (terminalGraphLift f x) := by
  refine ⟨TerminalExpression.regularAt_partialDeriv e _ he, ?_⟩
  apply (regularAt_terminalSum _ _).mpr
  intro term hterm
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hterm
  refine ⟨(liftCallFreeTerminal_regular _ _ _ _).mpr ?_,
    TerminalExpression.regularAt_partialDeriv e _ he⟩
  have hold : (fun k => terminalGraphLift f x ((Fin.castAddEmb d) k)) = x := by
    ext k
    exact Fin.append_left _ _ k
  rw [hold]
  exact TerminalExpression.regularAt_partialDeriv (f j) i (hf j)

/-- The graph derivative includes every derivative of its internal ordinary
arguments. It differentiates on the original independent domain before any
physical specialization of those arguments.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–767. -/
theorem terminalGraphPartial_eval {a d calls : ℕ} {P : Fin calls → PrimitiveCall (a + d)}
    (f : Fin d → CallFreeTerminalExpression a) (i : Fin a) (e : TerminalExpression P)
    (x : Space a) (hf : ∀ j, (f j).RegularAt x) (he : e.RegularAt (terminalGraphLift f x)) :
    (terminalGraphPartial f i e).eval (terminalGraphLift f x) =
      fderiv ℝ (fun y => e.eval (terminalGraphLift f y)) x (Pi.single i 1) := by
  let γ := terminalGraphLift f
  have hγ := (terminalGraphLift_analytic f x hf).differentiableAt
  have hcomp (k : Fin (a + d)) : DifferentiableAt ℝ (fun y => γ y k) x :=
    (analyticAt_pi_iff.mp (terminalGraphLift_analytic f x hf) k).differentiableAt
  have hdir : fderiv ℝ γ x (Pi.single i 1) =
      Fin.append (Pi.single i 1) (fun j => (TerminalExpression.partialDeriv i (f j)).eval x) := by
    ext k
    rw [Hilbert16.TerminalRecords.fderiv_pi_component γ x (Pi.single i 1) k hcomp]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · have hfun : (fun y => γ y (j.castAdd d)) =
          (ContinuousLinearMap.proj j : Space a →L[ℝ] ℝ) := by
        ext y
        exact Fin.append_left _ _ j
      rw [hfun, ContinuousLinearMap.fderiv]
      rw [Fin.append_left]
      rfl
    · have hfun : (fun y => γ y (j.natAdd a)) = (f j).eval := by
        ext y
        exact Fin.append_right _ _ j
      rw [hfun, ← TerminalExpression.eval_partialDeriv (f j) i (hf j)]
      rw [Fin.append_right]
  have hchain : fderiv ℝ (fun y => e.eval (γ y)) x (Pi.single i 1) =
      fderiv ℝ e.eval (γ x) (Fin.append (Pi.single i 1)
        (fun j => (TerminalExpression.partialDeriv i (f j)).eval x)) := by
    have hc : fderiv ℝ (e.eval ∘ γ) x =
        (fderiv ℝ e.eval (γ x)).comp (fderiv ℝ γ x) :=
      fderiv_comp x (TerminalExpression.analyticAt_eval e he).differentiableAt hγ
    change fderiv ℝ (e.eval ∘ γ) x (Pi.single i 1) = _
    rw [hc, ContinuousLinearMap.comp_apply, hdir]
  have hold : (fun k => γ x ((Fin.castAddEmb d) k)) = x := by
    ext k
    exact Fin.append_left _ _ k
  have heval : (terminalGraphPartial f i e).eval (γ x) =
      (TerminalExpression.partialDeriv (i.castAdd d) e).eval (γ x) +
        ∑ j : Fin d, (TerminalExpression.partialDeriv i (f j)).eval x *
          (TerminalExpression.partialDeriv (j.natAdd a) e).eval (γ x) := by
    change _ + (terminalSum _).eval (γ x) = _
    rw [eval_terminalSum, List.map_map, ← List.ofFn_eq_map, List.sum_ofFn]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    change (liftCallFreeTerminal P (Fin.castAddEmb d)
      (TerminalExpression.partialDeriv i (f j))).eval (γ x) * _ = _
    rw [liftCallFreeTerminal_eval, hold]
  change (terminalGraphPartial f i e).eval (γ x) = _
  rw [heval, hchain, Hilbert16.TerminalRecords.fderiv_expand_single, Fin.sum_univ_add]
  have hepart (k : Fin (a + d)) : (TerminalExpression.partialDeriv k e).eval (γ x) =
      fderiv ℝ e.eval (γ x) (Pi.single k 1) := TerminalExpression.eval_partialDeriv e k he
  simp only [hepart, Fin.append_left, Fin.append_right, smul_eq_mul]
  congr 1
  simp [Pi.single_apply]

end Hilbert16.RawPackets
