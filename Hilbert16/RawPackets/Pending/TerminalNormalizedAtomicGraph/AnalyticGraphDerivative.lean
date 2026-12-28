import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.MatchingSystems.TerminalCalculus
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitGraphDerivative
import Hilbert16.TerminalRecords.TerminalFiniteKernelRegimes
/-! # Finite chain rules along analytic implicit graph branches -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.MatchingSystems

def terminalBranchLift {a d : ℕ} (g : Space a → Space d) (x : Space a) : Space (a + d) :=
  Fin.append x (g x)

theorem terminalBranchLift_analytic {a d : ℕ} (g : Space a → Space d)
    (x : Space a) (hg : AnalyticAt ℝ g x) : AnalyticAt ℝ (terminalBranchLift g) x := by
  apply AnalyticAt.pi
  intro k
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · have hfun : (fun y => terminalBranchLift g y (j.castAdd d)) =
        (ContinuousLinearMap.proj j : Space a →L[ℝ] ℝ) := funext fun y => Fin.append_left _ _ j
    rw [hfun]
    exact (ContinuousLinearMap.proj j : Space a →L[ℝ] ℝ).analyticAt x
  · have hfun : (fun y => terminalBranchLift g y (j.natAdd a)) = fun y => g y j :=
      funext fun y => Fin.append_right _ _ j
    rw [hfun]
    exact ((ContinuousLinearMap.proj j : Space d →L[ℝ] ℝ).analyticAt _).comp hg

theorem terminalBranchLift_direction {a d : ℕ} (g : Space a → Space d)
    (x v : Space a) (hg : AnalyticAt ℝ g x) :
    fderiv ℝ (terminalBranchLift g) x v = Fin.append v (fderiv ℝ g x v) := by
  have hcomp (k : Fin (a + d)) : DifferentiableAt ℝ (fun y => terminalBranchLift g y k) x :=
    (analyticAt_pi_iff.mp (terminalBranchLift_analytic g x hg) k).differentiableAt
  ext k
  rw [Hilbert16.TerminalRecords.fderiv_pi_component _ x v k hcomp]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · have hfun : (fun y => terminalBranchLift g y (j.castAdd d)) =
        (ContinuousLinearMap.proj j : Space a →L[ℝ] ℝ) := funext fun y => Fin.append_left _ _ j
    rw [hfun, ContinuousLinearMap.fderiv, Fin.append_left]
    rfl
  · have hfun : (fun y => terminalBranchLift g y (j.natAdd a)) = fun y => g y j :=
      funext fun y => Fin.append_right _ _ j
    rw [hfun, Fin.append_right]
    exact (Hilbert16.TerminalRecords.fderiv_pi_component g x v j
      (fun j => (analyticAt_pi_iff.mp hg j).differentiableAt)).symm

def terminalBranchPartial {a d calls : ℕ} {P : Fin calls → PrimitiveCall (a + d)}
    (H : Fin a → Fin d → TerminalExpression P) (i : Fin a) (e : TerminalExpression P) : TerminalExpression P :=
  .add (TerminalExpression.partialDeriv (i.castAdd d) e)
    (terminalSum ((List.finRange d).map fun j =>
      .mul (H i j) (TerminalExpression.partialDeriv (j.natAdd a) e)))

theorem terminalBranchPartial_regular {a d calls : ℕ} {P : Fin calls → PrimitiveCall (a + d)}
    (H : Fin a → Fin d → TerminalExpression P) (i : Fin a) (e : TerminalExpression P)
    (z : Space (a + d)) (hH : ∀ j, (H i j).RegularAt z) (he : e.RegularAt z) :
    (terminalBranchPartial H i e).RegularAt z := by
  refine ⟨TerminalExpression.regularAt_partialDeriv e _ he, ?_⟩
  apply (regularAt_terminalSum _ _).mpr
  intro term hterm
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hterm
  exact ⟨hH j, TerminalExpression.regularAt_partialDeriv e _ he⟩

/-- Analytic implicit branches obey the finite chain rule once their
first derivatives have finite expressions. Every old independent
coordinate and every internal graph derivative contributes a term.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778. -/
theorem terminalBranchPartial_eval {a d calls : ℕ} {P : Fin calls → PrimitiveCall (a + d)}
    (g : Space a → Space d) (H : Fin a → Fin d → TerminalExpression P)
    (i : Fin a) (e : TerminalExpression P) (x : Space a) (hg : AnalyticAt ℝ g x)
    (hH : ∀ j, (H i j).eval (terminalBranchLift g x) = fderiv ℝ g x (Pi.single i 1) j)
    (he : e.RegularAt (terminalBranchLift g x)) :
    (terminalBranchPartial H i e).eval (terminalBranchLift g x) =
      fderiv ℝ (fun y => e.eval (terminalBranchLift g y)) x (Pi.single i 1) := by
  let γ := terminalBranchLift g
  have hchain : fderiv ℝ (fun y => e.eval (γ y)) x (Pi.single i 1) =
      fderiv ℝ e.eval (γ x) (Fin.append (Pi.single i 1) (fderiv ℝ g x (Pi.single i 1))) := by
    have hc := fderiv_comp x (TerminalExpression.analyticAt_eval e he).differentiableAt
      (terminalBranchLift_analytic g x hg).differentiableAt
    change fderiv ℝ (e.eval ∘ γ) x (Pi.single i 1) = _
    rw [hc, ContinuousLinearMap.comp_apply, terminalBranchLift_direction g x _ hg]
  have heval : (terminalBranchPartial H i e).eval (γ x) =
      (TerminalExpression.partialDeriv (i.castAdd d) e).eval (γ x) +
        ∑ j : Fin d, (H i j).eval (γ x) * (TerminalExpression.partialDeriv (j.natAdd a) e).eval (γ x) := by
    change _ + (terminalSum _).eval (γ x) = _
    rw [eval_terminalSum, List.map_map, ← List.ofFn_eq_map, List.sum_ofFn]
    rfl
  rw [heval, hchain, Hilbert16.TerminalRecords.fderiv_expand_single, Fin.sum_univ_add]
  have hepart (k : Fin (a + d)) : (TerminalExpression.partialDeriv k e).eval (γ x) =
      fderiv ℝ e.eval (γ x) (Pi.single k 1) := TerminalExpression.eval_partialDeriv e k he
  have hH' (j : Fin d) : (H i j).eval (γ x) = fderiv ℝ g x (Pi.single i 1) j := hH j
  simp only [hepart, hH', Fin.append_left, Fin.append_right, smul_eq_mul]
  congr 1
  simp [Pi.single_apply]

end Hilbert16.RawPackets
