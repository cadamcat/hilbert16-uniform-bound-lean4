import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.MatchingSystems.TerminalCalculus
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
/-! # Explicit regular graphs of ordinary terminal operations -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs

def terminalExplicitBranch {a d : ℕ} (f : Fin d → CallFreeTerminalExpression a) :
    Space a → Space d := fun x j => (f j).eval x

/-- An explicit finite graph has identity Jacobian in its new coordinates.
The original open restrictions are retained over its whole ambient domain.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778. -/
def terminalExplicitGraph {a d : ℕ} (U : Set (Space a)) (hU : IsOpen U)
    (f : Fin d → CallFreeTerminalExpression a)
    (hregular : ∀ x ∈ U, ∀ j, (f j).RegularAt x) : RegularGraph a d := by
  let branch := terminalExplicitBranch f
  let first := firstBlockCLM a d
  let last := lastBlockCLM a d
  have hbranch : AnalyticOnNhd ℝ branch U := fun x hx =>
    AnalyticAt.pi fun j => Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval
      (f j) (hregular x hx j)
  have hfirst (x : Space a) (y : Space d) : first (Fin.append x y) = x := by
    ext j
    exact Fin.append_left x y j
  have hlast (x : Space a) (y : Space d) : last (Fin.append x y) = y := by
    ext j
    exact Fin.append_right x y j
  refine {
    base := U
    base_open := hU
    branch := branch
    branch_analytic := hbranch
    equation := fun z => last z - branch (first z)
    ambient := first ⁻¹' U
    ambient_open := hU.preimage first.continuous
    equation_analytic := (last.analyticOnNhd _).sub
      (hbranch.comp (first.analyticOnNhd _) (fun _ hx => hx))
    tied := ?_
    regular := ?_
    unique := ?_ }
  · intro x hx
    exact ⟨by change first (Fin.append x (branch x)) ∈ U; rwa [hfirst],
      by rw [hfirst, hlast, sub_self]⟩
  · intro x hx
    have heq : (fun y => last (Fin.append x y) - branch (first (Fin.append x y))) =
        (fun y : Space d => y - branch x) := funext fun y => by rw [hfirst, hlast]
    rw [heq, (hasFDerivAt_sub_const (𝕜 := ℝ) (x := branch x) (branch x)).fderiv]
    exact Function.bijective_id
  · intro x hx y hy hz
    have heq : y - branch x = 0 := by simpa only [hfirst, hlast] using hz
    exact sub_eq_zero.mp heq

end Hilbert16.RawPackets
