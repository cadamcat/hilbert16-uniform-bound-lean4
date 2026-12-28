import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.MatchingSystems.TerminalCalculus
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LocalRegularGraphExtension
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.SourceArgumentGraphRegimes
/-! # The open old domain where an actual source call is admitted -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs Hilbert16.MatchingSystems

variable {a d b calls : ℕ} (G : RegularGraph a d) {P : Fin calls → PrimitiveCall (a+d)}
  (source : PrimitiveCall b) (args : Fin b → TerminalExpression P)
  (hreg : ∀ z ∈ G.ambient, ∀ j, (args j).RegularAt z)

def terminalAdmittedSourceBase : Set (Space a) :=
  G.base ∩ (fun x => source.arguments (fun j => (args j).eval (Fin.append x (G.branch x)))) ⁻¹'
    source.primitive.kernel.domain

include hreg in
theorem terminalAdmittedSourceBase_open : IsOpen (terminalAdmittedSourceBase G source args) := by
  have hargs : ContinuousOn
      (fun x => source.arguments (fun j => (args j).eval (Fin.append x (G.branch x)))) G.base := by
    intro x hx
    have hmap : AnalyticAt ℝ (fun y => Fin.append y (G.branch y)) x :=
      terminalAppend_analytic _ _ x analyticAt_id (G.branch_analytic x hx)
    have hpack : AnalyticAt ℝ
        (fun y : Space a => fun j : Fin b => (args j).eval (Fin.append y (G.branch y))) x :=
      AnalyticAt.pi fun j =>
        (TerminalExpression.analyticAt_eval (args j) (hreg _ (G.tied x hx).1 j)).comp
          (f := fun y : Space a => Fin.append y (G.branch y)) hmap
    have hsource : Continuous source.arguments := continuous_pi fun j => continuous_apply (source.slot j)
    exact (hsource.continuousAt.comp hpack.continuousAt).continuousWithinAt
  exact hargs.isOpen_inter_preimage G.base_open source.primitive.kernel.domain_open

/-- Admission is imposed on the open original argument domain using the
actual analytic graph branch. It introduces no new premise about that
branch. Source: 10-terminal.tex:890–945,973–1029;
11-counting.tex:742–778. -/
def terminalAdmittedSourceGraph : RegularGraph a d :=
  terminalRegularGraphOn G (terminalAdmittedSourceBase G source args)
    (terminalAdmittedSourceBase_open G source args hreg) (fun _ hx => hx.1)

theorem terminalAdmittedSourceGraph_admitted {x : Space a}
    (hx : x ∈ (terminalAdmittedSourceGraph G source args hreg).base) :
    source.arguments (fun j => (args j).eval
      (Fin.append x ((terminalAdmittedSourceGraph G source args hreg).branch x))) ∈
        source.primitive.kernel.domain := hx.2

end Hilbert16.RawPackets
