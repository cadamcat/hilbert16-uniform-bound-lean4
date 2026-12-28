import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.PacketDesign.Pending.IndependentJetCongr
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphDerivative
/-! # Every finite independent derivative on an analytic implicit graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

def terminalBranchJet {a d calls : ℕ} {P : Fin calls → PrimitiveCall (a + d)}
    (H : Fin a → Fin d → TerminalExpression P) : List (Fin a) → TerminalExpression P → TerminalExpression P
  | [], e => e
  | i :: word, e => terminalBranchPartial H i (terminalBranchJet H word e)

theorem terminalBranchJet_regular {a d calls : ℕ} {P : Fin calls → PrimitiveCall (a + d)}
    (H : Fin a → Fin d → TerminalExpression P) (word : List (Fin a)) (e : TerminalExpression P)
    (z : Space (a + d)) (hH : ∀ i j, (H i j).RegularAt z) (he : e.RegularAt z) :
    (terminalBranchJet H word e).RegularAt z := by
  induction word with
  | nil => exact he
  | cons i rest ih => exact terminalBranchPartial_regular H i _ z (hH i) ih

/-- Repeated differentiation keeps the full implicit graph chain rule
at every order on the original open independent argument domain.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778. -/
theorem terminalBranchJet_eval {a d calls : ℕ} {P : Fin calls → PrimitiveCall (a + d)}
    (g : Space a → Space d) (H : Fin a → Fin d → TerminalExpression P)
    (word : List (Fin a)) (e : TerminalExpression P) (U : Set (Space a)) (hU : IsOpen U)
    (hg : AnalyticOnNhd ℝ g U) (hHreg : ∀ x ∈ U, ∀ i j, (H i j).RegularAt (terminalBranchLift g x))
    (hH : ∀ x ∈ U, ∀ i j, (H i j).eval (terminalBranchLift g x) = fderiv ℝ g x (Pi.single i 1) j)
    (he : ∀ x ∈ U, e.RegularAt (terminalBranchLift g x)) :
    ∀ x ∈ U, (terminalBranchJet H word e).eval (terminalBranchLift g x) =
      independentJet word (fun y => e.eval (terminalBranchLift g y)) x := by
  induction word with
  | nil => intro x hx; rfl
  | cons i rest ih =>
      intro x hx
      have hnear : (fun y => (terminalBranchJet H rest e).eval (terminalBranchLift g y)) =ᶠ[𝓝 x]
          independentJet rest (fun y => e.eval (terminalBranchLift g y)) :=
        Filter.Eventually.mono (hU.mem_nhds hx) fun y hy => ih y hy
      change (terminalBranchPartial H i (terminalBranchJet H rest e)).eval _ = _
      rw [terminalBranchPartial_eval g H i _ x (hg x hx) (hH x hx i)
        (terminalBranchJet_regular H rest e _ (hHreg x hx) (he x hx)), hnear.fderiv_eq]
      rfl

end Hilbert16.RawPackets
