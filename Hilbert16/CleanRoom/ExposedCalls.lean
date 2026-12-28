import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.ArithmeticAtoms
import Hilbert16.CleanRoom.Collected
import Hilbert16.CleanRoom.CollectedOrder
import Hilbert16.CleanRoom.CollectedPlan
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.MatchedSublist
import Hilbert16.CleanRoom.StoredFactors
/-! # The calls after the exact expansion of monomial slots

The argument expressions can change when a monomial name
is expanded. The operation, domain and number of arguments
are unchanged. Repeating the expansion has no further effect.
Source: `05-elimination.tex:264–281,283–293,310–317,452–461`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k d : ℕ} (known : ℕ → Option (Space m))

def AnalyticCall.expose (op : AnalyticCall d n m k) : AnalyticCall d n m k :=
  ⟨op.arity, op.eval, op.room, fun j => (op.args j).expose known⟩

theorem AnalyticCall.expose_twice (op : AnalyticCall d n m k) :
    (op.expose known).expose known = op.expose known := by
  simp [expose, PacketFormula.expose_twice]

theorem PacketFormula.calls_expose (f : PacketFormula d n m k) :
    (f.expose known).calls = f.calls.map (AnalyticCall.expose known) := by
  induction f with
  | base i => rw [expose]; split <;> rfl
  | analytic s G O fs ih =>
    simp only [calls, expose, List.map_append, List.map_flatten, List.map_ofFn,
      Function.comp_def, ih, List.map_cons, List.map_nil]
    rfl
  | _ => simp [expose, calls, List.map_append, *]

theorem PacketFormula.calls_distributed {β : Type} {r : AnalyticCall d n m k → β → Prop}
    (f : PacketFormula d n m k) {ys : List β}
    (calls : matchedSublist r (f.expose known).collected.calls ys)
    (exposed : ∀ a b, r (a.expose known) b → r a b) :
    matchedSublist r f.calls ys := by
  have before := calls.smaller (f.expose known).calls_collected
  rw [calls_expose] at before
  exact before.unmap_left exposed

#print axioms AnalyticCall.expose_twice
#print axioms PacketFormula.calls_expose
#print axioms PacketFormula.calls_distributed

end Hilbert16.CleanRoom
