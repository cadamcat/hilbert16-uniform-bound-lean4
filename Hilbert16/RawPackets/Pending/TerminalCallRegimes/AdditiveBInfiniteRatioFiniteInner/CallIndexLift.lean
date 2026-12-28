import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionStateGraph
/-! # Retaining expressions when adjoining independent primitive calls -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Hilbert16.Blueprint

/-- Enlarge a call family without changing the calls used by an expression.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778. -/
def callIndexLift {D calls calls' : ℕ} (Q : Fin calls' → PrimitiveCall D)
    (ι : Fin calls → Fin calls') : TerminalExpression (fun j => Q (ι j)) → TerminalExpression Q
  | .constant c => .constant c
  | .coordinate j => .coordinate j
  | .primitive j word => .primitive (ι j) word
  | .affineExponential c coefficient => .affineExponential c coefficient
  | .rationalPower j q => .rationalPower j q
  | .add f g => .add (callIndexLift Q ι f) (callIndexLift Q ι g)
  | .mul f g => .mul (callIndexLift Q ι f) (callIndexLift Q ι g)
  | .inv f => .inv (callIndexLift Q ι f)
  | .analytic b op args => .analytic b op (fun j => callIndexLift Q ι (args j))

theorem callIndexLift_eval {D calls calls' : ℕ} (Q : Fin calls' → PrimitiveCall D)
    (ι : Fin calls → Fin calls') (e : TerminalExpression (fun j => Q (ι j))) (z : Space D) :
    (callIndexLift Q ι e).eval z = e.eval z := by
  induction e with
  | constant c => rfl
  | coordinate j => rfl
  | primitive j word => rfl
  | affineExponential c coefficient => rfl
  | rationalPower j q => rfl
  | add f g hf hg => exact congrArg₂ (· + ·) hf hg
  | mul f g hf hg => exact congrArg₂ (· * ·) hf hg
  | inv f hf => exact congrArg Inv.inv hf
  | analytic b op args ih => exact congrArg op.value (funext ih)

theorem callIndexLift_regular {D calls calls' : ℕ} (Q : Fin calls' → PrimitiveCall D)
    (ι : Fin calls → Fin calls') (e : TerminalExpression (fun j => Q (ι j))) (z : Space D) :
    (callIndexLift Q ι e).RegularAt z ↔ e.RegularAt z := by
  induction e with
  | constant c => rfl
  | coordinate j => rfl
  | primitive j word => rfl
  | affineExponential c coefficient => rfl
  | rationalPower j q => rfl
  | add f g hf hg => exact and_congr hf hg
  | mul f g hf hg => exact and_congr hf hg
  | inv f hf =>
      change _ ∧ _ ≠ 0 ↔ _ ∧ _ ≠ 0
      rw [hf, callIndexLift_eval]
  | analytic b op args ih =>
      change ((∀ j, (callIndexLift Q ι (args j)).RegularAt z) ∧ _) ↔ _
      simp only [ih, callIndexLift_eval]
      rfl

end Hilbert16.RawPackets.AdditiveBActionNormalization
