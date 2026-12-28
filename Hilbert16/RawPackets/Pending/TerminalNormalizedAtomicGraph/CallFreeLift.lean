import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.TerminalRecords.TerminalFiniteKernelRegimes
/-! # Coordinate lifts of call-free terminal expressions -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.TerminalRecords

abbrev CallFreeTerminalExpression (a : ℕ) :=
  TerminalExpression (Fin.elim0 : Fin 0 → PrimitiveCall a)

/-- Insert a call-free expression into a larger actual call family while
retaining each of its original independent coordinate slots. -/
def liftCallFreeTerminal {a D calls : ℕ} (P : Fin calls → PrimitiveCall D)
    (ι : Fin a ↪ Fin D) : CallFreeTerminalExpression a → TerminalExpression P
  | .constant c => .constant c
  | .coordinate i => .coordinate (ι i)
  | .primitive j _ => Fin.elim0 j
  | .affineExponential c coeff => .affineExponential c (extendCoeff ι coeff)
  | .rationalPower i q => .rationalPower (ι i) q
  | .add f g => .add (liftCallFreeTerminal P ι f) (liftCallFreeTerminal P ι g)
  | .mul f g => .mul (liftCallFreeTerminal P ι f) (liftCallFreeTerminal P ι g)
  | .inv f => .inv (liftCallFreeTerminal P ι f)
  | .analytic b op args => .analytic b op (fun i => liftCallFreeTerminal P ι (args i))

theorem liftCallFreeTerminal_eval {a D calls : ℕ} (P : Fin calls → PrimitiveCall D)
    (ι : Fin a ↪ Fin D) (e : CallFreeTerminalExpression a) (x : Space D) :
    (liftCallFreeTerminal P ι e).eval x = e.eval (fun i => x (ι i)) := by
  induction e with
  | constant c => rfl
  | coordinate i => rfl
  | primitive j word => exact Fin.elim0 j
  | affineExponential c coeff =>
      exact congrArg Real.exp (extendCoeff_identity ι coeff x c)
  | rationalPower i q => rfl
  | add f g hf hg => exact congrArg₂ (· + ·) hf hg
  | mul f g hf hg => exact congrArg₂ (· * ·) hf hg
  | inv f hf => exact congrArg Inv.inv hf
  | analytic b op args ih => exact congrArg op.value (funext ih)

theorem liftCallFreeTerminal_regular {a D calls : ℕ} (P : Fin calls → PrimitiveCall D)
    (ι : Fin a ↪ Fin D) (e : CallFreeTerminalExpression a) (x : Space D) :
    (liftCallFreeTerminal P ι e).RegularAt x ↔ e.RegularAt (fun i => x (ι i)) := by
  induction e with
  | constant c => rfl
  | coordinate i => rfl
  | primitive j word => exact Fin.elim0 j
  | affineExponential c coeff => rfl
  | rationalPower i q => rfl
  | add f g hf hg => exact and_congr hf hg
  | mul f g hf hg => exact and_congr hf hg
  | inv f hf =>
      change _ ∧ _ ≠ 0 ↔ _ ∧ _ ≠ 0
      rw [hf, liftCallFreeTerminal_eval]
  | analytic b op args ih =>
      change ((∀ i, (liftCallFreeTerminal P ι (args i)).RegularAt x) ∧ _) ↔ _
      simp only [ih, liftCallFreeTerminal_eval]
      rfl

end Hilbert16.RawPackets
