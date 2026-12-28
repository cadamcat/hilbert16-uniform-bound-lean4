import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.MatchingSystems.TerminalCalculus
/-! # Finite arithmetic formulas for terminal graph equations -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Hilbert16.MatchingSystems

abbrev EmptyTerminalExpression (D : ℕ) :=
  TerminalExpression (fun j : Fin 0 => (Fin.elim0 j : PrimitiveCall D))

namespace Literal

variable {D calls : ℕ} {P : Fin calls → PrimitiveCall D}

def sub (f g : TerminalExpression P) : TerminalExpression P :=
  .add f (.mul (.constant (-1)) g)

def pow (f : TerminalExpression P) : ℕ → TerminalExpression P
  | 0 => .constant 1
  | k + 1 => .mul (pow f k) f

def sum {n : ℕ} (f : Fin n → TerminalExpression P) : TerminalExpression P :=
  terminalSum ((List.finRange n).map f)

@[simp] theorem eval_sub (f g : TerminalExpression P) (x : Space D) :
    (sub f g).eval x = f.eval x - g.eval x := by
  simp [sub, TerminalExpression.eval, sub_eq_add_neg]

@[simp] theorem regular_sub (f g : TerminalExpression P) (x : Space D) :
    (sub f g).RegularAt x ↔ f.RegularAt x ∧ g.RegularAt x := by
  simp [sub, TerminalExpression.RegularAt]

@[simp] theorem eval_pow (f : TerminalExpression P) (k : ℕ) (x : Space D) :
    (pow f k).eval x = f.eval x ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [pow, TerminalExpression.eval, ih, pow_succ]

theorem regular_pow (f : TerminalExpression P) (k : ℕ) (x : Space D)
    (h : f.RegularAt x) : (pow f k).RegularAt x := by
  induction k with
  | zero => trivial
  | succ k ih => exact ⟨ih, h⟩

@[simp] theorem eval_sum {n : ℕ} (f : Fin n → TerminalExpression P) (x : Space D) :
    (sum f).eval x = ∑ j, (f j).eval x := by
  simp only [sum, eval_terminalSum, List.map_map, Function.comp_apply]
  exact (Fin.sum_univ_def _).symm

theorem regular_sum {n : ℕ} (f : Fin n → TerminalExpression P) (x : Space D)
    (h : ∀ j, (f j).RegularAt x) : (sum f).RegularAt x := by
  rw [sum, regularAt_terminalSum]
  intro e he
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
  exact h j

end Literal

end Hilbert16.TerminalModels
