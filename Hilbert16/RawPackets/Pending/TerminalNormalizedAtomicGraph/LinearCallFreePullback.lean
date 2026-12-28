import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.MatchingSystems.TerminalCalculus
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedSmallExponential
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualExpressions
/-! # Linear changes of coordinates in finite expressions without coordinate powers -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.MatchingSystems

/-- Coordinate rational powers are retained separately; all arithmetic,
affine exponentials and bounded analytic operations support linear substitution.
Source: 10-terminal.tex:846–945; 11-counting.tex:742–778. -/
def linearPullbackCompatible {b : ℕ} : CallFreeTerminalExpression b → Prop
  | .constant _ => True
  | .coordinate _ => True
  | .primitive j _ => Fin.elim0 j
  | .affineExponential _ _ => True
  | .rationalPower _ _ => False
  | .add f g => linearPullbackCompatible f ∧ linearPullbackCompatible g
  | .mul f g => linearPullbackCompatible f ∧ linearPullbackCompatible g
  | .inv f => linearPullbackCompatible f
  | .analytic _ _ args => ∀ j, linearPullbackCompatible (args j)

def terminalCoefficientLinear {b : ℕ} (coeff : Space b) : Space b →L[ℝ] ℝ :=
  ∑ j : Fin b, coeff j • (ContinuousLinearMap.proj j)

theorem terminalCoefficientLinear_apply {b : ℕ} (coeff : Space b) (x : Space b) :
    terminalCoefficientLinear coeff x = ∑ j, coeff j*x j := by
  simp [terminalCoefficientLinear]

def linearPullbackTerminal {a b : ℕ} (L : Space a →L[ℝ] Space b)
    (e : CallFreeTerminalExpression b) : linearPullbackCompatible e → CallFreeTerminalExpression a :=
  match e with
  | .constant c => fun _ => .constant c
  | .coordinate j => fun _ => terminalLinearExpression ((ContinuousLinearMap.proj j).comp L)
  | .primitive j _ => Fin.elim0 j
  | .affineExponential c coeff => fun _ => terminalLinearExponential c ((terminalCoefficientLinear coeff).comp L)
  | .rationalPower _ _ => fun h => False.elim h
  | .add f g => fun h => .add (linearPullbackTerminal L f h.1) (linearPullbackTerminal L g h.2)
  | .mul f g => fun h => .mul (linearPullbackTerminal L f h.1) (linearPullbackTerminal L g h.2)
  | .inv f => fun h => .inv (linearPullbackTerminal L f h)
  | .analytic n op args => fun h => .analytic n op (fun j => linearPullbackTerminal L (args j) (h j))

theorem linearPullbackTerminal_eval {a b : ℕ} (L : Space a →L[ℝ] Space b)
    (e : CallFreeTerminalExpression b) : ∀ h x,
    (linearPullbackTerminal L e h).eval x = e.eval (L x) := by
  induction e with
  | constant c => intros; rfl
  | coordinate j => intro h x; exact terminalLinearExpression_eval _ _
  | primitive j word => exact Fin.elim0 j
  | affineExponential c coeff =>
      intro h x
      rw [linearPullbackTerminal,terminalLinearExponential_eval]
      simp only [ContinuousLinearMap.comp_apply,terminalCoefficientLinear_apply,TerminalExpression.eval]
  | rationalPower j q => intro h; exact False.elim h
  | add f g hf hg => intro h x; exact congrArg₂ (·+·) (hf h.1 x) (hg h.2 x)
  | mul f g hf hg => intro h x; exact congrArg₂ (·*·) (hf h.1 x) (hg h.2 x)
  | inv f hf => intro h x; exact congrArg Inv.inv (hf h x)
  | analytic n op args ih => intro h x; exact congrArg op.value (funext fun j => ih j (h j) x)

theorem linearPullbackTerminal_regular {a b : ℕ} (L : Space a →L[ℝ] Space b)
    (e : CallFreeTerminalExpression b) : ∀ h x,
    (linearPullbackTerminal L e h).RegularAt x ↔ e.RegularAt (L x) := by
  induction e with
  | constant c => intros; rfl
  | coordinate j => intro h x; exact iff_true_intro (terminalLinearExpression_regular _ _)
  | primitive j word => exact Fin.elim0 j
  | affineExponential c coeff => intros; rfl
  | rationalPower j q => intro h; exact False.elim h
  | add f g hf hg => intro h x; exact and_congr (hf h.1 x) (hg h.2 x)
  | mul f g hf hg => intro h x; exact and_congr (hf h.1 x) (hg h.2 x)
  | inv f hf =>
      intro h x
      change linearPullbackCompatible f at h
      change _ ∧ _ ≠ 0 ↔ _ ∧ _ ≠ 0
      rw [hf h x,linearPullbackTerminal_eval]
  | analytic n op args ih =>
      intro h x
      change ∀ j, linearPullbackCompatible (args j) at h
      change ((∀ j, (linearPullbackTerminal L (args j) (h j)).RegularAt x) ∧ _) ↔ _
      simp only [ih,linearPullbackTerminal_eval]
      rfl

theorem terminalSum_linearCompatible {b : ℕ} (es : List (CallFreeTerminalExpression b))
    (h : ∀ e ∈ es, linearPullbackCompatible e) : linearPullbackCompatible (terminalSum es) := by
  induction es with
  | nil => trivial
  | cons e es ih => exact ⟨h e (by simp),ih (fun f hf => h f (by simp [hf]))⟩

theorem terminalLinearExpression_linearCompatible {b : ℕ} (L : Space b →L[ℝ] ℝ) :
    linearPullbackCompatible (terminalLinearExpression L) := by
  apply terminalSum_linearCompatible
  intro e he
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
  exact ⟨trivial,trivial⟩

end Hilbert16.RawPackets
