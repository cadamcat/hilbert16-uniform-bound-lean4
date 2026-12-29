import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.MatchingSystems.TerminalCalculus
/-!
# Relabeled call-free expressions and functions given by regular expressions

A call-free terminal expression on `D` coordinates is relabeled along any map
of coordinates into a larger space with an arbitrary family of primitive
calls; its value and regularity are read off at the relabeled point.

`LitOn P U g` says that `g` agrees on `U` with a finite terminal expression
over the call family `P` that is regular at every point of `U`. This class is
closed under the operations of the expression grammar.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set

section Lift

variable {D D' c : ℕ} (f : Fin D → Fin D') {P : Fin c → PrimitiveCall D'}

/-- Coefficients pushed forward along a coordinate map. -/
def pushCoeff (a : Space D) : Space D' := fun i => ∑ j : Fin D, if f j = i then a j else 0

theorem sum_pushCoeff (a : Space D) (z : Space D') :
    ∑ i, pushCoeff f a i * z i = ∑ j, a j * z (f j) := by
  simp only [pushCoeff, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp

/-- Relabel a call-free expression into a larger coordinate space with any
family of primitive calls. -/
def liftFree : LiteralExpression D → TerminalExpression P
  | .constant c => .constant c
  | .coordinate j => .coordinate (f j)
  | .primitive j _ => Fin.elim0 j
  | .affineExponential c a => .affineExponential c (pushCoeff f a)
  | .rationalPower j q => .rationalPower (f j) q
  | .add e g => .add (liftFree e) (liftFree g)
  | .mul e g => .mul (liftFree e) (liftFree g)
  | .inv e => .inv (liftFree e)
  | .analytic a op args => .analytic a op (fun k => liftFree (args k))

theorem liftFree_eval (e : LiteralExpression D) (z : Space D') :
    (liftFree f (P := P) e).eval z = e.eval (fun j => z (f j)) := by
  induction e with
  | constant c => rfl
  | coordinate j => rfl
  | primitive j _ => exact Fin.elim0 j
  | affineExponential c a =>
      simp only [liftFree, TerminalExpression.eval, sum_pushCoeff]
  | rationalPower j q => rfl
  | add e g he hg => simp only [liftFree, TerminalExpression.eval, he, hg]
  | mul e g he hg => simp only [liftFree, TerminalExpression.eval, he, hg]
  | inv e he => simp only [liftFree, TerminalExpression.eval, he]
  | analytic a op args ih =>
      simp only [liftFree, TerminalExpression.eval, ih]

theorem liftFree_regularAt (e : LiteralExpression D) (z : Space D') :
    (liftFree f (P := P) e).RegularAt z ↔ e.RegularAt (fun j => z (f j)) := by
  induction e with
  | constant c => exact Iff.rfl
  | coordinate j => exact Iff.rfl
  | primitive j _ => exact Fin.elim0 j
  | affineExponential c a => exact Iff.rfl
  | rationalPower j q => exact Iff.rfl
  | add e g he hg => simp only [liftFree, TerminalExpression.RegularAt, he, hg]
  | mul e g he hg => simp only [liftFree, TerminalExpression.RegularAt, he, hg]
  | inv e he =>
      simp only [liftFree, TerminalExpression.RegularAt, he, liftFree_eval]
  | analytic a op args ih =>
      simp only [liftFree, TerminalExpression.RegularAt, ih, liftFree_eval]

end Lift

/-- `g` agrees on `U` with a finite terminal expression over the call family
`P` that is regular at every point of `U`. -/
def LitOn {D c : ℕ} (P : Fin c → PrimitiveCall D) (U : Set (Space D))
    (g : Space D → ℝ) : Prop :=
  ∃ E : TerminalExpression P, ∀ z ∈ U, E.RegularAt z ∧ E.eval z = g z

namespace LitOn

variable {D c : ℕ} {P : Fin c → PrimitiveCall D} {U V : Set (Space D)} {g h : Space D → ℝ}

/-- A function given by a regular expression is analytic on an open set. -/
theorem analyticOn (hg : LitOn P U g) (hU : IsOpen U) : AnalyticOnNhd ℝ g U := by
  obtain ⟨E, hE⟩ := hg
  intro z hz
  have h := Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval E (hE z hz).1
  apply h.congr
  filter_upwards [hU.mem_nhds hz] with y hy
  exact (hE y hy).2

end LitOn

section Avoids

variable {D c : ℕ} {P : Fin c → PrimitiveCall D}

/-- An expression whose value is unchanged by altering one coordinate:
no `.coordinate` there, affine weights vanish there, analytic arguments
avoid it, and no primitive slot uses it. -/
def AvoidsCoord (E : TerminalExpression P) (s : Fin D) : Prop :=
  ∀ x y : Space D, (∀ i, i ≠ s → x i = y i) → E.eval x = E.eval y

theorem avoidsCoord_coordinate {j s : Fin D} (h : j ≠ s) :
    AvoidsCoord (P := P) (.coordinate j) s := by
  intro x y hxy
  simp only [TerminalExpression.eval]
  exact hxy j h

theorem avoidsCoord_constant (a : ℝ) (s : Fin D) :
    AvoidsCoord (P := P) (.constant a) s := by
  intro x y _
  rfl

theorem avoidsCoord_add {E F : TerminalExpression P} {s : Fin D}
    (hE : AvoidsCoord E s) (hF : AvoidsCoord F s) :
    AvoidsCoord (.add E F) s := by
  intro x y hxy
  simp only [TerminalExpression.eval, hE x y hxy, hF x y hxy]

theorem avoidsCoord_mul {E F : TerminalExpression P} {s : Fin D}
    (hE : AvoidsCoord E s) (hF : AvoidsCoord F s) :
    AvoidsCoord (.mul E F) s := by
  intro x y hxy
  simp only [TerminalExpression.eval, hE x y hxy, hF x y hxy]

theorem avoidsCoord_inv {E : TerminalExpression P} {s : Fin D}
    (hE : AvoidsCoord E s) : AvoidsCoord (.inv E) s := by
  intro x y hxy
  simp only [TerminalExpression.eval, hE x y hxy]

theorem avoidsCoord_affine {a : ℝ} {w : Space D} {s : Fin D} (hw : w s = 0) :
    AvoidsCoord (P := P) (.affineExponential a w) s := by
  intro x y hxy
  simp only [TerminalExpression.eval]
  congr 1
  congr 1
  have : ∀ i, w i * x i = w i * y i := by
    intro i
    by_cases hi : i = s
    · subst hi
      simp [hw]
    · rw [hxy i hi]
  exact Finset.sum_congr rfl (fun i _ => this i)

theorem avoidsCoord_analytic {a : ℕ} {op : BoundedAnalyticOperation a}
    {args : Fin a → TerminalExpression P} {s : Fin D}
    (h : ∀ k, AvoidsCoord (args k) s) :
    AvoidsCoord (.analytic a op args) s := by
  intro x y hxy
  simp only [TerminalExpression.eval]
  congr 1
  funext k
  exact h k x y hxy

theorem avoidsCoord_primitive {j : Fin c} {word : List (Fin (P j).argumentCount)}
    {s : Fin D} (h : ∀ k, (P j).slot k ≠ s) :
    AvoidsCoord (P := P) (.primitive j word) s := by
  intro x y hxy
  simp only [TerminalExpression.eval]
  congr 1
  funext k
  exact hxy _ (h k)

end Avoids

end Hilbert16.TerminalAnnuli
