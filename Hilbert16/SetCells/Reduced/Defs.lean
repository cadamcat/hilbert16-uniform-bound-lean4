import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Sign.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Hilbert16.Preparation.Statements
/-!
# Reduced functions

Reduced functions on `Space n` are defined by recursion on `n`. In dimension
zero every function is reduced. A function on `Space (n + 1)` is reduced when
finitely many cylinders over sign-defined sets cover the space and on each
cylinder the function has a prepared writing

  `f(x, y) = A(x) · |y − θ(x)| ^ r · V(c₁(x)|y − θ(x)| ^ q₁, …, c_M(x)|y − θ(x)| ^ q_M)`,

with reduced functions `θ, A, c_j` of `x`, rational exponents, bounded
monomial arguments, and a positive analytic unit `V` defined near the closure
of the set of arguments. The base of a cylinder is defined by the signs of
finitely many reduced functions, and its boundary functions are reduced.

This is the class of reduced functions of Lion and Rolin, with units in the
monomial arguments of the distance to the center.
-/

namespace Hilbert16.SetCells.Reduced

open Hilbert16.Preparation Set

/-- A set defined by the signs of finitely many functions of a class. -/
def RSet {n : ℕ} (P : (Space n → ℝ) → Prop) (S : Set (Space n)) : Prop :=
  ∃ (k : ℕ) (g : Fin k → Space n → ℝ), (∀ i, P (g i)) ∧
    ∃ Q : (Fin k → SignType) → Prop, S = {x | Q (fun i => SignType.sign (g i x))}

/-- A cylinder over a sign-defined base with boundary functions of a class:
the full cylinder, a graph, an upper or lower region, or a band. -/
def RCyl {n : ℕ} (P : (Space n → ℝ) → Prop) (C : Set (Space (n + 1))) : Prop :=
  ∃ B : Set (Space n), RSet P B ∧
    (C = {z : Space (n + 1) | Fin.init z ∈ B} ∨
      (∃ φ, P φ ∧ C = {z : Space (n + 1) | Fin.init z ∈ B ∧ z (Fin.last n) = φ (Fin.init z)}) ∨
      (∃ φ, P φ ∧ C = {z : Space (n + 1) | Fin.init z ∈ B ∧ φ (Fin.init z) < z (Fin.last n)}) ∨
      (∃ ψ, P ψ ∧ C = {z : Space (n + 1) | Fin.init z ∈ B ∧ z (Fin.last n) < ψ (Fin.init z)}) ∨
      (∃ φ ψ, P φ ∧ P ψ ∧ (∀ x ∈ B, φ x < ψ x) ∧
        C = {z : Space (n + 1) | Fin.init z ∈ B ∧ φ (Fin.init z) < z (Fin.last n) ∧
          z (Fin.last n) < ψ (Fin.init z)}))

/-- The distance of the last coordinate to a center. -/
noncomputable def dist₁ {n : ℕ} (θ : Space n → ℝ) (z : Space (n + 1)) : ℝ :=
  |z (Fin.last n) - θ (Fin.init z)|

/-- Monomial arguments in the distance to a center. -/
noncomputable def monoArgs {n M : ℕ} (θ : Space n → ℝ) (c : Fin M → Space n → ℝ) (q : Fin M → ℚ)
    (z : Space (n + 1)) : Space M :=
  fun j => c j (Fin.init z) * dist₁ θ z ^ (q j : ℝ)

/-- A prepared writing of `f` on `C`, with data of the class `P`. -/
structure Writing {n : ℕ} (P : (Space n → ℝ) → Prop) (C : Set (Space (n + 1)))
    (f : Space (n + 1) → ℝ) where
  θ : Space n → ℝ
  A : Space n → ℝ
  r : ℚ
  M : ℕ
  c : Fin M → Space n → ℝ
  q : Fin M → ℚ
  V : Space M → ℝ
  O : Set (Space M)
  hθ : P θ
  hA : P A
  hc : ∀ j, P (c j)
  hO : IsOpen O
  hV : AnalyticOnNhd ℝ V O
  hVpos : ∀ v ∈ O, 0 < V v
  hbdd : Bornology.IsBounded (monoArgs θ c q '' C)
  hclosure : closure (monoArgs θ c q '' C) ⊆ O
  hcenter : (∀ z ∈ C, z (Fin.last n) ≠ θ (Fin.init z)) ∨ (r = 0 ∧ ∀ j, q j = 0)
  heq : ∀ z ∈ C, f z = A (Fin.init z) * dist₁ θ z ^ (r : ℝ) * V (monoArgs θ c q z)

/-- Reduced functions, by recursion on the dimension. -/
def R : (n : ℕ) → (Space n → ℝ) → Prop
  | 0 => fun _ => True
  | n + 1 => fun f => ∃ (k : ℕ) (C : Fin k → Set (Space (n + 1))),
      (∀ i, RCyl (R n) (C i)) ∧ (∀ z, ∃ i, z ∈ C i) ∧ ∀ i, Nonempty (Writing (R n) (C i) f)

theorem R_zero (f : Space 0 → ℝ) : R 0 f := trivial

theorem R_succ_iff {n : ℕ} (f : Space (n + 1) → ℝ) :
    R (n + 1) f ↔ ∃ (k : ℕ) (C : Fin k → Set (Space (n + 1))),
      (∀ i, RCyl (R n) (C i)) ∧ (∀ z, ∃ i, z ∈ C i) ∧
        ∀ i, Nonempty (Writing (R n) (C i) f) := Iff.rfl

end Hilbert16.SetCells.Reduced
