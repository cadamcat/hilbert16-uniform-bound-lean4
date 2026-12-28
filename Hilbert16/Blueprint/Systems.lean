import Mathlib.Analysis.Analytic.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Hilbert16.Challenge
/-!
# Open analytic systems and retained differential closure

The domains, margins, and original equations are part of each system. Parameters
are coordinates when absolute isolated-zero finiteness is tested.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

abbrev Space (n : ℕ) := Fin n → ℝ

/-- Isolation in the specified set, with an actual ambient open neighborhood. -/
def IsIsolated {n : ℕ} (S : Set (Space n)) (x : Space n) : Prop :=
  x ∈ S ∧ ∃ W : Set (Space n), IsOpen W ∧ x ∈ W ∧ ∀ y ∈ S, y ∈ W → y = x

def isolatedPoints {n : ℕ} (S : Set (Space n)) : Set (Space n) :=
  {x | IsIsolated S x}

/-- Geometric connected components, each counted once. -/
def components {n : ℕ} (S : Set (Space n)) : Set (Set (Space n)) :=
  {C | ∃ x ∈ S, C = connectedComponentIn S x}

/-- Admissible open data of 11-counting.tex:22–58. The last condition concerns
only limits with every margin uniformly positive. -/
structure OpenSystem (a n m : ℕ) where
  domain : Set (Space (a + n))
  domain_open : IsOpen domain
  equation : Space (a + n) → Space m
  equation_analytic : AnalyticOnNhd ℝ equation domain
  marginCount : ℕ
  margin : Fin marginCount → Space (a + n) → ℝ
  margin_analytic : ∀ j, AnalyticOnNhd ℝ (margin j) domain
  margin_positive : ∀ z ∈ domain, ∀ j, 0 < margin j z
  positive_margin_complete : ∀ (z : ℕ → Space (a + n)) (b : Space (a + n)),
    (∀ k, z k ∈ domain) → Tendsto z atTop (𝓝 b) →
    (∀ j, ∃ c : ℝ, 0 < c ∧ ∀ k, c ≤ margin j (z k)) → b ∈ domain

namespace OpenSystem

variable {a n m : ℕ}

def zeros (S : OpenSystem a n m) : Set (Space (a + n)) :=
  {z | z ∈ S.domain ∧ S.equation z = 0}

def fiber (S : OpenSystem a n m) (p : Space a) : Set (Space n) :=
  {x | Fin.append p x ∈ S.zeros}

/-- Full row rank in the unknowns, imposed on the entire chart zero locus. -/
def RowRegular (S : OpenSystem a n m) : Prop :=
  m ≤ n ∧ ∀ p x, x ∈ S.fiber p →
    Function.Surjective (fderiv ℝ (fun y => S.equation (Fin.append p y)) x)

/-- Projection to the original coordinates; additional coordinates are retained
in each generated system, rather than existentially forgotten. -/
def original (_S : OpenSystem a n m) (extra : ℕ)
    (z : Space (a + n + extra)) : Space (a + n) :=
  fun j => z (Fin.castAdd extra j)

/-- Finite differential and algebraic expressions in independent coordinates. -/
inductive Expression (S : OpenSystem a n m) (extra : ℕ) where
  | constant (c : ℝ)
  | coordinate (j : Fin (a + n + extra))
  | equation (j : Fin m)
  | margin (j : Fin S.marginCount)
  | add (f g : Expression S extra)
  | mul (f g : Expression S extra)
  | inv (f : Expression S extra)
  | differentiate (j : Fin (a + n + extra)) (f : Expression S extra)

namespace Expression

def eval {S : OpenSystem a n m} {extra : ℕ} :
    Expression S extra → Space (a + n + extra) → ℝ
  | .constant c => fun _ => c
  | .coordinate j => fun z => z j
  | .equation j => fun z => S.equation (S.original extra z) j
  | .margin j => fun z => S.margin j (S.original extra z)
  | .add f g => fun z => eval f z + eval g z
  | .mul f g => fun z => eval f z * eval g z
  | .inv f => fun z => (eval f z)⁻¹
  | .differentiate j f => fun z => fderiv ℝ (eval f) z (Pi.single j 1)

/-- Every divisor in the expression remains nonzero at a tested point. -/
def RegularAt {S : OpenSystem a n m} {extra : ℕ} :
    Expression S extra → Space (a + n + extra) → Prop
  | .constant _ => fun _ => True
  | .coordinate _ => fun _ => True
  | .equation _ => fun _ => True
  | .margin _ => fun _ => True
  | .add f g => fun z => RegularAt f z ∧ RegularAt g z
  | .mul f g => fun z => RegularAt f z ∧ RegularAt g z
  | .inv f => fun z => RegularAt f z ∧ eval f z ≠ 0
  | .differentiate _ f => fun z => RegularAt f z

end Expression

/-- A fixed finite system in the closure. Polynomial graph equations,
multiplier equations, and specializations are expressions in this grammar. -/
structure Generated (S : OpenSystem a n m) (extra : ℕ) where
  equations : List (Expression S extra)
  margins : List (Expression S extra)

namespace Generated

def domain {S : OpenSystem a n m} {extra : ℕ} (G : Generated S extra) :
    Set (Space (a + n + extra)) :=
  {z | S.original extra z ∈ S.domain ∧
    (∀ e ∈ G.equations, e.RegularAt z) ∧
    (∀ e ∈ G.margins, e.RegularAt z ∧ 0 < e.eval z)}

def zeros {S : OpenSystem a n m} {extra : ℕ} (G : Generated S extra) :
    Set (Space (a + n + extra)) :=
  {z | z ∈ G.domain ∧ S.equation (S.original extra z) = 0 ∧
    ∀ e ∈ G.equations, e.eval z = 0}

end Generated

/-- Absolute finiteness for every fixed finite generated system, with all
parameters and additional coordinates treated as unknowns. -/
def AbsoluteZeroClosure (S : OpenSystem a n m) : Prop :=
  ∀ (extra : ℕ) (G : Generated S extra), (isolatedPoints G.zeros).Finite

/-- A uniform finite bound for components of every parameter fiber. -/
def UniformComponentBound (S : OpenSystem a n m) : Prop :=
  ∃ N : ℕ, ∀ p : Space a, (components (S.fiber p)).encard ≤ N

end OpenSystem

/-- The local real-analytic input used only at a finite extension point. -/
def LocalAnalyticFiniteness : Prop :=
  ∀ (n m : ℕ) (f : Space n → Space m) (b : Space n), AnalyticAt ℝ f b →
    ∃ W : Set (Space n), IsOpen W ∧ b ∈ W ∧
      (isolatedPoints {x | f x = 0} ∩ W).Finite

/-- A locally unique graph together with all original open restrictions.
Its image is a graph in the full enlarged ambient space. -/
structure RegularGraph (n k : ℕ) where
  base : Set (Space n)
  base_open : IsOpen base
  branch : Space n → Space k
  branch_analytic : AnalyticOnNhd ℝ branch base
  equation : Space (n + k) → Space k
  ambient : Set (Space (n + k))
  ambient_open : IsOpen ambient
  equation_analytic : AnalyticOnNhd ℝ equation ambient
  tied : ∀ x ∈ base, Fin.append x (branch x) ∈ ambient ∧
    equation (Fin.append x (branch x)) = 0
  regular : ∀ x ∈ base,
    Function.Bijective (fderiv ℝ (fun y => equation (Fin.append x y)) (branch x))
  unique : ∀ x ∈ base, ∀ y, Fin.append x y ∈ ambient →
    equation (Fin.append x y) = 0 → y = branch x

end Hilbert16.Blueprint
