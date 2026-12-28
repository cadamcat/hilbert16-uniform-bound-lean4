import Mathlib.Data.Set.Card
import Hilbert16.Preparation.Statements
/-!
# Inputs and induction claims for analytic cell decomposition

Analytic cylindrical cell decomposition of globally subanalytic sets is
derived from two analytic facts about the structure of restricted
analytic functions:

* o-minimality: every definable subset of the line has finite frontier,
  so it is a finite union of points and open intervals;
* generic analyticity: a definable function on an open definable set is
  analytic outside a definable set with empty interior.

The derivation is an induction on the dimension. Its claim in dimension
`n` is compatible analytic refinement for finitely many definable sets and
definable functions on `Space n`. The induction step also uses a uniform
bound for the size of finite fibers in one dimension higher.
-/

namespace Hilbert16.SetCells.OMinimal

open Hilbert16.Preparation Set

/-- Every definable subset of the line has finite frontier. -/
def OMinimalLine : Prop :=
  ∀ S : Set ℝ, GloballySubanalytic {x : Space 1 | x 0 ∈ S} → (frontier S).Finite

/-- A definable function on an open definable set is analytic outside a
definable subset with empty interior. -/
def GenericAnalyticity : Prop :=
  ∀ (d : ℕ) (U : Set (Space d)) (f : Space d → ℝ), IsOpen U → GloballySubanalytic U →
    GloballySubanalyticOn U f →
      ∃ Z : Set (Space d), Z ⊆ U ∧ GloballySubanalytic Z ∧ interior Z = ∅ ∧
        ∀ x ∈ U, x ∉ Z → AnalyticAt ℝ f x

/-- The fiber of a set in `Space (n + 1)` over a point of `Space n`. -/
def fiber {n : ℕ} (A : Set (Space (n + 1))) (x : Space n) : Set ℝ :=
  {t | (Fin.snoc x t : Space (n + 1)) ∈ A}

/-- Definable sets with finite fibers have uniformly bounded fibers. -/
def FiniteFiberBound (n : ℕ) : Prop :=
  ∀ Y : Set (Space (n + 1)), GloballySubanalytic Y → (∀ x, (fiber Y x).Finite) →
    ∃ K : ℕ, ∀ x, (fiber Y x).ncard ≤ K

/-- Compatible analytic refinement in one fixed dimension: one analytic
cylindrical partition of the whole space lies in or misses each given
definable set, and each given definable function is analytic on every cell. -/
def RefinementAt (n : ℕ) : Prop :=
  ∀ (M N : ℕ) (S : Fin M → Set (Space n)) (f : Fin N → Space n → ℝ),
    (∀ i, GloballySubanalytic (S i)) → (∀ j, GloballySubanalyticOn univ (f j)) →
      ∃ D : AnalyticCellPartition (univ : Set (Space n)),
        (∀ c i, D.cell c ⊆ S i ∨ Disjoint (D.cell c) (S i)) ∧
        ∀ c j, AnalyticOn ℝ (f j) (D.cell c)

end Hilbert16.SetCells.OMinimal
