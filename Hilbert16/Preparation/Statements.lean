import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fin.Tuple.Basic
/-!
# Analytic preparation and finiteness requirements

The propositions below specify simultaneous preparation, compatible analytic
cells, boundary arcs, and local finiteness of isolated analytic zeros.
Definability is generated concretely by polynomial inequalities and restricted
analytic graphs, with Boolean operations, polynomial substitution and projection.
-/

namespace Hilbert16.Preparation

open Set Filter
open scoped Topology

abbrev Space (n : ℕ) := Fin n → ℝ

/-- The closed argument cube, including the zero-dimensional cube. -/
def argumentCube (n : ℕ) : Set (Space n) := {x | ∀ j, |x j| ≤ 1}

/-- Sets definable in the real field with all restricted analytic functions. -/
inductive GloballySubanalytic : {n : ℕ} → Set (Space n) → Prop
  | polynomial {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
      GloballySubanalytic {x | 0 < MvPolynomial.eval x p}
  | restrictedGraph {n : ℕ} (f : Space n → ℝ)
      (hf : AnalyticOnNhd ℝ f (argumentCube n)) :
      GloballySubanalytic {z : Space (n + 1) |
        Fin.init z ∈ argumentCube n ∧ z (Fin.last n) = f (Fin.init z)}
  | compl {n : ℕ} {S : Set (Space n)} (hS : GloballySubanalytic S) :
      GloballySubanalytic Sᶜ
  | inter {n : ℕ} {S T : Set (Space n)}
      (hS : GloballySubanalytic S) (hT : GloballySubanalytic T) :
      GloballySubanalytic (S ∩ T)
  | polynomialPreimage {m n : ℕ} {S : Set (Space n)}
      (hS : GloballySubanalytic S) (p : Fin n → MvPolynomial (Fin m) ℝ) :
      GloballySubanalytic {x : Space m | (fun j => MvPolynomial.eval x (p j)) ∈ S}
  | projection {n : ℕ} {S : Set (Space (n + 1))}
      (hS : GloballySubanalytic S) :
      GloballySubanalytic {x : Space n | ∃ t : ℝ, Fin.snoc x t ∈ S}

/-- Definability of a scalar function on its specified domain. -/
def GloballySubanalyticOn {n : ℕ} (S : Set (Space n)) (f : Space n → ℝ) : Prop :=
  GloballySubanalytic {z : Space (n + 1) |
    Fin.init z ∈ S ∧ z (Fin.last n) = f (Fin.init z)}

/-- Cylindrical analytic cells, in the displayed coordinate order. -/
inductive IsAnalyticCell : {n : ℕ} → Set (Space n) → Prop
  | point : IsAnalyticCell (univ : Set (Space 0))
  | graph {n : ℕ} {B : Set (Space n)} (hB : IsAnalyticCell B)
      (f : Space n → ℝ) (hf : GloballySubanalyticOn B f) (ha : AnalyticOn ℝ f B) :
      IsAnalyticCell {z : Space (n + 1) |
        Fin.init z ∈ B ∧ z (Fin.last n) = f (Fin.init z)}
  | band {n : ℕ} {B : Set (Space n)} (hB : IsAnalyticCell B)
      (f g : Space n → ℝ) (hf : GloballySubanalyticOn B f)
      (hg : GloballySubanalyticOn B g) (haf : AnalyticOn ℝ f B)
      (hag : AnalyticOn ℝ g B) (hlt : ∀ p ∈ B, f p < g p) :
      IsAnalyticCell {z : Space (n + 1) | Fin.init z ∈ B ∧
        f (Fin.init z) < z (Fin.last n) ∧ z (Fin.last n) < g (Fin.init z)}
  | upperRegion {n : ℕ} {B : Set (Space n)} (hB : IsAnalyticCell B)
      (f : Space n → ℝ) (hf : GloballySubanalyticOn B f) (ha : AnalyticOn ℝ f B) :
      IsAnalyticCell {z : Space (n + 1) |
        Fin.init z ∈ B ∧ f (Fin.init z) < z (Fin.last n)}
  | lowerRegion {n : ℕ} {B : Set (Space n)} (hB : IsAnalyticCell B)
      (f : Space n → ℝ) (hf : GloballySubanalyticOn B f) (ha : AnalyticOn ℝ f B) :
      IsAnalyticCell {z : Space (n + 1) |
        Fin.init z ∈ B ∧ z (Fin.last n) < f (Fin.init z)}
  | cylinder {n : ℕ} {B : Set (Space n)} (hB : IsAnalyticCell B) :
      IsAnalyticCell {z : Space (n + 1) | Fin.init z ∈ B}

/-- Projection onto an initial coordinate block. -/
def initialCoordinates {n : ℕ} (m : ℕ) (hm : m ≤ n) (x : Space n) : Space m :=
  fun j => x ⟨j.val, lt_of_lt_of_le j.isLt hm⟩

/-- A finite partition whose projections are equal or disjoint at every level. -/
structure AnalyticCellPartition {n : ℕ} (S : Set (Space n)) where
  count : ℕ
  cell : Fin count → Set (Space n)
  analyticCell : ∀ i, IsAnalyticCell (cell i)
  definableCell : ∀ i, GloballySubanalytic (cell i)
  cover : ∀ x, x ∈ S ↔ ∃ i, x ∈ cell i
  disjoint : ∀ i j, i ≠ j → Disjoint (cell i) (cell j)
  cylindrical : ∀ (m : ℕ) (hm : m ≤ n) (i j : Fin count),
    initialCoordinates m hm '' cell i = initialCoordinates m hm '' cell j ∨
      Disjoint (initialCoordinates m hm '' cell i) (initialCoordinates m hm '' cell j)

/-- The base of a set with one distinguished last coordinate. -/
def parameterBase {n : ℕ} (C : Set (Space (n + 1))) : Set (Space n) :=
  {p | ∃ x : ℝ, Fin.snoc p x ∈ C}

/-- Common-center preparation with a common bounded monomial argument tuple. -/
structure PreparedFamily {n N : ℕ} (C : Set (Space (n + 1)))
    (f : Fin N → Space (n + 1) → ℝ) where
  center : Space n → ℝ
  centerDefinable : GloballySubanalyticOn (parameterBase C) center
  centerAnalytic : AnalyticOn ℝ center (parameterBase C)
  side : ℝ
  sideSign : side = 1 ∨ side = -1
  centerSign : ∀ z ∈ C, 0 < side * (z (Fin.last n) - center (Fin.init z))
  centerClose : (∀ p ∈ parameterBase C, center p = 0) ∨
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      ∀ z ∈ C, |z (Fin.last n) - center (Fin.init z)| < ε * |z (Fin.last n)|
  coefficient : Fin N → Space n → ℝ
  coefficientDefinable : ∀ i, GloballySubanalyticOn (parameterBase C) (coefficient i)
  coefficientAnalytic : ∀ i, AnalyticOn ℝ (coefficient i) (parameterBase C)
  coefficientZero : ∀ i, (∀ p ∈ parameterBase C, coefficient i p = 0) ∨
    (∀ p ∈ parameterBase C, coefficient i p ≠ 0)
  exponent : Fin N → ℚ
  argumentCount : ℕ
  argumentCoefficient : Fin argumentCount → Space n → ℝ
  argumentDefinable : ∀ j,
    GloballySubanalyticOn (parameterBase C) (argumentCoefficient j)
  argumentAnalytic : ∀ j, AnalyticOn ℝ (argumentCoefficient j) (parameterBase C)
  argumentExponent : Fin argumentCount → ℚ
  unit : Fin N → Space argumentCount → ℝ
  unitNeighborhood : ∃ W : Set (Space argumentCount), IsOpen W ∧
    argumentCube argumentCount ⊆ W ∧ ∀ i, AnalyticOnNhd ℝ (unit i) W ∧
      ∀ y ∈ W, 0 < unit i y
  boundedArguments : ∀ z ∈ C,
    (fun j => argumentCoefficient j (Fin.init z) *
      Real.rpow |z (Fin.last n) - center (Fin.init z)| (argumentExponent j : ℝ)) ∈
        argumentCube argumentCount
  representation : ∀ i z, z ∈ C → f i z =
    coefficient i (Fin.init z) *
      Real.rpow |z (Fin.last n) - center (Fin.init z)| (exponent i : ℝ) *
        unit i (fun j => argumentCoefficient j (Fin.init z) *
          Real.rpow |z (Fin.last n) - center (Fin.init z)| (argumentExponent j : ℝ))

/-- Simultaneous globally subanalytic preparation with analytic cell refinement. -/
def SimultaneousPreparation : Prop :=
  ∀ (n N : ℕ) (X : Set (Space (n + 1))) (f : Fin N → Space (n + 1) → ℝ),
    GloballySubanalytic X → (∀ i, GloballySubanalyticOn X (f i)) →
      ∃ D : AnalyticCellPartition {z ∈ X | z (Fin.last n) ≠ 0},
        ∀ i, Nonempty (PreparedFamily (D.cell i) f)

/-- Constant sign on a specified set. -/
def HasConstantSign {α : Type} (f : α → ℝ) (S : Set α) : Prop :=
  (∀ x ∈ S, f x < 0) ∨ (∀ x ∈ S, f x = 0) ∨ (∀ x ∈ S, 0 < f x)

/-- Compatible analytic cylindrical refinement for finitely many sets and functions. -/
def AnalyticCellRefinement : Prop :=
  ∀ (n M N : ℕ) (S : Fin M → Set (Space n)) (f : Fin N → Space n → ℝ),
    (∀ i, GloballySubanalytic (S i)) →
    (∀ j, GloballySubanalyticOn univ (f j)) →
      ∃ D : AnalyticCellPartition (univ : Set (Space n)),
        (∀ c i, D.cell c ⊆ S i ∨ Disjoint (D.cell c) (S i)) ∧
        ∀ c j, AnalyticOn ℝ (f j) (D.cell c) ∧ HasConstantSign (f j) (D.cell c)

/-- A parameter fiber in two physical coordinates. -/
def planeFiber {k : ℕ} (S : Set (Space (k + 2))) (p : Space k) : Set (Space 2) :=
  {z | Fin.append p z ∈ S}

/-- A nonempty simple regular analytic arc on an open interval. -/
def IsRegularAnalyticArc (I : Set ℝ) (γ : ℝ → Space 2) : Prop :=
  IsOpen I ∧ IsPreconnected I ∧ I.Nonempty ∧ AnalyticOnNhd ℝ γ I ∧
    Set.InjOn γ I ∧ (∀ t ∈ I, deriv γ t ≠ 0) ∧
      GloballySubanalytic {z : Space 3 |
        z 0 ∈ I ∧ z 1 = γ (z 0) 0 ∧ z 2 = γ (z 0) 1}

/-- A point or an analytic arc with analytic, constant-sign test functions. -/
def IsBoundaryPiece {N : ℕ} (S : Set (Space 2)) (f : Fin N → Space 2 → ℝ)
    (V : Space 2 → Space 2) : Prop :=
  (∃ z, S = {z}) ∨
    ∃ (I : Set ℝ) (γ : ℝ → Space 2), IsRegularAnalyticArc I γ ∧ S = γ '' I ∧
      (∀ j, AnalyticOnNhd ℝ (f j ∘ γ) I ∧ HasConstantSign (f j) S) ∧
      HasConstantSign (fun t =>
        V (γ t) 0 * deriv γ t 1 - V (γ t) 1 * deriv γ t 0) I ∧
      ((∀ z ∈ S, V z = 0) ∨ (∀ z ∈ S, V z ≠ 0))

/-- A uniform bound for pieces of actual planar fiber frontiers, with sign refinements. -/
def UniformBoundaryFiberFiniteness : Prop :=
  ∀ (k M N : ℕ) (S : Fin M → Set (Space (k + 2)))
    (f : Fin N → Space (k + 2) → ℝ) (V : Space (k + 2) → Space 2),
    (∀ i, GloballySubanalytic (S i)) →
    (∀ j, GloballySubanalyticOn univ (f j)) →
    (∀ j, GloballySubanalyticOn univ (fun z => V z j)) →
      ∃ B : ℕ, ∀ p : Space k, ∃ (c : ℕ) (piece : Fin c → Set (Space 2)),
        c ≤ B ∧
        (∀ z, (∃ i, z ∈ frontier (planeFiber (S i) p)) ↔ ∃ j, z ∈ piece j) ∧
        (∀ i j, i ≠ j → Disjoint (piece i) (piece j)) ∧
        ∀ j, IsBoundaryPiece (piece j) (fun i z => f i (Fin.append p z))
          (fun z => V (Fin.append p z))

/-- Isolation in a specified, retained domain. -/
def IsIsolatedZeroWithin {n m : ℕ} (F : Space n → Space m)
    (D : Set (Space n)) (x : Space n) : Prop :=
  x ∈ D ∧ F x = 0 ∧ ∃ U ∈ 𝓝 x, ∀ y ∈ U, y ∈ D → F y = 0 → y = x

/-- The narrow local finiteness statement for arbitrary finite analytic systems. -/
def LocalIsolatedZeroFiniteness : Prop :=
  ∀ (n m : ℕ) (F : Space n → Space m) (a : Space n), AnalyticAt ℝ F a →
    ∃ r : ℝ, 0 < r ∧
      {x : Space n | x ∈ Metric.ball a r ∧ IsIsolatedZeroWithin F univ x}.Finite

/-- Open restrictions do not allow isolated analytic zeros to accumulate at an extension point. -/
def AnalyticExtensionNoAccumulation : Prop :=
  ∀ (n m : ℕ) (F : Space n → Space m) (D : Set (Space n)) (a : Space n)
    (x : ℕ → Space n),
    AnalyticAt ℝ F a → IsOpen D → Function.Injective x →
      (∀ j, IsIsolatedZeroWithin F D (x j)) → Tendsto x atTop (𝓝 a) → False

/-- Complexification of positive analytic strong units with room around the real cube. -/
def StrongUnitComplexExtension : Prop :=
  ∀ (n : ℕ) (U : Space n → ℝ), AnalyticOnNhd ℝ U (argumentCube n) →
    (∀ x ∈ argumentCube n, 0 < U x) →
      ∃ (W : Set (Fin n → ℂ)) (V : (Fin n → ℂ) → ℂ), IsOpen W ∧
        (∀ x ∈ argumentCube n, (fun j => (x j : ℂ)) ∈ W) ∧
        AnalyticOnNhd ℂ V W ∧ (∀ z ∈ W, V z ≠ 0) ∧
        ∀ x ∈ argumentCube n, V (fun j => (x j : ℂ)) = (U x : ℂ)

end Hilbert16.Preparation
