import Mathlib.Order.Filter.Germ.Basic
import Hilbert16.Blueprint.Systems
/-!
# Finite coefficient transport and fixed recipe diagrams

A transport acts on an already extracted array. A common primitive identifier
alone does not establish descent through an extracted array. The primitive
commutative diagrams and the operation diagrams are explicit hypotheses below.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Filter
open scoped Topology

/-- Ordinary coefficient germs form a ring; a reciprocal requires a separately
witnessed analytic unit at the ordinary limiting point. -/
abbrev OrdinaryGerm (n : ℕ) (b : Space n) := Germ (𝓝 b) ℝ

/-- Analyticity means existence of an actual analytic representative. -/
def GermAnalytic {n : ℕ} {b : Space n} (g : OrdinaryGerm n b) : Prop :=
  ∃ f : Space n → ℝ, AnalyticAt ℝ f b ∧ (f : OrdinaryGerm n b) = g

/-- First-coordinate-first lexicographic order on exponent vectors. -/
def LexLess {m : ℕ} (x y : Space m) : Prop :=
  ∃ j : Fin m, (∀ i : Fin m, i < j → x i = y i) ∧ x j < y j

/-- Left finiteness is imposed separately after every fixed prefix, not on
an entire lexicographic initial segment. -/
def PrefixLeftFinite {m : ℕ} (A : Set (Space m)) : Prop :=
  ∀ (j : Fin m) (p : Space m) (M : ℝ),
    {a : ℝ | a ≤ M ∧ ∃ ν ∈ A, ν j = a ∧ ∀ i : Fin m, i < j → ν i = p i}.Finite

/-- Full leaf arrays retain both lateral signs and analytic ordinary germs. -/
structure CoefficientArray (m n : ℕ) (b : Space n) where
  coefficient : Bool → Space m → OrdinaryGerm n b
  analytic : ∀ sign ν, GermAnalytic (coefficient sign ν)
  left_finite : ∀ sign, PrefixLeftFinite {ν | coefficient sign ν ≠ 0}

namespace CoefficientArray

def IsZero {m n : ℕ} {b : Space n} (A : CoefficientArray m n b) : Prop :=
  ∀ sign ν, A.coefficient sign ν = 0

def IsPositive {m n : ℕ} {b : Space n} (A : CoefficientArray m n b) : Prop :=
  ∀ sign ν, LexLess ν 0 → A.coefficient sign ν = 0

end CoefficientArray

/-- An actual coefficient formula on representatives, compatible with germ
equality. This accommodates Taylor derivatives and evaluation on promoted
coordinate faces as well as ordinary pullback and analytic weights.
The constructor must provide its analytic and zero laws. -/
structure GermOperator (n n' : ℕ) (b : Space n) (b' : Space n') where
  formula : (Space n → ℝ) → Space n' → ℝ
  congruent : ∀ f g, f =ᶠ[𝓝 b] g → formula f =ᶠ[𝓝 b'] formula g
  zero : formula (fun _ => 0) =ᶠ[𝓝 b'] (fun _ => 0)
  analytic : ∀ f, AnalyticAt ℝ f b → AnalyticAt ℝ (formula f) b'

namespace GermOperator

variable {n n' : ℕ} {b : Space n} {b' : Space n'}

def apply (D : GermOperator n n' b b') : OrdinaryGerm n b → OrdinaryGerm n' b' :=
  Germ.map' D.formula D.congruent

theorem map_zero (D : GermOperator n n' b b') : D.apply 0 = 0 := by
  change ((D.formula (fun _ => 0)) : OrdinaryGerm n' b') = 0
  exact Quotient.sound D.zero

end GermOperator

/-- A coefficientwise finite transport. The finite fibers encode exact
reindexing, collision sums, and finite Taylor extraction. Coefficient operators
retain their representative formulas. Construction and primitive descent are
separate obligations; merely providing a zero law does not establish them. -/
structure CoefficientTransport (m m' n n' : ℕ) (b : Space n) (b' : Space n') where
  ordinary : Space n' → Space n
  ordinary_analytic : AnalyticAt ℝ ordinary b'
  ordinary_base : ordinary b' = b
  ordinary_tendsto : Tendsto ordinary (𝓝 b') (𝓝 b)
  fiber : Bool → Space m' → Finset (Space m)
  term : Bool → Space m' → Space m → GermOperator n n' b b'

namespace CoefficientTransport

variable {m m' n n' : ℕ} {b : Space n} {b' : Space n'}

def apply (T : CoefficientTransport m m' n n' b b')
    (A : Bool → Space m → OrdinaryGerm n b) :
    Bool → Space m' → OrdinaryGerm n' b' :=
  fun sign μ => ∑ ν ∈ T.fiber sign μ,
    (T.term sign μ ν).apply (A sign ν)

/-- A transport preserves zero because its finite coefficient formulas do. -/
theorem map_zero (T : CoefficientTransport m m' n n' b b') :
    T.apply (fun _ _ => 0) = fun _ _ => 0 := by
  funext sign μ
  simp [apply, GermOperator.map_zero]

end CoefficientTransport

/-- A fixed finite chart recipe. Operation identifiers must include their
ambient chart, independent slots, selected graph branch, and limiting root.
Coordinate derivatives on opposite sides of a retest may have different
operation interpretations, related by the recorded finite chain rule. -/
inductive FiniteRecipe (Primitive Operation : Type) (arity : Operation → ℕ) where
  | primitive (p : Primitive)
  | operation (op : Operation) (arguments : Fin (arity op) → FiniteRecipe Primitive Operation arity)

namespace FiniteRecipe

variable {Primitive Operation A B : Type} {arity : Operation → ℕ}

def evaluate (primitive : Primitive → A)
    (operation : ∀ op, (Fin (arity op) → A) → A) :
    FiniteRecipe Primitive Operation arity → A
  | .primitive p => primitive p
  | .operation op args => operation op (fun i => evaluate primitive operation (args i))

/-- The generic induction through a fixed recipe. The difficult inputs are
the primitive descent diagrams and the coordinate-aware operation diagrams;
neither is inferred from numerical closeness of realized functions. -/
theorem transport_evaluate (transport : A → B)
    (sourcePrimitive : Primitive → A) (targetPrimitive : Primitive → B)
    (sourceOperation : ∀ op, (Fin (arity op) → A) → A)
    (targetOperation : ∀ op, (Fin (arity op) → B) → B)
    (hprimitive : ∀ p, targetPrimitive p = transport (sourcePrimitive p))
    (hoperation : ∀ op args,
      targetOperation op (fun i => transport (args i)) = transport (sourceOperation op args))
    (recipe : FiniteRecipe Primitive Operation arity) :
    evaluate targetPrimitive targetOperation recipe =
      transport (evaluate sourcePrimitive sourceOperation recipe) := by
  induction recipe with
  | primitive p => exact hprimitive p
  | operation op args ih =>
    change targetOperation op (fun i => evaluate targetPrimitive targetOperation (args i)) = _
    simp_rw [ih]
    exact hoperation op _

end FiniteRecipe

end Hilbert16.Blueprint
