import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Support
import Mathlib.Order.Hom.Basic
import Hilbert16.Retest.FlagInsertion
import Hilbert16.Retest.PrefixSupport
/-!
# Exact coefficient extension along unused levels

Unused flag insertions preserve exponent addition and order. Extending a
coefficient array by zero carries its support exactly to the old exponent
image, so distinct old leaves are retained and all other leaves are zero.
-/

namespace Hilbert16.Retest

universe u

variable {m n : ℕ}

/-- An unused flag insertion is an order embedding of exponent vectors. -/
noncomputable def FlagInsertion.orderEmbedding (e : FlagInsertion m n) :
    FlagExponent m ↪o FlagExponent n :=
  OrderEmbedding.ofStrictMono e.map (by
    induction e with
    | empty => exact fun _ _ h => h
    | keep e ih =>
      intro x y h
      rcases Prod.Lex.lt_iff.mp h with hhead | ⟨hhead, htail⟩
      · exact Prod.Lex.lt_iff.mpr (Or.inl hhead)
      · exact Prod.Lex.lt_iff.mpr (Or.inr ⟨hhead, ih htail⟩)
    | skip e ih =>
      intro x y h
      exact Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, ih h⟩))

/-- The same explicit insertion preserves zero and exponent addition. -/
def FlagInsertion.addMonoidHom (e : FlagInsertion m n) :
    FlagExponent m →+ FlagExponent n where
  toFun := e.map
  map_zero' := by
    induction e with
    | empty => rfl
    | keep e ih =>
      change toLex (0, e.map 0) = toLex (0, 0)
      rw [ih]
    | skip e ih =>
      change toLex (0, e.map 0) = toLex (0, 0)
      rw [ih]
  map_add' := by
    intro x y
    induction e with
    | empty => rfl
    | keep e ih =>
      change toLex ((ofLex x).1 + (ofLex y).1,
        e.map ((ofLex x).2 + (ofLex y).2)) =
        toLex ((ofLex x).1 + (ofLex y).1, e.map (ofLex x).2 + e.map (ofLex y).2)
      rw [ih]
    | skip e ih =>
      change toLex (0, e.map (x + y)) = toLex (0 + 0, e.map x + e.map y)
      rw [ih, zero_add]

/-- Extend coefficients by zero off the embedded old exponent vectors. -/
noncomputable def FlagInsertion.extendCoefficients {R : Type u} [AddCommMonoid R]
    (e : FlagInsertion m n) : (FlagExponent m → R) →+ (FlagExponent n → R) where
  toFun c := Function.extend e.map c 0
  map_zero' := Function.extend_zero e.map
  map_add' c d := by
    simpa using Function.extend_add e.map c d (0 : FlagExponent n → R) 0

/-- No old support leaf is identified or lost by unused-level extension,
and every exponent outside its image has zero coefficient. -/
theorem FlagInsertion.support_extendCoefficients {R : Type u} [AddCommMonoid R]
    (e : FlagInsertion m n) (c : FlagExponent m → R) :
    Function.support (e.extendCoefficients c) = e.map '' Function.support c := by
  classical
  have hinj : Function.Injective e.map := e.orderEmbedding.injective
  ext g
  constructor
  · intro hg
    by_cases he : ∃ a, e.map a = g
    · rcases he with ⟨a, rfl⟩
      change Function.extend e.map c 0 (e.map a) ≠ 0 at hg
      rw [hinj.extend_apply] at hg
      exact ⟨a, hg, rfl⟩
    · change Function.extend e.map c 0 g ≠ 0 at hg
      exact False.elim
        (hg (Function.extend_apply' (f := e.map) c (0 : FlagExponent n → R) g he))
  · rintro ⟨a, ha, rfl⟩
    change Function.extend e.map c 0 (e.map a) ≠ 0
    rw [hinj.extend_apply]
    exact ha

#print axioms FlagInsertion.orderEmbedding
#print axioms FlagInsertion.addMonoidHom
#print axioms FlagInsertion.extendCoefficients
#print axioms FlagInsertion.support_extendCoefficients

end Hilbert16.Retest
