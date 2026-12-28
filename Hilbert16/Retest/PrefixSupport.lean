import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Order.PUnit
import Mathlib.Basic.Real.Basic
import Hilbert16.Retest.Support
/-!
# Successive-prefix support conditions

Finite-dimensional real exponent vectors are represented by recursive
lexicographic products. Left finiteness is imposed separately after every
fixed prefix, rather than on whole lexicographic initial segments.
-/

namespace Hilbert16.Retest

/-- Real exponent vectors with the first coordinate ordered first. -/
def FlagExponent : ℕ → Type
  | 0 => PUnit
  | n + 1 => ℝ ×ₗ FlagExponent n

noncomputable instance flagExponentLinearOrder (n : ℕ) : LinearOrder (FlagExponent n) := by
  induction n with
  | zero => exact inferInstanceAs (LinearOrder PUnit)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (LinearOrder (ℝ ×ₗ FlagExponent n))

instance flagExponentAddCommGroup (n : ℕ) : AddCommGroup (FlagExponent n) := by
  induction n with
  | zero => exact inferInstanceAs (AddCommGroup PUnit)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (AddCommGroup (ℝ ×ₗ FlagExponent n))

instance flagExponentOrderedCancelAddMonoid (n : ℕ) :
    IsOrderedCancelAddMonoid (FlagExponent n) := by
  induction n with
  | zero => exact inferInstanceAs (IsOrderedCancelAddMonoid PUnit)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (IsOrderedCancelAddMonoid (ℝ ×ₗ FlagExponent n))

/-- First coordinates attained by a support. -/
def headSupport {n : ℕ} (A : Set (FlagExponent (n + 1))) : Set ℝ :=
  (fun x => (ofLex x).1) '' A

/-- Remaining coordinates after one first coordinate has been fixed. -/
def tailSupport {n : ℕ} (A : Set (FlagExponent (n + 1))) (a : ℝ) :
    Set (FlagExponent n) :=
  {x | toLex (a, x) ∈ A}

/-- At every fixed prefix, only finitely many next coordinates lie below
any given real ceiling. -/
def PrefixLeftFinite : {n : ℕ} → Set (FlagExponent n) → Prop
  | 0, _ => True
  | _ + 1, A =>
    (∀ M : ℝ, (headSupport A ∩ Set.Iic M).Finite) ∧
      ∀ a : ℝ, PrefixLeftFinite (tailSupport A a)

/-- Successive-prefix left finiteness implies well partial ordering in
lexicographic order. -/
theorem PrefixLeftFinite.isPWO {n : ℕ} {A : Set (FlagExponent n)}
    (hA : PrefixLeftFinite A) : A.IsPWO := by
  induction n with
  | zero =>
    have hsub : A.Subsingleton :=
      fun _ _ _ _ => Subsingleton.elim (α := PUnit) _ _
    exact hsub.isPWO
  | succ n ih =>
    have hhead : (headSupport A).IsPWO := by
      apply Set.IsWF.isPWO
      rw [Set.isWF_iff_no_descending_seq]
      intro f hf hmem
      apply Set.infinite_range_of_injective hf.injective
      refine (hA.1 (f 0)).subset ?_
      rintro _ ⟨k, rfl⟩
      exact ⟨hmem k, hf.antitone (Nat.zero_le k)⟩
    exact Set.PartiallyWellOrderedOn.subsetProdLex hhead (fun a => ih (hA.2 a))

#print axioms PrefixLeftFinite.isPWO

end Hilbert16.Retest
