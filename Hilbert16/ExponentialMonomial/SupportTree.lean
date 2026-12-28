import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FlagInsertion
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Packet tree of a successive-prefix support

Every coefficient array already records that only finitely many next
coordinates lie below a real ceiling after each fixed prefix. Those
coordinates are the children of a packet tree with the same terminal array.
Source: 04-calculus.tex:245–277.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Classical
open Hilbert16.Blueprint Hilbert16.Retest Set

/-- Next coordinates attained by a support after one fixed prefix.
The first coordinate is the head of the lexicographic exponent; each
later coordinate is the head of the corresponding tail. -/
def nextCoordinates : ∀ {m : ℕ}, Set (FlagExponent m) → (j : Fin m) → Space j.val → Set ℝ
  | 0, _, j, _ => Fin.elim0 j
  | _ + 1, A, ⟨0, _⟩, _ => headSupport A
  | _ + 1, A, ⟨j + 1, hj⟩, α =>
      nextCoordinates (tailSupport A (α 0)) ⟨j, Nat.lt_of_succ_lt_succ hj⟩ (Fin.tail α)

theorem nextCoordinates_zero {m : ℕ} (A : Set (FlagExponent (m + 1))) (α : Space 0) :
    nextCoordinates A ⟨0, Nat.succ_pos m⟩ α = headSupport A := rfl

theorem nextCoordinates_succ {m j : ℕ} (A : Set (FlagExponent (m + 1)))
    (hj : j + 1 < m + 1) (α : Space (j + 1)) :
    nextCoordinates A ⟨j + 1, hj⟩ α =
      nextCoordinates (tailSupport A (α 0)) ⟨j, Nat.lt_of_succ_lt_succ hj⟩ (Fin.tail α) := rfl

theorem takePrefix_apply {m : ℕ} (ν : Space m) (j : Fin m) (i : Fin j.val) :
    PacketLabel.takePrefix ν j i = ν ⟨i.val, lt_trans i.isLt j.isLt⟩ := rfl

/-- A left-finite support has finitely many children below every ceiling. -/
theorem nextCoordinates_left_finite :
    ∀ {m : ℕ} {A : Set (FlagExponent m)},
      PrefixLeftFinite A → (j : Fin m) → (α : Space j.val) → (M : ℝ) →
        (nextCoordinates A j α ∩ Iic M).Finite
  | 0, _, _, j, _, _ => Fin.elim0 j
  | m + 1, A, hA, ⟨0, _⟩, _, M => by
      have hA' : (∀ M : ℝ, (headSupport A ∩ Iic M).Finite) ∧
          ∀ a : ℝ, PrefixLeftFinite (tailSupport A a) := hA
      exact hA'.1 M
  | m + 1, A, hA, ⟨j + 1, hj⟩, α, M => by
      have hA' : (∀ M : ℝ, (headSupport A ∩ Iic M).Finite) ∧
          ∀ a : ℝ, PrefixLeftFinite (tailSupport A a) := hA
      exact nextCoordinates_left_finite (hA'.2 (α 0)) ⟨j, Nat.lt_of_succ_lt_succ hj⟩
        (Fin.tail α) M

/-- A supported exponent meets the child set at every coordinate of its prefix. -/
theorem coordinate_mem_nextCoordinates :
    ∀ {m : ℕ} {A : Set (FlagExponent m)} {ν : Space m},
      exponentOfCoordinates m ν ∈ A → (j : Fin m) →
        ν j ∈ nextCoordinates A j (PacketLabel.takePrefix ν j)
  | 0, _, _, _, j => Fin.elim0 j
  | m + 1, A, ν, hν, ⟨0, h0⟩ => by
      rw [nextCoordinates_zero]
      refine ⟨exponentOfCoordinates (m + 1) ν, hν, ?_⟩
      simp only [exponentOfCoordinates, ofLex_toLex]
      exact congrArg ν (Fin.ext rfl)
  | m + 1, A, ν, hν, ⟨j + 1, hj⟩ => by
      have hj' : j < m := Nat.lt_of_succ_lt_succ hj
      have htail : exponentOfCoordinates m (Fin.tail ν) ∈ tailSupport A (ν 0) := by
        change toLex (ν 0, exponentOfCoordinates m (Fin.tail ν)) ∈ A
        exact hν
      have hrec := coordinate_mem_nextCoordinates htail ⟨j, hj'⟩
      rw [nextCoordinates_succ]
      have h0 : (PacketLabel.takePrefix ν ⟨j + 1, hj⟩) 0 = ν 0 := by
        apply congrArg ν
        exact Fin.ext rfl
      have hcoord : ν ⟨j + 1, hj⟩ = (Fin.tail ν) ⟨j, hj'⟩ := by
        apply congrArg ν
        exact Fin.ext (by simp)
      have hprefix :
          Fin.tail (PacketLabel.takePrefix ν ⟨j + 1, hj⟩) =
            PacketLabel.takePrefix (Fin.tail ν) ⟨j, hj'⟩ := by
        funext t
        apply congrArg ν
        apply Fin.ext
        simp [Fin.val_succ]
      rw [h0, hcoord, hprefix]
      exact hrec

/-- A child coordinate is realized by some exponent in the support. -/
theorem exists_exponent_of_nextCoordinates :
    ∀ {m : ℕ} {A : Set (FlagExponent m)} (j : Fin m) (α : Space j.val) (a : ℝ),
      a ∈ nextCoordinates A j α →
        ∃ ν : Space m, exponentOfCoordinates m ν ∈ A ∧
          PacketLabel.takePrefix ν j = α ∧ ν j = a
  | 0, _, j, _, _, _ => Fin.elim0 j
  | m + 1, A, ⟨0, h0⟩, α, a, ha => by
      rw [nextCoordinates_zero, headSupport, Set.mem_image] at ha
      obtain ⟨x, hx, hhead⟩ := ha
      refine ⟨exponentCoordinates (m + 1) x, ?_, ?_, ?_⟩
      · simpa only [exponentOfCoordinates_coordinates] using hx
      · funext i
        exact Fin.elim0 i
      · simp only [exponentCoordinates]
        exact hhead
  | m + 1, A, ⟨j + 1, hj⟩, α, a, ha => by
      have hj' : j < m := Nat.lt_of_succ_lt_succ hj
      rw [nextCoordinates_succ] at ha
      obtain ⟨μ, hμ, hprefix, hlast⟩ :=
        exists_exponent_of_nextCoordinates ⟨j, hj'⟩ (Fin.tail α) a ha
      refine ⟨Fin.cons (α 0) μ, ?_, ?_, ?_⟩
      · unfold exponentOfCoordinates
        simp only [Fin.cons_zero, Fin.tail_cons]
        rw [tailSupport] at hμ
        exact hμ
      · funext t
        rw [takePrefix_apply]
        cases t using Fin.cases with
        | zero =>
            have hidx :
                (⟨(0 : Fin (j + 1)).val, lt_trans (0 : Fin (j + 1)).isLt hj⟩ : Fin (m + 1)) = 0 :=
              Fin.ext rfl
            refine (congrArg (Fin.cons (α 0) μ) hidx).trans ?_
            exact Fin.cons_zero (α := fun _ : Fin (m + 1) => ℝ) (x := α 0) (p := μ)
        | succ t =>
            have hidx :
                (⟨t.succ.val, lt_trans t.succ.isLt hj⟩ : Fin (m + 1)) =
                  (⟨t.val, lt_trans t.isLt hj'⟩ : Fin m).succ :=
              Fin.ext (by simp [Fin.val_succ])
            refine (congrArg (Fin.cons (α 0) μ) hidx).trans ?_
            rw [Fin.cons_succ]
            have ht := congrFun hprefix t
            rw [takePrefix_apply] at ht
            exact ht.trans rfl
      · have hidx : (⟨j + 1, hj⟩ : Fin (m + 1)) = (⟨j, hj'⟩ : Fin m).succ :=
          Fin.ext (by simp)
        refine (congrArg (Fin.cons (α 0) μ) hidx).trans ?_
        rw [Fin.cons_succ]
        exact hlast

/-- The packet tree whose children are exactly the coordinates present in
the support, and whose terminal array is the original coefficient array. -/
def supportTree {m n : ℕ} {b : Space n}
    (c : CoefficientArray m (ComplexOrdinaryGerm b)) : PacketTree m n b where
  children := fun _ j α => nextCoordinates (Function.support c.coeff) j α
  children_left_finite := fun _ j α M =>
    nextCoordinates_left_finite c.prefixLeftFinite j α M
  array := fun _ => c
  absent_leaf := by
    intro _ ν j hnot
    by_contra hnz
    exact hnot (coordinate_mem_nextCoordinates (Function.mem_support.mpr hnz) j)

theorem supportTree_array {m n : ℕ} {b : Space n}
    (c : CoefficientArray m (ComplexOrdinaryGerm b)) (sign : Bool) :
    (supportTree c).array sign = c := rfl

end Hilbert16.ExponentialMonomial

#print axioms Hilbert16.ExponentialMonomial.nextCoordinates_left_finite
#print axioms Hilbert16.ExponentialMonomial.coordinate_mem_nextCoordinates
#print axioms Hilbert16.ExponentialMonomial.exists_exponent_of_nextCoordinates
#print axioms Hilbert16.ExponentialMonomial.supportTree
