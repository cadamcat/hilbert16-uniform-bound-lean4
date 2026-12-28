import Hilbert16.Retest.CoefficientFiber
import Hilbert16.Retest.IncrementAlphabet
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
/-!
# Finite nonlinear implicit coefficient dependencies

After solving the exponent-zero Jacobian term, an implicit equation has
positive-seed terms of arbitrary correction degree and zero-seed terms of
degree at least two. Their actual coefficient fibers are finite. Every
correction coefficient read by such a fiber has strictly smaller exponent,
giving a finite dependency set in a well-founded positive support.
-/

noncomputable section

open scoped BigOperators

namespace Hilbert16.Retest

universe u

variable {n : ℕ} {R : Type u} {B : Set (FlagExponent n)}

/-- Nonlinear implicit terms: a seed exponent and an ordered correction
word, excluding the zero-seed constant and linear Jacobian terms. -/
def implicitCoefficientFiber (B : Set (FlagExponent n)) (g : FlagExponent n) :
    Set (FlagExponent n × List (FlagExponent n)) :=
  {p | p ∈ taylorCoefficientFiber (insert 0 B) (positiveClosureAlphabet B) g ∧
    (p.1 ≠ 0 ∨ 2 ≤ p.2.length)}

/-- Even with infinitely many seed exponents and unbounded correction
degree, each implicit coefficient has only finitely many terms. -/
theorem finite_implicitCoefficientFiber (hB : PrefixLeftFinite B)
    (hpos : ∀ b ∈ B, 0 < b) (g : FlagExponent n) :
    (implicitCoefficientFiber B g).Finite := by
  have hseed : PrefixLeftFinite (insert 0 B) := by
    simpa only [Set.singleton_union] using
      (PrefixLeftFinite.of_finite (Set.finite_singleton (0 : FlagExponent n))).union hB
  exact (finite_taylorCoefficientFiber hseed (hB.positiveClosureAlphabet hpos)
    (positiveClosureAlphabet_positive hpos) g).subset (fun _ hp => hp.1)

private theorem implicit_seed_nonnegative (hpos : ∀ b ∈ B, 0 < b)
    {g : FlagExponent n} {p : FlagExponent n × List (FlagExponent n)}
    (hp : p ∈ implicitCoefficientFiber B g) : 0 ≤ p.1 := by
  rcases Set.mem_insert_iff.mp hp.1.1 with hz | hb
  · rw [hz]
  · exact (hpos _ hb).le

private theorem letter_lt_sum_of_two_le_length (word : List (FlagExponent n))
    (hpos : ∀ b ∈ word, 0 < b) (hlen : 2 ≤ word.length)
    {a : FlagExponent n} (ha : a ∈ word) : a < word.sum := by
  cases word with
  | nil => simp at ha
  | cons b tail =>
      have htail : ∀ x ∈ tail, 0 < x := fun x hx => hpos x (List.mem_cons_of_mem _ hx)
      rcases List.mem_cons.mp ha with hhead | ha
      · rw [hhead]
        have hne : tail ≠ [] := by
          intro hz
          simp [hz] at hlen
        simpa only [List.sum_cons] using lt_add_of_pos_right b (List.sum_pos tail htail hne)
      · exact lt_of_le_of_lt (List.single_le_sum (fun x hx => (htail x hx).le) a ha)
          (by simpa only [List.sum_cons] using
            lt_add_of_pos_left tail.sum (hpos b List.mem_cons_self))

/-- Every nonlinear implicit term has a strictly positive output exponent. -/
theorem implicitCoefficientFiber_output_positive (hpos : ∀ b ∈ B, 0 < b)
    {g : FlagExponent n} {p : FlagExponent n × List (FlagExponent n)}
    (hp : p ∈ implicitCoefficientFiber B g) : 0 < g := by
  have hseed := implicit_seed_nonnegative hpos hp
  have hword : ∀ b ∈ p.2, 0 < b :=
    fun b hb => positiveClosureAlphabet_positive hpos b (hp.1.2.1 b hb)
  rw [← hp.1.2.2]
  rcases hp.2 with hne | hlen
  · exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne hseed (Ne.symm hne))
      (List.sum_nonneg (fun b hb => (hword b hb).le))
  · have hne : p.2 ≠ [] := by
      intro hz
      simp [hz] at hlen
    exact add_pos_of_nonneg_of_pos hseed (List.sum_pos p.2 hword hne)

/-- The output of every nonlinear term stays in the same positive seed
semigroup as all correction inputs. -/
theorem implicitCoefficientFiber_output_mem (hpos : ∀ b ∈ B, 0 < b)
    {g : FlagExponent n} {p : FlagExponent n × List (FlagExponent n)}
    (hp : p ∈ implicitCoefficientFiber B g) : g ∈ positiveClosureAlphabet B := by
  have hseed : p.1 ∈ AddSubmonoid.closure B := by
    rcases Set.mem_insert_iff.mp hp.1.1 with hz | hb
    · rw [hz]
      exact (AddSubmonoid.closure B).zero_mem
    · exact AddSubmonoid.subset_closure hb
  have hsum : p.2.sum ∈ AddSubmonoid.closure B := by
    have hword : ∀ b ∈ p.2, b ∈ AddSubmonoid.closure B := fun b hb => (hp.1.2.1 b hb).1
    exact (AddSubmonoid.closure B).list_sum_mem hword
  refine ⟨?_, ne_of_gt (implicitCoefficientFiber_output_positive hpos hp)⟩
  rw [← hp.1.2.2]
  exact (AddSubmonoid.closure B).add_mem hseed hsum

/-- Every correction letter read at an output is a strict predecessor.
A positive seed pays for the strict inequality; at zero seed another
positive correction letter pays for it. -/
theorem implicitCoefficientFiber_letter_lt (hpos : ∀ b ∈ B, 0 < b)
    {g : FlagExponent n} {p : FlagExponent n × List (FlagExponent n)}
    (hp : p ∈ implicitCoefficientFiber B g) {a : FlagExponent n} (ha : a ∈ p.2) :
    a < g := by
  have hseed := implicit_seed_nonnegative hpos hp
  have hword : ∀ b ∈ p.2, 0 < b :=
    fun b hb => positiveClosureAlphabet_positive hpos b (hp.1.2.1 b hb)
  rw [← hp.1.2.2]
  rcases hp.2 with hne | hlen
  · exact lt_of_le_of_lt (List.single_le_sum (fun b hb => (hword b hb).le) a ha)
      (lt_add_of_pos_left p.2.sum (lt_of_le_of_ne hseed (Ne.symm hne)))
  · exact lt_of_lt_of_le (letter_lt_sum_of_two_le_length p.2 hword hlen ha)
      (le_add_of_nonneg_left hseed)

/-- The actual correction exponents read by one implicit coefficient. -/
def implicitPredecessors (B : Set (FlagExponent n)) (g : FlagExponent n) :
    Set (FlagExponent n) :=
  ⋃ p ∈ implicitCoefficientFiber B g, {a | a ∈ p.2}

/-- An implicit coefficient reads finitely many correction coefficients,
rather than a whole possibly infinite lexicographic initial segment. -/
theorem finite_implicitPredecessors (hB : PrefixLeftFinite B)
    (hpos : ∀ b ∈ B, 0 < b) (g : FlagExponent n) :
    (implicitPredecessors B g).Finite := by
  classical
  apply (finite_implicitCoefficientFiber hB hpos g).biUnion
  intro p _
  refine p.2.toFinset.finite_toSet.subset ?_
  intro a ha
  exact List.mem_toFinset.mpr ha

/-- Every actual dependency belongs to the positive support and lies
strictly below the requested coefficient. -/
theorem implicitPredecessors_mem_lt (hpos : ∀ b ∈ B, 0 < b)
    {g a : FlagExponent n} (ha : a ∈ implicitPredecessors B g) :
    a ∈ positiveClosureAlphabet B ∧ a < g := by
  rcases Set.mem_iUnion.mp ha with ⟨p, hp⟩
  rcases Set.mem_iUnion.mp hp with ⟨hp, ha⟩
  exact ⟨hp.1.2.1 a ha, implicitCoefficientFiber_letter_lt hpos hp ha⟩

/-- The order used by implicit coefficient recursion is genuinely
well founded on the nonzero seed semigroup. -/
theorem implicitExponentWellFounded (hB : PrefixLeftFinite B)
    (hpos : ∀ b ∈ B, 0 < b) :
    WellFounded (fun a b : positiveClosureAlphabet B => a.val < b.val) :=
  (hB.positiveClosureAlphabet hpos).isPWO.isWF

/-- The nonlinear implicit coefficient formula is an actual finite sum.
The weight at a seed and degree acts on the ordered tuple of correction
coefficients; ordinary multilinear coefficients and the inverse Jacobian
can be supplied without changing its coefficient dependencies. -/
def implicitCoefficientFunctional [AddCommMonoid R]
    (hB : PrefixLeftFinite B) (hpos : ∀ b ∈ B, 0 < b)
    (weight : (seed : FlagExponent n) → (degree : ℕ) → (Fin degree → R) → R)
    (a : FlagExponent n → R) (g : FlagExponent n) : R := by
  classical
  exact ∑ p ∈ (finite_implicitCoefficientFiber hB hpos g).toFinset,
    weight p.1 p.2.length (fun j => a (p.2.get j))

/-- The finite implicit coefficient formula depends only on its actual
finite predecessor set. No arbitrary extension at other exponents matters. -/
theorem implicitCoefficientFunctional_congr [AddCommMonoid R]
    (hB : PrefixLeftFinite B) (hpos : ∀ b ∈ B, 0 < b)
    (weight : (seed : FlagExponent n) → (degree : ℕ) → (Fin degree → R) → R)
    {a b : FlagExponent n → R} {g : FlagExponent n}
    (hab : Set.EqOn a b (implicitPredecessors B g)) :
    implicitCoefficientFunctional hB hpos weight a g =
      implicitCoefficientFunctional hB hpos weight b g := by
  classical
  unfold implicitCoefficientFunctional
  apply Finset.sum_congr rfl
  intro p hp
  have hp' : p ∈ implicitCoefficientFiber B g := by simpa using hp
  congr 1
  funext j
  apply hab
  exact Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨hp', List.get_mem p.2 j⟩⟩

/-- Agreement on all strict predecessors is sufficient for agreement
of the next implicit coefficient calculation. -/
theorem implicitCoefficientFunctional_congr_lt [AddCommMonoid R]
    (hB : PrefixLeftFinite B) (hpos : ∀ b ∈ B, 0 < b)
    (weight : (seed : FlagExponent n) → (degree : ℕ) → (Fin degree → R) → R)
    {a b : FlagExponent n → R} {g : FlagExponent n}
    (hab : ∀ h ∈ positiveClosureAlphabet B, h < g → a h = b h) :
    implicitCoefficientFunctional hB hpos weight a g =
      implicitCoefficientFunctional hB hpos weight b g := by
  apply implicitCoefficientFunctional_congr hB hpos weight
  intro h hh
  exact hab h (implicitPredecessors_mem_lt hpos hh).1 (implicitPredecessors_mem_lt hpos hh).2

#print axioms finite_implicitCoefficientFiber
#print axioms implicitCoefficientFiber_output_positive
#print axioms implicitCoefficientFiber_output_mem
#print axioms implicitCoefficientFiber_letter_lt
#print axioms finite_implicitPredecessors
#print axioms implicitPredecessors_mem_lt
#print axioms implicitExponentWellFounded
#print axioms implicitCoefficientFunctional
#print axioms implicitCoefficientFunctional_congr
#print axioms implicitCoefficientFunctional_congr_lt

end Hilbert16.Retest
