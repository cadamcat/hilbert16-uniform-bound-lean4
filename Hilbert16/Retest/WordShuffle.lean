import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.List.Count
import Hilbert16.Retest.JetProduct
import Hilbert16.Retest.Support
import Hilbert16.Retest.TaylorWordProduct
/-!
# Ordered shuffle multiplicities for coefficient words

Ordered shuffles retain repetitions when different positional choices
give the same output word. Their multiplicities match the positional
partitions in the finite jet product rule. Strict-positive word finiteness
also makes the corresponding pairs of coefficient words finite.
-/

namespace Hilbert16.Retest

universe u

/-- All order-preserving interleavings of two words, retaining multiplicity. -/
def wordShuffles {α : Type u} : List α → List α → List (List α)
  | [], right => [right]
  | a :: left, [] => [a :: left]
  | a :: left, b :: right =>
      (wordShuffles left (b :: right)).map (List.cons a) ++
        (wordShuffles (a :: left) right).map (List.cons b)
termination_by left right => left.length + right.length

@[simp]
theorem wordShuffles_nil_right {α : Type u} (left : List α) :
    wordShuffles left [] = [left] := by
  cases left <;> simp [wordShuffles]

/-- Choosing the positions occupied by the left word counts every shuffle. -/
theorem length_wordShuffles {α : Type u} (left right : List α) :
    (wordShuffles left right).length = (left.length + right.length).choose left.length := by
  induction left generalizing right with
  | nil => simp [wordShuffles]
  | cons a left ih =>
      induction right with
      | nil => simp
      | cons b right ihr =>
          simp only [wordShuffles, List.length_append, List.length_map, ih, ihr, List.length_cons]
          simp only [Nat.add_succ, Nat.succ_add, Nat.choose_succ_succ]

/-- Counting an output shuffle is the same as counting its positional
two-part partition. Repeated labels are counted at every position. -/
theorem wordShuffles_multiplicity {α : Type u} [DecidableEq α]
    (left right word : List α) :
    (wordShuffles left right).countP (fun w => decide (w = word)) =
      (derivativePartitions word).countP (fun p => decide (p = (left, right))) := by
  induction word generalizing left right with
  | nil =>
      cases left <;> cases right <;>
        simp [wordShuffles, derivativePartitions, List.countP_map, Function.comp_def]
  | cons x word ih =>
      have ihc (l r : List α) :
          (wordShuffles l r).countP (fun w => decide (w = word)) =
            (derivativePartitions word).countP
              (fun p => decide (p.1 = l) && decide (p.2 = r)) := by
        simpa only [Prod.ext_iff, Bool.decide_and] using ih l r
      cases left with
      | nil =>
          cases right with
          | nil =>
              simp [derivativePartitions, List.countP_map, Function.comp_def]
          | cons b right =>
              by_cases hb : b = x
              · subst b
                simpa [wordShuffles, derivativePartitions, List.countP_map,
                  Function.comp_def, Prod.ext_iff] using ih [] right
              · simp [wordShuffles, derivativePartitions, List.countP_map,
                  Function.comp_def, Prod.ext_iff, hb, Ne.symm hb]
      | cons a left =>
          cases right with
          | nil =>
              by_cases ha : a = x
              · subst a
                simpa [derivativePartitions, List.countP_map,
                  Function.comp_def, Prod.ext_iff] using ih left []
              · simp [derivativePartitions, List.countP_map,
                  Function.comp_def, Prod.ext_iff, ha, Ne.symm ha]
          | cons b right =>
              have hxa : x = a ↔ a = x := eq_comm
              have hxb : x = b ↔ b = x := eq_comm
              by_cases ha : a = x <;> by_cases hb : b = x <;>
                simp [wordShuffles, derivativePartitions, List.countP_map,
                  Function.comp_def, Prod.ext_iff, ha, hb, hxa, hxb, ihc]

/-- Every shuffle has exactly the combined sum of its two input words. -/
theorem sum_mem_wordShuffles {Γ : Type u} [AddCommMonoid Γ]
    (left right : List Γ) {word : List Γ} (h : word ∈ wordShuffles left right) :
    word.sum = left.sum + right.sum := by
  induction left generalizing right word with
  | nil =>
      have hw : word = right := by simpa [wordShuffles] using h
      simp [hw]
  | cons a left ih =>
      induction right generalizing word with
      | nil =>
          have hw : word = a :: left := by simpa [wordShuffles] using h
          simp [hw]
      | cons b right ihr =>
          simp only [wordShuffles, List.mem_append, List.mem_map] at h
          rcases h with ⟨tail, ht, rfl⟩ | ⟨tail, ht, rfl⟩
          · rw [List.sum_cons, ih _ ht]
            simp [add_assoc]
          · rw [List.sum_cons, ihr ht]
            simp [add_assoc, add_left_comm]

/-- A shuffle uses precisely the input alphabet; no new support letter
can appear when positional product terms are regrouped. -/
theorem letters_mem_wordShuffles {α : Type u} (left right : List α)
    {word : List α} (h : word ∈ wordShuffles left right) :
    ∀ b ∈ word, b ∈ left ∨ b ∈ right := by
  induction left generalizing right word with
  | nil =>
      have hw : word = right := by simpa [wordShuffles] using h
      subst word
      exact fun b hb => Or.inr hb
  | cons a left ih =>
      induction right generalizing word with
      | nil =>
          have hw : word = a :: left := by simpa using h
          subst word
          exact fun b hb => Or.inl hb
      | cons b right ihr =>
          simp only [wordShuffles, List.mem_append, List.mem_map] at h
          rcases h with ⟨tail, ht, rfl⟩ | ⟨tail, ht, rfl⟩
          · intro z hz
            rcases List.mem_cons.mp hz with rfl | hz
            · exact Or.inl List.mem_cons_self
            · rcases ih _ ht z hz with hl | hr
              · exact Or.inl (List.mem_cons_of_mem _ hl)
              · exact Or.inr hr
          · intro z hz
            rcases List.mem_cons.mp hz with rfl | hz
            · exact Or.inr List.mem_cons_self
            · rcases ihr ht z hz with hl | hr
              · exact Or.inl hl
              · exact Or.inr (List.mem_cons_of_mem _ hr)

/-- Pairs of support words with a specified combined exponent. -/
def pairedCoefficientWords {Γ : Type u} [AddMonoid Γ] (B : Set Γ) (g : Γ) :
    Set (List Γ × List Γ) :=
  {p | (∀ b ∈ p.1, b ∈ B) ∧ (∀ b ∈ p.2, b ∈ B) ∧ p.1.sum + p.2.sum = g}

/-- Appending the words and remembering a finite split position proves
finiteness without assuming that the seed alphabet itself is finite. -/
theorem finite_pairedCoefficientWords {Γ : Type u}
    [AddCommMonoid Γ] [LinearOrder Γ] [IsOrderedCancelAddMonoid Γ]
    {B : Set Γ} (hB : B.IsPWO) (hpos : ∀ b ∈ B, 0 < b) (g : Γ) :
    (pairedCoefficientWords B g).Finite := by
  have hpieces : ∀ w ∈ coefficientWords B g,
      ((fun k : ℕ => (w.take k, w.drop k)) '' Set.Iic w.length).Finite := by
    intro w _
    exact (Set.finite_Iic w.length).image _
  refine ((finite_coefficientWords hB hpos g).biUnion hpieces).subset ?_
  rintro ⟨left, right⟩ ⟨hl, hr, hsum⟩
  have hw : left ++ right ∈ coefficientWords B g := by
    refine ⟨?_, ?_⟩
    · intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact hl b hb
      · exact hr b hb
    · simpa only [List.sum_append] using hsum
  refine Set.mem_biUnion hw ⟨left.length, ?_, ?_⟩
  · simp only [Set.mem_Iic, List.length_append]
    exact Nat.le_add_right _ _
  · simp

/-- A shuffle count cancels the real reciprocal-factorial ratio in the
normalized positional product rule. -/
theorem shuffle_factorial_ratio (m n : ℕ) :
    (((m + n).choose m : ℕ) : ℝ) *
      (((m.factorial : ℝ) * (n.factorial : ℝ)) / ((m + n).factorial : ℝ)) = 1 := by
  have hn : (m + n).choose m * m.factorial * n.factorial = (m + n).factorial := by
    simpa only [Nat.add_sub_cancel_left] using
      (Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right m n))
  have hr : (((m + n).choose m : ℕ) : ℝ) *
      (m.factorial : ℝ) * (n.factorial : ℝ) = ((m + n).factorial : ℝ) := by
    exact_mod_cast hn
  rw [← mul_div_assoc, ← mul_assoc, hr,
    div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]

#print axioms length_wordShuffles
#print axioms wordShuffles_multiplicity
#print axioms sum_mem_wordShuffles
#print axioms letters_mem_wordShuffles
#print axioms finite_pairedCoefficientWords
#print axioms shuffle_factorial_ratio

end Hilbert16.Retest
