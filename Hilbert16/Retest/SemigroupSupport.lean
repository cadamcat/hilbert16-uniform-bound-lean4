import Hilbert16.Retest.PositiveRealWords
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
/-!
# Strict-positive semigroup supports

The additive closure of a prefix-left-finite strict-positive support is
prefix left finite. Positive first-coordinate patterns are finite within a
real budget; zero first-coordinate factors are handled in lower rank.
-/

namespace Hilbert16.Retest

open scoped Pointwise

variable {n : ℕ}

/-- Strict-positive first coordinates of a support. -/
def positiveHeadSupport (A : Set (FlagExponent (n + 1))) : Set ℝ :=
  {a | a ∈ headSupport A ∧ 0 < a}

/-- The tail Minkowski support belonging to a fixed first-coordinate word. -/
def tailPatternSupport (A : Set (FlagExponent (n + 1))) : List ℝ → Set (FlagExponent n)
  | [] => 0
  | a :: word => tailSupport A a + tailPatternSupport A word

/-- Concatenating head patterns adds their tail Minkowski supports. -/
theorem tailPatternSupport_append (A : Set (FlagExponent (n + 1)))
    (word tail : List ℝ) :
    tailPatternSupport A (word ++ tail) = tailPatternSupport A word + tailPatternSupport A tail := by
  induction word with
  | nil => simp [tailPatternSupport]
  | cons a word ih => simp only [List.cons_append, tailPatternSupport, ih, add_assoc]

/-- A fixed finite head pattern retains the support condition on its tails. -/
theorem PrefixLeftFinite.tailPatternSupport {A : Set (FlagExponent (n + 1))}
    (hA : PrefixLeftFinite A) (word : List ℝ) :
    PrefixLeftFinite (tailPatternSupport A word) := by
  induction word with
  | nil => exact PrefixLeftFinite.of_finite (Set.finite_singleton 0)
  | cons a word ih => exact (hA.2 a).add ih

/-- Every closure exponent separates into a positive-head pattern and a
zero-head tail contribution. This is an exact exponent decomposition. -/
theorem closure_head_pattern {A : Set (FlagExponent (n + 1))}
    (hnonneg : ∀ x ∈ A, 0 ≤ (ofLex x).1)
    {x : FlagExponent (n + 1)} (hx : x ∈ AddSubmonoid.closure A) :
    ∃ word : List ℝ, (∀ a ∈ word, a ∈ positiveHeadSupport A) ∧
      word.sum = (ofLex x).1 ∧
      (ofLex x).2 ∈ tailPatternSupport A word +
        (AddSubmonoid.closure (tailSupport A 0) : Set (FlagExponent n)) := by
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx =>
    by_cases hzero : (ofLex x).1 = 0
    · have htail : (ofLex x).2 ∈ tailSupport A 0 := by
        change toLex (0, (ofLex x).2) ∈ A
        rw [← hzero]
        exact hx
      refine ⟨[], by simp, hzero.symm, ?_⟩
      exact ⟨0, rfl, (ofLex x).2, AddSubmonoid.subset_closure htail, zero_add _⟩
    · have hpos : 0 < (ofLex x).1 :=
        lt_of_le_of_ne (hnonneg x hx) (Ne.symm hzero)
      refine ⟨[(ofLex x).1], ?_, by simp, ?_⟩
      · intro a ha
        have ha' : a = (ofLex x).1 := by simpa using ha
        subst a
        exact ⟨⟨x, hx, rfl⟩, hpos⟩
      · refine ⟨(ofLex x).2, ?_, 0,
          (AddSubmonoid.closure (tailSupport A 0)).zero_mem, add_zero _⟩
        exact ⟨(ofLex x).2, hx, 0, rfl, add_zero _⟩
  | zero =>
    refine ⟨[], by simp, rfl, ?_⟩
    exact ⟨0, rfl, 0, (AddSubmonoid.closure (tailSupport A 0)).zero_mem, zero_add _⟩
  | add x y _ _ ihx ihy =>
    rcases ihx with ⟨p, hp, hpsum, hptail⟩
    rcases ihy with ⟨q, hq, hqsum, hqtail⟩
    rcases hptail with ⟨u, hu, z, hz, huz⟩
    rcases hqtail with ⟨v, hv, t, ht, hvt⟩
    refine ⟨p ++ q, ?_, ?_, ?_⟩
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact hp a ha
      · exact hq a ha
    · rw [List.sum_append, hpsum, hqsum]
      rfl
    · refine ⟨u + v, ?_, z + t,
        (AddSubmonoid.closure (tailSupport A 0)).add_mem hz ht, ?_⟩
      · rw [tailPatternSupport_append]
        exact ⟨u, hu, v, hv, rfl⟩
      · calc
          (u + v) + (z + t) = (u + z) + (v + t) := (add_add_add_comm u z v t).symm
          _ = (ofLex (x + y)).2 := congrArg₂ (fun a b : FlagExponent n => a + b) huz hvt

/-- Strict-positive additive closure preserves the full successive-prefix
left-finiteness condition. No finite lexicographic initial segment is assumed. -/
theorem PrefixLeftFinite.addSubmonoid_closure {A : Set (FlagExponent n)}
    (hA : PrefixLeftFinite A) (hpos : ∀ a ∈ A, 0 < a) :
    PrefixLeftFinite (AddSubmonoid.closure A : Set (FlagExponent n)) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    have hnonneg : ∀ x ∈ A, 0 ≤ (ofLex x).1 := by
      intro x hx
      rcases Prod.Lex.lt_iff.mp (hpos x hx) with h | ⟨h, _⟩
      · exact h.le
      · exact h.le
    have hzeropos : ∀ x ∈ tailSupport A 0, 0 < x := by
      intro x hx
      rcases Prod.Lex.lt_iff.mp (hpos (toLex (0, x)) hx) with h | ⟨_, h⟩
      · exact (lt_irrefl (0 : ℝ) h).elim
      · exact h
    have hzero : PrefixLeftFinite
        (AddSubmonoid.closure (tailSupport A 0) : Set (FlagExponent n)) := ih (hA.2 0) hzeropos
    have hhead : ∀ M : ℝ, (positiveHeadSupport A ∩ Set.Iic M).Finite := by
      intro M
      refine (hA.1 M).subset ?_
      intro a ha
      exact ⟨ha.1.1, ha.2⟩
    have hheadpos : ∀ a ∈ positiveHeadSupport A, 0 < a := fun _ ha => ha.2
    constructor
    · intro M
      refine ((finite_realWordsBelow hhead hheadpos M).image List.sum).subset ?_
      rintro a ⟨⟨x, hx, hxa⟩, ha⟩
      rcases closure_head_pattern hnonneg hx with ⟨word, hword, hsum, _⟩
      exact ⟨word, ⟨hword, (hsum.trans hxa).le.trans ha⟩, hsum.trans hxa⟩
    · intro a
      have hfinite := finite_realWordsBelow hhead hheadpos a
      have hparts : PrefixLeftFinite
          (⋃ word ∈ realWordsBelow (positiveHeadSupport A) a,
            Hilbert16.Retest.tailPatternSupport A word +
              (AddSubmonoid.closure (tailSupport A 0) : Set (FlagExponent n))) :=
        PrefixLeftFinite.biUnion hfinite (fun word _ => (hA.tailPatternSupport word).add hzero)
      apply hparts.mono
      intro x hx
      rcases closure_head_pattern hnonneg hx with ⟨word, hword, hsum, htail⟩
      have hp : word ∈ realWordsBelow (positiveHeadSupport A) a := ⟨hword, hsum.le⟩
      exact Set.mem_biUnion hp htail

#print axioms tailPatternSupport_append
#print axioms PrefixLeftFinite.tailPatternSupport
#print axioms closure_head_pattern
#print axioms PrefixLeftFinite.addSubmonoid_closure

end Hilbert16.Retest
