import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Basic.Finite.Prod
import Hilbert16.Retest.PrefixSupport
/-!
# Algebra of successive-prefix supports

Prefix left finiteness is inherited by subsets and finite unions, and is
preserved by Minkowski addition. Negative raw exponents are allowed. The
proof works at each fixed prefix, without requiring finite lexicographic
initial segments.
-/

namespace Hilbert16.Retest

open scoped Pointwise

variable {n : ℕ}

/-- Restricting a support preserves every finite prefix section. -/
theorem PrefixLeftFinite.mono {A B : Set (FlagExponent n)}
    (hB : PrefixLeftFinite B) (hAB : A ⊆ B) : PrefixLeftFinite A := by
  induction n with
  | zero => trivial
  | succ n ih =>
    constructor
    · intro M
      refine (hB.1 M).subset ?_
      rintro a ⟨⟨x, hx, rfl⟩, ha⟩
      exact ⟨⟨x, hAB hx, rfl⟩, ha⟩
    · intro a
      exact ih (hB.2 a) (fun _ hx => hAB hx)

/-- Every finite exponent support has finite sections at every prefix. -/
theorem PrefixLeftFinite.of_finite {A : Set (FlagExponent n)} (hA : A.Finite) :
    PrefixLeftFinite A := by
  induction n with
  | zero => trivial
  | succ n ih =>
    constructor
    · intro M
      exact (hA.image (fun x => (ofLex x).1)).subset Set.inter_subset_left
    · intro a
      apply ih
      exact Set.Finite.preimage
        (f := fun x : FlagExponent n => toLex (a, x))
        (fun _ _ _ _ h => congrArg (fun z : FlagExponent (n + 1) => (ofLex z).2) h) hA

/-- A finite union retains the prefix condition even after negative prefixes. -/
theorem PrefixLeftFinite.union {A B : Set (FlagExponent n)}
    (hA : PrefixLeftFinite A) (hB : PrefixLeftFinite B) : PrefixLeftFinite (A ∪ B) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    constructor
    · intro M
      refine ((hA.1 M).union (hB.1 M)).subset ?_
      rintro a ⟨⟨x, hx, rfl⟩, ha⟩
      rcases hx with hx | hx
      · exact Or.inl ⟨⟨x, hx, rfl⟩, ha⟩
      · exact Or.inr ⟨⟨x, hx, rfl⟩, ha⟩
    · intro a
      exact ih (hA.2 a) (hB.2 a)

/-- Prefix left finiteness is closed under a union with a finite index set. -/
theorem PrefixLeftFinite.biUnion {ι : Type*} {s : Set ι} (hs : s.Finite)
    {A : ι → Set (FlagExponent n)} (hA : ∀ i ∈ s, PrefixLeftFinite (A i)) :
    PrefixLeftFinite (⋃ i ∈ s, A i) := by
  revert hA
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    intro _
    simpa using (PrefixLeftFinite.of_finite (Set.finite_empty : (∅ : Set (FlagExponent n)).Finite))
  | @insert a s _ hs ih =>
    intro hA
    have ha := hA a (Set.mem_insert a s)
    have ht := ih (fun i hi => hA i (Set.mem_insert_of_mem a hi))
    simpa only [Set.biUnion_insert] using ha.union ht

private theorem real_leftFinite_bddBelow {S : Set ℝ}
    (hS : ∀ M : ℝ, (S ∩ Set.Iic M).Finite) : BddBelow S := by
  obtain ⟨b, hb⟩ := (hS 0).bddBelow
  refine ⟨min b 0, ?_⟩
  intro a ha
  by_cases h : a ≤ 0
  · exact (min_le_left b 0).trans (hb ⟨ha, h⟩)
  · exact (min_le_right b 0).trans (le_of_not_ge h)

private theorem finite_real_addPairs_below {A B : Set ℝ}
    (hA : ∀ M : ℝ, (A ∩ Set.Iic M).Finite)
    (hB : ∀ M : ℝ, (B ∩ Set.Iic M).Finite) (M : ℝ) :
    {p : ℝ × ℝ | p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 + p.2 ≤ M}.Finite := by
  obtain ⟨a₀, ha₀⟩ := real_leftFinite_bddBelow hA
  obtain ⟨b₀, hb₀⟩ := real_leftFinite_bddBelow hB
  refine ((hA (M - b₀)).prod (hB (M - a₀))).subset ?_
  rintro ⟨a, b⟩ ⟨ha, hb, hab⟩
  refine ⟨⟨ha, ?_⟩, ⟨hb, ?_⟩⟩
  · change a ≤ M - b₀
    exact le_sub_iff_add_le.mpr ((add_le_add (le_refl a) (hb₀ hb)).trans hab)
  · change b ≤ M - a₀
    apply le_sub_iff_add_le.mpr
    calc
      b + a₀ ≤ b + a := add_le_add (le_refl b) (ha₀ ha)
      _ = a + b := add_comm b a
      _ ≤ M := hab

/-- Minkowski addition preserves the full successive-prefix support condition. -/
theorem PrefixLeftFinite.add {A B : Set (FlagExponent n)}
    (hA : PrefixLeftFinite A) (hB : PrefixLeftFinite B) : PrefixLeftFinite (A + B) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    constructor
    · intro M
      have hpairs := finite_real_addPairs_below hA.1 hB.1 M
      refine (hpairs.image (fun p : ℝ × ℝ => p.1 + p.2)).subset ?_
      rintro a ⟨⟨x, ⟨v, hv, w, hw, rfl⟩, hxa⟩, ha⟩
      have hhead : (ofLex v).1 + (ofLex w).1 = a := hxa
      refine ⟨((ofLex v).1, (ofLex w).1), ?_, ?_⟩
      · exact ⟨⟨v, hv, rfl⟩, ⟨w, hw, rfl⟩, hhead.le.trans ha⟩
      · exact hhead
    · intro a
      have hpairs : (Set.antidiagonal (headSupport A) (headSupport B) a).Finite := by
        refine (finite_real_addPairs_below hA.1 hB.1 a).subset ?_
        intro p hp
        exact ⟨hp.1, hp.2.1, hp.2.2.le⟩
      have hparts : PrefixLeftFinite
          (⋃ p ∈ Set.antidiagonal (headSupport A) (headSupport B) a,
            tailSupport A p.1 + tailSupport B p.2) :=
        PrefixLeftFinite.biUnion hpairs (fun p _ => ih (hA.2 p.1) (hB.2 p.2))
      apply hparts.mono
      intro x hx
      rcases hx with ⟨v, hv, w, hw, hsum⟩
      have hhead : (ofLex v).1 + (ofLex w).1 = a :=
        congrArg (fun z : FlagExponent (n + 1) => (ofLex z).1) hsum
      have htail : (ofLex v).2 + (ofLex w).2 = x :=
        congrArg (fun z : FlagExponent (n + 1) => (ofLex z).2) hsum
      have hp : ((ofLex v).1, (ofLex w).1) ∈
          Set.antidiagonal (headSupport A) (headSupport B) a :=
        ⟨⟨v, hv, rfl⟩, ⟨w, hw, rfl⟩, hhead⟩
      exact Set.mem_biUnion hp ⟨(ofLex v).2, hv, (ofLex w).2, hw, htail⟩

#print axioms PrefixLeftFinite.mono
#print axioms PrefixLeftFinite.of_finite
#print axioms PrefixLeftFinite.union
#print axioms PrefixLeftFinite.biUnion
#print axioms PrefixLeftFinite.add

end Hilbert16.Retest
