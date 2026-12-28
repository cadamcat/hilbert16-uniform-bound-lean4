import Hilbert16.Retest.PrefixSupport
/-!
# Inserting unused flag levels

An insertion keeps every old exponent coordinate in order and gives each
new level exponent zero. The construction preserves successive-prefix
left finiteness, including after negative prefixes.
-/

namespace Hilbert16.Retest

/-- A finite ordered insertion of unused coordinates. -/
inductive FlagInsertion : ℕ → ℕ → Type
  | empty : FlagInsertion 0 0
  | keep {m n : ℕ} : FlagInsertion m n → FlagInsertion (m + 1) (n + 1)
  | skip {m n : ℕ} : FlagInsertion m n → FlagInsertion m (n + 1)

/-- Embed an old exponent vector by assigning zero to unused new levels. -/
def FlagInsertion.map {m n : ℕ} (e : FlagInsertion m n) :
    FlagExponent m → FlagExponent n :=
  match e with
  | .empty => id
  | .keep e => fun x => toLex ((ofLex x).1, e.map (ofLex x).2)
  | .skip e => fun x => toLex (0, e.map x)

/-- Inserting unused levels preserves the exact successive-prefix support
condition, without requiring finite whole lexicographic initial segments. -/
theorem FlagInsertion.prefixLeftFinite {m n : ℕ} (e : FlagInsertion m n)
    {A : Set (FlagExponent m)} (hA : PrefixLeftFinite A) :
    PrefixLeftFinite (e.map '' A) := by
  have hempty : ∀ k : ℕ, PrefixLeftFinite (∅ : Set (FlagExponent k)) := by
    intro k
    induction k with
    | zero => trivial
    | succ k hk =>
      constructor
      · intro M
        simpa [headSupport] using (Set.finite_empty : (∅ : Set ℝ).Finite)
      · intro a
        have ht : tailSupport (∅ : Set (FlagExponent (k + 1))) a = ∅ := by
          ext x
          change False ↔ False
          rfl
        rw [ht]
        exact hk
  induction e with
  | empty => simpa [FlagInsertion.map] using hA
  | @keep m n e ih =>
    constructor
    · intro M
      have hhead : headSupport ((FlagInsertion.keep e).map '' A) = headSupport A := by
        unfold headSupport
        rw [Set.image_image]
        rfl
      rw [hhead]
      exact hA.1 M
    · intro a
      have htail : tailSupport ((FlagInsertion.keep e).map '' A) a =
          e.map '' tailSupport A a := by
        ext x
        constructor
        · rintro ⟨v, hv, heq⟩
          have hfirst : (ofLex v).1 = a :=
            congrArg (fun t : FlagExponent (n + 1) => (ofLex t).1) heq
          refine ⟨(ofLex v).2, ?_, ?_⟩
          · change toLex (a, (ofLex v).2) ∈ A
            rw [← hfirst]
            exact hv
          · exact congrArg (fun t : FlagExponent (n + 1) => (ofLex t).2) heq
        · rintro ⟨v, hv, rfl⟩
          exact ⟨toLex (a, v), hv, rfl⟩
      rw [htail]
      exact ih (hA.2 a)
  | @skip m n e ih =>
    constructor
    · intro M
      refine (Set.finite_singleton (0 : ℝ)).subset ?_
      rintro a ⟨⟨v, ⟨x, hx, hv⟩, ha⟩, _⟩
      have hzero : (ofLex v).1 = 0 := by
        rw [← hv]
        rfl
      exact ha.symm.trans hzero
    · intro a
      by_cases ha : a = 0
      · subst a
        have htail : tailSupport ((FlagInsertion.skip e).map '' A) 0 = e.map '' A := by
          ext x
          constructor
          · rintro ⟨v, hv, heq⟩
            exact ⟨v, hv, congrArg (fun t : FlagExponent (n + 1) => (ofLex t).2) heq⟩
          · rintro ⟨v, hv, rfl⟩
            exact ⟨v, hv, rfl⟩
        rw [htail]
        exact ih hA
      · have htail : tailSupport ((FlagInsertion.skip e).map '' A) a = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro x hx
          rcases hx with ⟨v, hv, heq⟩
          have hzero : (0 : ℝ) = a :=
            congrArg (fun t : FlagExponent (n + 1) => (ofLex t).1) heq
          exact ha hzero.symm
        rw [htail]
        exact hempty n

#print axioms FlagInsertion.prefixLeftFinite

end Hilbert16.Retest
