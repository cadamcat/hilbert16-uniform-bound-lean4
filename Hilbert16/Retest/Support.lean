import Mathlib.Algebra.Group.Submonoid.Pointwise
import Mathlib.Data.Set.MulAntidiagonal
/-!
# Finite coefficient rules for strict positive increments

An ordered word records the factors contributing to one formal coefficient.
The empty word is allowed. Zero factors are excluded by strict positivity.
-/

namespace Hilbert16.Retest

universe u

variable {Γ : Type u}

/-- Ordered decompositions of one exponent using a specified support. -/
def coefficientWords [AddMonoid Γ] (A : Set Γ) (g : Γ) : Set (List Γ) :=
  {l | (∀ a ∈ l, a ∈ A) ∧ l.sum = g}

/-- A well-partially-ordered strict-positive support has finite ordered
coefficient fibers, even in a non-Archimedean exponent group. -/
theorem finite_coefficientWords [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] {A : Set Γ} (hA : A.IsPWO)
    (hpos : ∀ a ∈ A, 0 < a) (g : Γ) : (coefficientWords A g).Finite := by
  have hclosure : (AddSubmonoid.closure A : Set Γ).IsPWO :=
    hA.addSubmonoid_closure (fun a ha => (hpos a ha).le)
  have hsum : ∀ l : List Γ, (∀ a ∈ l, a ∈ A) →
      l.sum ∈ AddSubmonoid.closure A := by
    intro l
    induction l with
    | nil => intro _; exact (AddSubmonoid.closure A).zero_mem
    | cons a l ih =>
      intro hl
      exact (AddSubmonoid.closure A).add_mem
        (AddSubmonoid.subset_closure (hl a (by simp)))
        (ih (fun b hb => hl b (by simp [hb])))
  by_cases hg : g ∈ AddSubmonoid.closure A
  · refine hclosure.isWF.induction (P := fun y => (coefficientWords A y).Finite) hg ?_
    intro y hy ih
    have hpairs := Set.AddAntidiagonal.finite_of_isPWO hA hclosure y
    have hpieces : ∀ p ∈ Set.antidiagonal A (AddSubmonoid.closure A) y,
        (List.cons p.1 '' coefficientWords A p.2).Finite := by
      intro p hp
      have hlt : p.2 < y := by
        rw [← hp.2.2]
        exact lt_add_of_pos_left p.2 (hpos p.1 hp.1)
      exact (ih p.2 hp.2.1 hlt).image (List.cons p.1)
    refine ((hpairs.biUnion hpieces).union (Set.finite_singleton [])).subset ?_
    intro l hl
    rcases hl with ⟨hletters, hvalue⟩
    cases l with
    | nil => exact Set.mem_union_right _ rfl
    | cons a l =>
      have htail : ∀ b ∈ l, b ∈ A := fun b hb => hletters b (by simp [hb])
      have hp : (a, l.sum) ∈ Set.antidiagonal A (AddSubmonoid.closure A) y :=
        ⟨hletters a (by simp), hsum l htail, hvalue⟩
      exact Set.mem_union_left _
        (Set.mem_biUnion hp ⟨l, ⟨htail, rfl⟩, rfl⟩)
  · refine Set.finite_empty.subset ?_
    intro l hl
    exact hg (hl.2 ▸ hsum l hl.1)

#print axioms finite_coefficientWords

end Hilbert16.Retest
