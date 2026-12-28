import Hilbert16.CleanRoom.Tools.RetestTaylorCutoffPerm
import Hilbert16.ExponentialMonomial.TaylorTerms
/-! # Finite sums of retained Taylor rows, including zero inserted rows -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.ExponentialMonomial.TaylorSeries
open Set Classical Hilbert16.Blueprint

private theorem flatMap_filter_empty {α β : Type} (P : α → Bool) (xs : List α) (f : α → List β)
    (empty : ∀ a ∈ xs, P a = false → f a = []) : (xs.filter P).flatMap f = xs.flatMap f := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have tail := ih (fun a ha => empty a (List.mem_cons_of_mem _ ha))
    cases h : P a
    · have first := empty a (List.mem_cons_self ..) h
      simp [List.filter_cons,h,List.flatMap_cons,first,tail]
    · simp [List.filter_cons,h,List.flatMap_cons,tail]

/-- The order of a finite retained row is immaterial for its list sum,
provided newly inserted entries contribute empty lists. -/
theorem perm_flatMap_retained {α β γ : Type} (e : α ↪ β) (xs : List α) (ys : List β)
    (hx : xs.Nodup) (hy : ys.Nodup) (coveredX : ∀ a, a ∈ xs) (coveredY : ∀ b, b ∈ ys)
    (f : α → List γ) (g : β → List γ)
    (same : ∀ a, (f a).Perm (g (e a))) (fresh : ∀ b ∉ range e, g b = []) :
    (xs.flatMap f).Perm (ys.flatMap g) := by
  let pred := fun b => decide (b ∈ range e)
  have permutation : (xs.map e).Perm (ys.filter pred) := by
    apply (List.perm_ext_iff_of_nodup (hx.map e.injective) (hy.filter pred)).mpr
    intro b
    simp only [List.mem_map,List.mem_filter,coveredY,true_and,pred,decide_eq_true_eq]
    constructor
    · rintro ⟨a,_,rfl⟩
      exact ⟨a,rfl⟩
    · rintro ⟨a,rfl⟩
      exact ⟨a,coveredX a,rfl⟩
  have first := List.Perm.flatMap_left xs (fun a _ => same a)
  have next : (xs.flatMap (fun a => g (e a))).Perm ((ys.filter pred).flatMap g) := by
    have read := permutation.flatMap_right g
    rwa [List.flatMap_map] at read
  have last := flatMap_filter_empty pred ys g (fun b _ h => fresh b (by simpa [pred] using h))
  exact (first.trans next).trans (last ▸ List.Perm.refl _)

variable {m d : ℕ}

/-- After taking the common cutoff, compare the actual row lists without
requiring the syntactic number of children of an unused row to be zero. -/
theorem PermBelow.flatMap_retained {α β : Type} (e : α ↪ β) (xs : List α) (ys : List β)
    (hx : xs.Nodup) (hy : ys.Nodup) (coveredX : ∀ a, a ∈ xs) (coveredY : ∀ b, b ∈ ys)
    (M : ℝ) (f : α → TaylorSeries m d) (g : β → TaylorSeries m d)
    (same : ∀ a, PermBelow M (f a) (g (e a)))
    (fresh : ∀ b ∉ range e, truncate M (g b) = []) :
    PermBelow M (xs.flatMap f) (ys.flatMap g) := by
  unfold PermBelow truncate at *
  rw [List.filter_flatMap,List.filter_flatMap]
  exact perm_flatMap_retained e xs ys hx hy coveredX coveredY _ _ same fresh

#print axioms perm_flatMap_retained
#print axioms PermBelow.flatMap_retained

end Hilbert16.ExponentialMonomial.TaylorSeries
