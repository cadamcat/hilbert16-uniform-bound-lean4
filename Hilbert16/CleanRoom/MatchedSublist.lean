import Hilbert16.CleanRoom.ReplaySites
/-! # Ordered correspondence of analytic occurrences

The new calculation may have additional calls. Matching the
old occurrences in order preserves multiplicity, even when
the same analytic operation is used twice.
Source: `05-elimination.tex:264–281,310–317,452–461`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

variable {α : Type*} {β : Type*} {γ : Type*} {δ : Type*} {r : α → β → Prop} {xs x' : List α} {ys y' : List β}

def matchedSublist (r : α → β → Prop) (xs : List α) (ys : List β) : Prop :=
  ∃ zs, zs.Sublist ys ∧ List.Forall₂ r xs zs

namespace matchedSublist

theorem nil (r : α → β → Prop) (ys : List β) : matchedSublist r [] ys :=
  ⟨[], List.nil_sublist _, .nil⟩

theorem singleton {x : α} {y : β} (h : r x y) : matchedSublist r [x] [y] :=
  ⟨[y], .refl _, .cons h .nil⟩

theorem append (one : matchedSublist r xs ys) (two : matchedSublist r x' y') :
    matchedSublist r (xs ++ x') (ys ++ y') := by
  obtain ⟨us, sub, pairs⟩ := one
  obtain ⟨vs, sub', pairs'⟩ := two
  refine ⟨us ++ vs, sub.append sub', ?_⟩
  clear sub
  induction pairs with
  | nil => exact pairs'
  | cons h _ ih => exact .cons h ih

theorem smaller (all : matchedSublist r xs ys) (sub : x'.Sublist xs) :
    matchedSublist r x' ys := by
  obtain ⟨us, used, pairs⟩ := all
  suffices matchedSublist r x' us by
    obtain ⟨vs, sub', prev⟩ := this
    exact ⟨vs, sub'.trans used, prev⟩
  clear used
  induction pairs generalizing x' with
  | nil => cases sub; exact nil _ _
  | @cons x y xs us link rest ih =>
    cases sub with
    | cons _ skip =>
      obtain ⟨vs, sub', prev⟩ := ih skip
      exact ⟨vs, sub'.cons _ , prev⟩
    | cons_cons _ take =>
      obtain ⟨vs, sub', prev⟩ := ih take
      exact ⟨y :: vs, sub'.cons_cons _, .cons link prev⟩

theorem flatMap (all : matchedSublist r xs ys)
    {r' : γ → δ → Prop} {f : α → List γ} {g : β → List δ}
    (each : ∀ x y, r x y → matchedSublist r' (f x) (g y)) :
    matchedSublist r' (xs.flatMap f) (ys.flatMap g) := by
  obtain ⟨us, sub, pairs⟩ := all
  suffices matchedSublist r' (xs.flatMap f) (us.flatMap g) by
    obtain ⟨vs, sub', prev⟩ := this
    exact ⟨vs, sub'.trans (sub.flatMap g), prev⟩
  clear sub
  induction pairs with
  | nil => exact nil _ _
  | cons h _ ih => exact (each _ _ h).append ih

theorem family {s : ℕ} (f : Fin s → List α) (g : Fin s → List β)
    (each : ∀ i, matchedSublist r (f i) (g i)) :
    matchedSublist r (List.ofFn f).flatten (List.ofFn g).flatten := by
  induction s with
  | zero => simp only [List.ofFn_zero, List.flatten_nil]; exact nil _ _
  | succ s ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.flatten_cons, List.flatten_cons]
    exact (each 0).append (ih _ _ (fun i => each i.succ))

theorem unmap_left {f : γ → α} {as : List γ} {r' : γ → β → Prop}
    (all : matchedSublist r (as.map f) ys)
    (each : ∀ a b, r (f a) b → r' a b) : matchedSublist r' as ys := by
  obtain ⟨us, sub, pairs⟩ := all
  refine ⟨us, sub, ?_⟩
  clear sub
  induction as generalizing us with
  | nil => cases pairs; exact .nil
  | cons a as ih =>
    rw [List.map_cons] at pairs
    cases pairs with
    | cons h rest => exact .cons (each _ _ h) (ih _ rest)

#print axioms append
#print axioms smaller
#print axioms family
#print axioms flatMap
#print axioms unmap_left

end matchedSublist
end Hilbert16.CleanRoom
