import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.Retest.Support
/-! # The finite Taylor words under insertion of zero exponent coordinates -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set

private theorem list_from_image {α β : Type*} (e : α → β) (S : Set α) (w : List β)
    (letters : ∀ a ∈ w, a ∈ e '' S) :
    ∃ v : List α, (∀ a ∈ v, a ∈ S) ∧ v.map e = w := by
  induction w with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons a w ih =>
    obtain ⟨b, hb, rfl⟩ := letters a (by simp)
    obtain ⟨v, h, rfl⟩ := ih (fun c hc => letters c (List.mem_cons_of_mem _ hc))
    exact ⟨b :: v, fun x hx => (List.mem_cons.mp hx).elim (fun eq => eq.symm ▸ hb) (h x), rfl⟩

private theorem map_word_sum {α β : Type*} [AddMonoid α] [AddMonoid β] (e : α →+ β)
    (w : List α) : (w.map e).sum = e w.sum := by
  induction w with
  | nil => exact (map_zero e).symm
  | cons a w ih => simp only [List.map_cons, List.sum_cons, ih, map_add]

/-- Every contributing word at a retained target is the same word of the original
exponents. Applying the insertion map to each letter gives the bijection of words.
Source: `04-calculus.tex:245–285,1121–1133`. -/
theorem coefficientWords_image {α β : Type*} [AddMonoid α] [AddMonoid β]
    (e : α →+ β) (injective : Function.Injective e) (S : Set α) (v : α) :
    Retest.coefficientWords (e '' S) (e v) = List.map e '' Retest.coefficientWords S v := by
  ext w
  constructor
  · intro hw
    obtain ⟨t, leaves, rfl⟩ := list_from_image e S w hw.1
    exact ⟨t, ⟨leaves, injective ((map_word_sum e t).symm.trans hw.2)⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨?_, (map_word_sum e t).trans (congrArg e ht.2)⟩
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact ⟨b, ht.1 b hb, rfl⟩

/-- An inserted exponent outside the retained image has no contributing Taylor word,
including the empty word whose sum is zero. Source: `04-calculus.tex:245–285,1121–1133`. -/
theorem coefficientWords_outside {α β : Type*} [AddMonoid α] [AddMonoid β]
    (e : α →+ β) (S : Set α) {v : β} (outside : v ∉ range e) :
    Retest.coefficientWords (e '' S) v = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro w hw
  obtain ⟨t, _, rfl⟩ := list_from_image e S w hw.1
  exact outside ⟨t.sum, (map_word_sum e t).symm.trans hw.2⟩

#print axioms coefficientWords_image
#print axioms coefficientWords_outside

end Hilbert16.CleanRoom
