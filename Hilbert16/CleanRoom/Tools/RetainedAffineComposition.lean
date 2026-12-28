import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.RetainedAffine
/-! # Affine changes after a further passive insertion

The trailing old coordinates are transformed by the original affine
map. Additional earlier ordinary parameters remain fixed under every
such extension. The same property holds for the composite embedding,
including the prescribed rotation at a pending thickness.
Source: `05-elimination.tex:254–262,653–673,970–982`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {n l q : ℕ} {a b : Space n} {c d : Space l} {f g : Space q}
  {A : Space n ≃L[ℝ] Space n} {B : Space l ≃L[ℝ] Space l} {C : Space q ≃L[ℝ] Space q}
  {σ : Fin n ↪ Fin l} {τ : Fin l ↪ Fin q}

/-- The two actual retained affine maps give the same commuting
affine map on the composite embedding. -/
theorem RetainedAffine.trans (h : RetainedAffine σ a b A c d B)
    (h' : RetainedAffine τ c d B f g C) : RetainedAffine (σ.trans τ) a b A f g C := by
  refine ⟨?_,?_,?_⟩
  · intro j
    exact ⟨(h'.1 (σ j)).1.trans (h.1 j).1,(h'.1 (σ j)).2.trans (h.1 j).2⟩
  · intro x j
    change C x (τ (σ j)) = A (x ∘ τ ∘ σ) j
    rw [h'.2.1,h.2.1]
    rfl
  · intro j outside
    by_cases inTau : j ∈ range τ
    · obtain ⟨i,rfl⟩ := inTau
      have out : i ∉ range σ := by
        rintro ⟨i,rfl⟩
        exact outside ⟨i,rfl⟩
      obtain ⟨eq,fixed⟩ := h.2.2 i out
      exact ⟨(h'.1 i).1.trans (eq.trans (h'.1 i).2.symm),fun x => by rw [h'.2.1,fixed]; rfl⟩
    · exact h'.2.2 j inTau

/-- Two embeddings of the right-hand blocks compose to the
embedding of the same original trailing coordinates. -/
theorem trailing_embedding_trans
    (first : ∀ i, (σ i).val = (l-n)+i.val)
    (second : ∀ i, (τ i).val = (q-l)+i.val) :
    ∀ i, ((σ.trans τ) i).val = (q-n)+i.val := by
  have a : n ≤ l := by simpa using Fintype.card_le_of_injective σ σ.injective
  have b : l ≤ q := by simpa using Fintype.card_le_of_injective τ τ.injective
  intro i
  change (τ (σ i)).val = _
  rw [second,first]
  omega

/-- Rotation of the coordinates after a fixed prefix moves past
one extra independent outer transverse coordinate. -/
theorem PendingStep.rotation.under_one {outer : ℕ} {a b : Space n} {A : Space n ≃L[ℝ] Space n}
    {c d : Space (n+1)} {B : Space (n+1) ≃L[ℝ] Space (n+1)}
    {σ : Fin n ↪ Fin (n+1)}
    (rotation : PendingStep.rotation outer a b A)
    (retained : RetainedAffine σ a b A c d B)
    (trailing : ∀ i, (σ i).val = i.val+1) :
    PendingStep.rotation (outer+1) c d B := by
  obtain ⟨ho,atBase,read⟩ := rotation
  have ho' : outer+1<n+1 := by omega
  have rangeσ : ∀ j : Fin (n+1), j ∈ range σ ↔ 0 < j.val := by
    intro j
    constructor
    · rintro ⟨i,rfl⟩
      rw [trailing]
      omega
    · intro hj
      let i : Fin n := ⟨j.val-1,by omega⟩
      refine ⟨i,Fin.ext ?_⟩
      rw [trailing]
      dsimp [i]
      omega
  have base : B d = c := by
    funext j
    by_cases hj : 0 < j.val
    · obtain ⟨i,rfl⟩ := (rangeσ _).mpr hj
      rw [retained.2.1,show d ∘ σ = b from funext fun i => (retained.1 i).2,atBase]
      exact (retained.1 i).1.symm
    · obtain ⟨eq,fixed⟩ := retained.2.2 j (fun mem => hj ((rangeσ _).mp mem))
      rw [fixed,eq]
  refine ⟨ho',base,?_⟩
  intro x j
  by_cases hj : 0 < j.val
  · obtain ⟨i,rfl⟩ := (rangeσ _).mpr hj
    rw [retained.2.1,read]
    by_cases before : i.val < outer
    · have h' : (σ i).val < outer+1 := by rw [trailing]; omega
      simp only [before,if_pos,h',Function.comp_apply]
    · have h' : ¬ (σ i).val < outer+1 := by rw [trailing]; omega
      rw [if_neg before,if_neg h']
      by_cases last : i.val+1<n
      · have next : (σ i).val+1<n+1 := by rw [trailing]; omega
        rw [dif_pos last,dif_pos next]
        apply congrArg x
        apply Fin.ext
        have h₁ := trailing (⟨i.val+1,last⟩ : Fin n)
        have h₂ := trailing i
        exact h₁.trans (by change i.val+1+1 = (σ i).val+1; omega)
      · have next : ¬ (σ i).val+1<n+1 := by rw [trailing]; omega
        rw [dif_neg last,dif_neg next]
        apply congrArg x
        apply Fin.ext
        rw [trailing]
  · have before : j.val < outer+1 := by omega
    rw [if_pos before,(retained.2.2 j (fun mem => hj ((rangeσ _).mp mem))).2]

#print axioms RetainedAffine.trans
#print axioms PendingStep.rotation.under_one

end Hilbert16.CleanRoom
