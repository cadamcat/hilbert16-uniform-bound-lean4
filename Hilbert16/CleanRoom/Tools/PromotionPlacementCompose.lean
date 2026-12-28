import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.PromotionPlacement
import Hilbert16.CleanRoom.Tools.RetainedAffineComposition
/-! # The retained logarithmic remainder after consecutive insertions

A second insertion leaves the preceding affine log remainder
unchanged on its retained coordinates and vanishes on the added
ordinary inputs. The specified residual is transported through
the very same embeddings. Source: `05-elimination.tex:100–117,138–155,254–269,970–982`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Promotion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {n l q m m' m'' k k' k'' : ℕ}
  {p : Promotion n m k} {r : Promotion l m' k'} {s : Promotion q m'' k''}
  {free : Fin k → Fin k'} {next : Fin k' → Fin k''}

theorem retains.trans (h : p.retains r free) (h' : r.retains s next) : p.retains s (next ∘ free) := by
  obtain ⟨sign,constant,σ,first,read,zero,ξ⟩ := h
  obtain ⟨sign',constant',τ,second,read',zero',ξ'⟩ := h'
  have step : ∀ i, ((σ.trans τ) i).val = (q-n)+i.val := by
    have le : n ≤ l := by simpa using Fintype.card_le_of_injective σ σ.injective
    have le' : l ≤ q := by simpa using Fintype.card_le_of_injective τ τ.injective
    intro i
    change (τ (σ i)).val = _
    rw [second,first]
    omega
  refine ⟨sign.trans sign',constant.trans constant',σ.trans τ,step,?_,?_,?_⟩
  · intro j
    exact (read' (σ j)).trans (read j)
  · intro j outside
    by_cases inRange : j ∈ range τ
    · obtain ⟨i,rfl⟩ := inRange
      have out : i ∉ range σ := by
        rintro ⟨i,rfl⟩
        exact outside ⟨i,rfl⟩
      rw [read',zero i out]
    · exact zero' _ inRange
  · cases h₀ : p.residual <;> cases h₁ : r.residual <;> cases h₂ : s.residual <;>
      simp only [h₀,h₁] at ξ <;> simp only [h₁,h₂] at ξ' <;> try contradiction <;> simp only [h₀,h₂]
    · change τ (σ _) = _
      rw [ξ,ξ']
    · exact (congrArg next ξ).trans ξ'

#print axioms retains.trans

end Hilbert16.CleanRoom.Promotion
