import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Systems
/-! # Retaining passive coordinates in the affine steps -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {n l : ℕ}

/-- The old affine transformation acts on the retained indices,
and the additional ordinary coordinates are left untouched.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:254–269`. -/
def RetainedAffine (σ : Fin n ↪ Fin l) (b c : Space n)
    (L : Space n ≃L[ℝ] Space n) (b' c' : Space l) (L' : Space l ≃L[ℝ] Space l) : Prop :=
  (∀ i, b' (σ i) = b i ∧ c' (σ i) = c i) ∧
  (∀ x i, L' x (σ i) = L (x ∘ σ) i) ∧
  ∀ j, j ∉ range σ → b' j = c' j ∧ ∀ x, L' x j = x j

namespace RetainedAffine

variable {σ : Fin n ↪ Fin l} {b c : Space n} {b' c' : Space l}
  {L : Space n ≃L[ℝ] Space n} {L' : Space l ≃L[ℝ] Space l}
  (h : RetainedAffine σ b c L b' c' L')

include h

theorem project (x : Space l) :
    affineOrdinaryMap b' c' L' x ∘ σ = affineOrdinaryMap b c L (x ∘ σ) := by
  have center : c' ∘ σ = c := funext fun i => (h.1 i).2
  funext i
  simp only [Function.comp_apply, affineOrdinaryMap, Pi.add_apply, Pi.sub_apply]
  rw [(h.1 i).1, h.2.1, h.2.1, center]

theorem fixed (x : Space l) (j : Fin l) (added : j ∉ range σ) :
    affineOrdinaryMap b' c' L' x j = x j := by
  obtain ⟨eq,linear⟩ := h.2.2 _ added
  simp only [affineOrdinaryMap, Pi.add_apply, Pi.sub_apply, eq, linear, sub_self, zero_add]

#print axioms project
#print axioms fixed

end RetainedAffine
end Hilbert16.CleanRoom
