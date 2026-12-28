import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.RetainedAffine
/-! # Uniqueness of the passive affine extension -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.RetainedAffine
open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {n l : ℕ} {σ : Fin n ↪ Fin l} {b c : Space n}
  {L : Space n ≃L[ℝ] Space n} {b' c' c'' : Space l}
  {L' L'' : Space l ≃L[ℝ] Space l}

/-- The retained affine rows and unchanged passive rows determine the
entire affine calculation, including its new ordinary base. -/
theorem unique_extension (first : RetainedAffine σ b c L b' c' L')
    (second : RetainedAffine σ b c L b' c'' L'') : c' = c'' ∧ L' = L'' := by
  constructor
  · funext j
    by_cases h : j ∈ range σ
    · obtain ⟨i,rfl⟩ := h
      exact (first.1 i).2.trans (second.1 i).2.symm
    · exact (first.2.2 j h).1.symm.trans (second.2.2 j h).1
  · ext x j
    by_cases h : j ∈ range σ
    · obtain ⟨i,rfl⟩ := h
      exact (first.2.1 x i).trans (second.2.1 x i).symm
    · exact ((first.2.2 j h).2 x).trans ((second.2.2 j h).2 x).symm

#print axioms unique_extension

end Hilbert16.CleanRoom.RetainedAffine
