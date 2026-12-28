import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestAffineChoice
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.ReplayTrackSteps
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.StepIndex
/-! # The common coordinates of a lifted affine change

Extend the given transformation along the ordinary embedding.
Selection commutes with the two affine input maps, including the
free block, and the extra first coordinate remains fixed.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:254–269,319–332`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.RetainedAffine

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {n l k K : ℕ} {σ : Fin n ↪ Fin l} {b c : Space n} {b' c' : Space l}
  {L : Space n ≃L[ℝ] Space n} {L' : Space l ≃L[ℝ] Space l}

theorem project_input (ret : RetainedAffine σ b c L b' c' L') (τ : Fin k → Fin K)
    (x : Space (l + K)) :
    select σ τ (affinePacketInput K b' c' L' x) =
      affinePacketInput k b c L (select σ τ x) := by
  funext j
  induction j using Fin.addCases with
  | left j =>
    rw [select_ordinary, affinePacketInput_ordinary, affinePacketInput_ordinary]
    have eq : (fun i => select σ τ x (Fin.castAdd k i)) =
        (fun i => x (Fin.castAdd K i)) ∘ σ := by
      funext i
      rw [select_ordinary]
      rfl
    rw [eq]
    exact congrFun (ret.project (fun i => x (Fin.castAdd K i))) j
  | right j => rw [select_free, affinePacketInput_free, affinePacketInput_free, select_free]

theorem fixed_first (ret : RetainedAffine σ b c L b' c' L')
    (order : ∀ i, (σ i).val = 1 + i.val) {j : Fin l} (first : j.val = 0)
    (x : Space (l + K)) :
    affinePacketInput K b' c' L' x (Fin.castAdd K j) = x (Fin.castAdd K j) := by
  have added : j ∉ range σ := by
    rintro ⟨i, rfl⟩
    have := order i
    omega
  rw [affinePacketInput_ordinary]
  exact ret.fixed _ j added

theorem input_injective (b c : Space n) (L : Space n ≃L[ℝ] Space n) (k : ℕ) :
    Function.Injective (affinePacketInput k b c L) := by
  have undo (x : Space (n + k)) : affinePacketInput k c b L.symm (affinePacketInput k b c L x) = x := by
    simpa using affinePacketInput_inverse (k := k) c b L.symm x
  exact Function.LeftInverse.injective undo

#print axioms project_input
#print axioms fixed_first
#print axioms input_injective

end Hilbert16.CleanRoom.RetainedAffine
