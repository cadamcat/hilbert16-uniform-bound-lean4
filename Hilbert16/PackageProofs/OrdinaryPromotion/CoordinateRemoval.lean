import Hilbert16.Blueprint.FlagGeometry
/-!
# Removing an analytically recoverable ordinary coordinate

Substitution of an analytic recovery formula retains the actual scales and
pulls every old background expression back to the smaller ordinary chart.
-/

noncomputable section

namespace Hilbert16.PackageProofs.OrdinaryPromotion

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- The remaining slots enumerate exactly the old slots other than the
consumed coordinate. -/
def otherOrdinaryEquiv {n : ℕ} (coordinate : Fin (n + 1)) :
    {i : Fin (n + 1) // i ≠ coordinate} ≃ Fin n :=
  (Equiv.ofBijective
    (fun a : Fin n => (⟨coordinate.succAbove a, Fin.succAbove_ne _ _⟩ :
      {i : Fin (n + 1) // i ≠ coordinate})) (by
      constructor
      · intro a b h
        exact Fin.succAbove_right_injective (congrArg Subtype.val h)
      · rintro ⟨i, hi⟩
        cases i using Fin.succAboveCases coordinate with
        | x => exact (hi rfl).elim
        | p j => exact ⟨j, rfl⟩)).symm

@[simp] theorem otherOrdinaryEquiv_values {n : ℕ} (coordinate : Fin (n + 1))
    (i : {i : Fin (n + 1) // i ≠ coordinate}) :
    coordinate.succAbove (otherOrdinaryEquiv coordinate i) = i.val :=
  congrArg Subtype.val ((otherOrdinaryEquiv coordinate).symm_apply_apply i)

end Hilbert16.PackageProofs.OrdinaryPromotion
