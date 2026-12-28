import Hilbert16.PackageProofs.OrdinaryPromotion.CoordinateRemoval
noncomputable section

namespace Hilbert16.PackageProofs.OrdinaryPromotion

open Hilbert16.Blueprint

/-- The retained old ordinary slots embed after adding a residual slot and
removing the consumed slot. -/
def promotedRetainedOrdinary {n : ℕ} (coordinate : Fin (n + 1)) :
    {i : Fin (n + 1) // i ≠ coordinate} ↪ Fin (n + 1) where
  toFun i := otherOrdinaryEquiv coordinate.castSucc ⟨i.val.castSucc, by
    intro h
    exact i.property (Fin.ext (congrArg (fun j : Fin ((n + 1) + 1) => j.val) h))⟩
  inj' := by
    intro a b h
    have hab := (otherOrdinaryEquiv coordinate.castSucc).injective h
    exact Subtype.ext (Fin.ext (congrArg (fun i => i.val.val) hab))

@[simp] theorem promotedRetainedOrdinary_values {n : ℕ} (coordinate : Fin (n + 1))
    (i : {i : Fin (n + 1) // i ≠ coordinate}) :
    coordinate.castSucc.succAbove (promotedRetainedOrdinary coordinate i) = i.val.castSucc :=
  otherOrdinaryEquiv_values _ _


end Hilbert16.PackageProofs.OrdinaryPromotion
