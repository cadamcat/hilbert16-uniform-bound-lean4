import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Store
/-! # Cancellation of opposite monomial orders on both determinations -/

noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}

theorem negate_order (γ : Space m) :
    exponentOfCoordinates m (-γ) = -exponentOfCoordinates m γ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change toLex (-(γ 0), exponentOfCoordinates m (-Fin.tail γ)) =
      toLex (-(γ 0), -exponentOfCoordinates m (Fin.tail γ))
    rw [ih]

namespace PacketFormula

variable (Y : Fin (d + 1) → RealPacketField Tag F n b) (A : PacketRegimeWitness (Y 0).core)
  {R : RealPacketField Tag F n b}

open private operation_done from Hilbert16.CleanRoom.PacketFormula

end PacketFormula
end Hilbert16.CleanRoom
