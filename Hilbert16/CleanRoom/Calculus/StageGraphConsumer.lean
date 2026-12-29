import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.ImplicitGraphPacketAtlases.ImplicitGraphPacketAtlases
import Hilbert16.CleanRoom.Calculus.HistoryResidual
import Hilbert16.ImplicitRoots.Defects
import Hilbert16.CleanRoom.GraphAssembly
import Hilbert16.CleanRoom.Calculus.SelectedOldOperands
/-! # The common inverse graph of a stage -/

noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag₀ : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField Tag₀ F₀ n₀ b₀} {A : PacketRegimeWitness P.core} {origin : RootCertificate P A}
  {Tag : Type} {m n k q d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core}

namespace SelectedOldOperands

/-- The stored operands of a stage are its base formulas in their given order.
Source: `04-calculus.tex:210–241,1068–1105`. -/
def stored (H : StageHistory origin Y B) : SelectedOldOperands H (d + 1) where
  formula := PacketFormula.base
  interpreted := fun _ => rfl

@[simp] theorem stored_field (H : StageHistory origin Y B) (i : Fin (d + 1)) :
    (stored H).field i = Y i := rfl

end SelectedOldOperands

end Hilbert16.CleanRoom
