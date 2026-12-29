import Hilbert16.LocalElimination.TestLaws
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.History
/-! # The finite raw operands chosen from the old stage -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag₀ : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField Tag₀ F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {m n k d s : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

/-- Fix the list of raw expressions before choosing additional finite
requests or narrowing test families. Each designated operand is
computed from the actual old stage. The list can contain negative
prefixes.
Source: `04-calculus.tex:34–39,210–241,1068–1087`. -/
structure SelectedOldOperands (H : StageHistory source Y B) (size : ℕ) where
  formula : Fin size → PacketFormula (d + 1) n m k
  interpreted : ∀ i, (H.packet (formula i)).isSome

namespace SelectedOldOperands

variable {H : StageHistory source Y B} (old : SelectedOldOperands H s)

def field (i : Fin s) : RealPacketField Tag F n b :=
  (H.packet (old.formula i)).get (old.interpreted i)

end SelectedOldOperands

end Hilbert16.CleanRoom
