import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.MapProperties
/-! # Exact retention of the original free anchors -/

noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag₀ Tag : Type} {m₀ k₀ m k n₀ n d : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {b : Space n} {P : RealPacketField Tag₀ F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

theorem Move.free_sample {l : ℕ} {c : Space l} (M : Move b c) (x : ℕ → Space (n + k))
    (a : ℕ) (i : Fin k) : M.sample k x a (Fin.natAdd l i) = x a (Fin.natAdd n i) := by
  cases M <;> simp [sample, remove, passiveInputInsert]

end Hilbert16.CleanRoom
