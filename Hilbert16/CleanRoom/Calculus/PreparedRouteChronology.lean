import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.CleanRoom.Calculus.PreparedRetestOrigin
import Hilbert16.CleanRoom.Calculus.PreparedRouteHistory
/-! # The chronological positions of the prepared calculation -/

noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {T : Type} {m₀ k₀ n₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {later : LaterWordsFamily} {source : RootCertificate P A}

/-- A prepared endpoint packages its actual list, anchors and history.
Source: `05-elimination.tex:48–67,254–269,653–673`. -/
structure PreparedEndpoint (later : LaterWordsFamily) (source : RootCertificate P A) where
  Tag : Type
  m : ℕ
  k : ℕ
  n : ℕ
  d : ℕ
  F : FlagSignature m k
  b : Space n
  slots : Fin (d + 1) → RealPacketField Tag F n b
  anchors : PacketRegimeWitness (slots 0).core
  oldFree : Fin k₀ ↪o Fin k
  chain : PreparedChain later source oldFree slots anchors

namespace PreparedChain

variable {Tag : Type} {m k n d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  {free : Fin k₀ ↪o Fin k}

end PreparedChain

namespace PreparedPosition

end PreparedPosition

namespace PreparedChain

variable {Tag : Type} {m k n d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  {free : Fin k₀ ↪o Fin k}

end PreparedChain

namespace PreparedEndpoint

end PreparedEndpoint

end Hilbert16.CleanRoom
