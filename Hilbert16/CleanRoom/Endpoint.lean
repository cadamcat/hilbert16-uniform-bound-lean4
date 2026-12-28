import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StageMaps
/-!
# Evaluation of finite charts

All index changes are read from the initial saturation and the tail
selections of the successive operations. The exact chart uses this
map, the computed scalar in slot zero, and this sequence of indices.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination

variable {Tag₀ Tag : Type} {m₀ k₀ n₀ m k n d : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {b : Space n} {P : RealPacketField Tag₀ F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

variable {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

/-- The final stage, with the original field in slot zero. Every other
slot is calculated at a preceding stage and carried by the same graph.
Source: `05-elimination.tex:48–58,623–626`. -/
structure Endpoint (source : RootCertificate P A) : Type 1 where
  Tag : Type
  m : ℕ
  k : ℕ
  n : ℕ
  d : ℕ
  F : FlagSignature m k
  b : Space n
  slots : Fin (d + 1) → RealPacketField Tag F n b
  anchors : PacketRegimeWitness (slots 0).core
  history : StageHistory source slots anchors

def StageHistory.endpoint (H : StageHistory source Y B) : Endpoint source :=
  ⟨Tag, m, k, n, d, F, b, Y, B, H⟩

def StageChain.endpoint {free : Fin k₀ ↪o Fin k} (H : StageChain source free Y B) :
    Endpoint source := (StageHistory.mk free H).endpoint

namespace Endpoint

variable (E : Endpoint source)

def field := E.slots 0
def input := E.history.input
def index := E.history.index
def oldNode := E.history.oldNode
def oldFree := E.history.oldFree

end Endpoint
end Hilbert16.CleanRoom
