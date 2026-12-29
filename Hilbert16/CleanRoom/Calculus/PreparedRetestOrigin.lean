import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.CleanRoom.Calculus.PreparedRetestField
/-! # The eligible saturated start of a prepared history -/

noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OneRateLayers Hilbert16.EliminationCharts
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

/-- An eligible saturation places the original free coordinates in
the flag of one tested field, with its own exact projected anchors.
Source: `04-calculus.tex:1107–1144` and `05-elimination.tex:233–262,725–729`. -/
inductive PreparedRetestOrigin {RootTag : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀}
    {b₀ : Space n₀} (P : RealPacketField RootTag F₀ n₀ b₀) (A : PacketRegimeWitness P.core) :
    {m k : ℕ} → {F : FlagSignature m k} → (free : Fin k₀ ↪o Fin k) →
    {Tag : Type} → {n : ℕ} → {b : Space n} → RealPacketField Tag F n b → Type 1
  | ofTest {C : RealFlagCoordinates F₀ n₀ b₀} {flag : RootTag = FlagLift F₀}
      {e : Joint.Presented RootTag C} {S : FlagSaturation (packetOrdinaryFlag P.core A)}
      {free : Fin k₀ ↪o Fin S.freeCount} (eligible : FloorPlan.eligible S free)
      (test : Joint.PreparedTested (P := P) (A := A) flag e S free) :
      PreparedRetestOrigin P A free test.field

namespace PreparedRetestOrigin

variable {RootTag Tag : Type} {m₀ n₀ k₀ m n k : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {b : Space n} {P : RealPacketField RootTag F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {free : Fin k₀ ↪o Fin k} {X : RealPacketField Tag F n b}

def anchorMap : PreparedRetestOrigin P A free X → AnchoredPacketMap P A X
  | .ofTest _ test => test.anchorMap

end PreparedRetestOrigin
end Hilbert16.CleanRoom
