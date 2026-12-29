import Hilbert16.CleanRoom.AnchoredMap
import Hilbert16.CleanRoom.Calculus.PreparedRetestOrigin
import Hilbert16.CleanRoom.Calculus.PreparedRouteRegularStep
import Hilbert16.CleanRoom.Calculus.PreparedRouteMove
import Hilbert16.CleanRoom.Calculus.PreparedRouteNarrow
import Hilbert16.CleanRoom.Calculus.PreparedRouteStore
/-! # The finite history of the prepared chart -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

/-- A finite positive history uses the selected products of formula
formation and regular implicit solution. The original free inputs keep
their fixed positions. Source: `04-calculus.tex:185–241,1089–1137`;
`05-elimination.tex:48–67,254–269,319–332,387–400`. -/
inductive PreparedChain {RootTag : Type} {m₀ k₀ n₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
    {P : RealPacketField RootTag F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
    (later : LaterWordsFamily) (source : RootCertificate P A) {m k : ℕ} {F : FlagSignature m k}
    (free : Fin k₀ ↪o Fin k) :
    {Tag : Type} → {n d : ℕ} → {b : Space n} →
    (Y : Fin (d + 1) → RealPacketField Tag F n b) → PacketRegimeWitness (Y 0).core → Type 1
  | start {Tag : Type} {n : ℕ} {b : Space n} {X : RealPacketField Tag F n b}
      {B : PacketRegimeWitness X.core} (origin : Origin source X B) (initial : free = origin.oldFree)
      (prepared : PreparedRawReady (@later m n k b) (fun _ : Fin 1 => X)) :
      PreparedChain (@later) source (F := F) free (d := 0) (fun _ => X) B
  | startRetested {Tag : Type} {n : ℕ} {b : Space n} {X : RealPacketField Tag F n b}
      (origin : PreparedRetestOrigin P A free X)
      (prepared : PreparedRawReady (@later m n k b) (fun _ : Fin 1 => X)) :
      PreparedChain (@later) source (F := F) free (d := 0) (fun _ => X) origin.anchorMap.anchors
  | absorb {Tag : Type} {n d : ℕ} {b : Space n}
      {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
      (history : PreparedChain (@later) source (F := F) free Y B) (prepared : PreparedRawReady (@later m n k b) Y)
      (f : PacketFormula (d + 1) n m k) (valid : Stage.wellFormed Y B f)
      (read : (PacketFormula.PreparedState.initial (A := B) prepared).Reading (f.value Y))
      (positive : (read.next.fields read.slot).Positive) :
      PreparedChain (@later) source (F := F) free read.stored read.storedMap.anchors
  | move {Tag : Type} {n l d : ℕ} {b : Space n} {c : Space l}
      {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
      (history : PreparedChain (@later) source (F := F) free Y B) (M : Move b c)
      (step : Move.PreparedMove (@later m l k c) M Y B) :
      PreparedChain (@later) source (F := F) free step.slots step.regime
  | narrow {Tag : Type} {n d : ℕ} {b : Space n}
      {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
      (history : PreparedChain (@later) source (F := F) free Y B) (U : Set (Space n)) (W : Set (Space k))
      (prepared : PreparedRawReady (@later m n k b) Y) (cut : PreparedCut Y B U W) :
      PreparedChain (@later) source (F := F) free (cut.slots prepared) (cut.scalarMap prepared).anchors
  | implicit {Tag : Type} {n d q : ℕ} {b : Space n} {u : Space q}
      {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)} {B : PacketRegimeWitness (Y 0).core}
      (history : PreparedChain (@later) source (F := F) free Y B) (idx : Fin q → Fin (d + 1))
      (ready : Stage.SolverReady Y) (regular : Stage.Regular Y idx)
      (step : PreparedRegularStep (@later m n k b) (Stage.system Y idx ready regular) Y B) :
      PreparedChain (@later) source (F := F) free step.slots step.regime
  | adjust {Tag : Type} {n d : ℕ} {b : Space n}
      {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
      (history : PreparedChain (@later) source (F := F) free Y B)
      (offset : ℕ → Space (n + k)) (small : Tendsto offset atTop (𝓝 0))
      (fixed : ∀ a i, offset a (Fin.natAdd n (free i)) = 0)
      (ok : RegimeAt (Y 0).core (fun a => B.point a + offset a)) :
      PreparedChain (@later) source (F := F) free Y ok.choose
  | subsequence {Tag : Type} {n d : ℕ} {b : Space n}
      {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
      (history : PreparedChain (@later) source (F := F) free Y B) (sub : ℕ → ℕ) (strict : StrictMono sub) :
      PreparedChain (@later) source (F := F) free Y (reindex B sub strict)

namespace PreparedChain

variable {RootTag : Type} {m₀ k₀ n₀ m k : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {P : RealPacketField RootTag F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {later : LaterWordsFamily} {source : RootCertificate P A} {free : Fin k₀ ↪o Fin k}
  {Tag : Type} {n d : ℕ} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

/-- Every graph step reads the same root scalar on its actual independent
inputs. Source: `05-elimination.tex:48–58,256–262,319–332,623–626`. -/
def rootMap : {Tag : Type} → {n d : ℕ} → {b : Space n} →
    {Y : Fin (d + 1) → RealPacketField Tag F n b} → {B : PacketRegimeWitness (Y 0).core} →
    PreparedChain later source free Y B → RealPacketMap P (Y 0)
  | _, _, _, _, _, _, .start origin _ _ =>
      ((StageHistory.start origin).anchoredMap origin.hit).toRealPacketMap
  | _, _, _, _, _, _, .startRetested origin _ => origin.anchorMap.toRealPacketMap
  | _, _, _, _, _, _, .absorb H _ _ _ read _ => H.rootMap.comp read.storedMap.toRealPacketMap
  | _, _, _, _, _, _, .move H _ step => H.rootMap.comp (step.scalarMap 0)
  | _, _, _, _, _, _, .narrow H _ _ prepared cut => H.rootMap.comp (cut.scalarMap prepared).toRealPacketMap
  | _, _, _, _, _, _, .implicit H _ _ _ step => H.rootMap.comp (step.scalarMap 0)
  | _, _, _, _, _, _, .adjust H _ _ _ _ => H.rootMap
  | _, _, _, _, _, _, .subsequence H _ _ => H.rootMap

end PreparedChain

end Hilbert16.CleanRoom
