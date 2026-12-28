import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchoredMap
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.PreparedRetestOrigin
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaReads
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaState
import Hilbert16.CleanRoom.Calculus.PreparedRouteMove
import Hilbert16.CleanRoom.Calculus.PreparedRouteNarrow
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.Calculus.PreparedRouteRegularStep
import Hilbert16.CleanRoom.Calculus.PreparedRouteStore
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.LocalElimination.TestLaws
/-! # The finite history of the prepared chart -/

set_option autoImplicit false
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

theorem ready (H : PreparedChain later source free Y B) :
    PreparedRawReady (@later m n k b) Y ∧ ∀ i, (Y i).Positive := by
  induction H with
  | start origin _ prepared => exact ⟨prepared, fun _ => origin.positive⟩
  | startRetested _ prepared => exact ⟨prepared, fun _ => prepared.2.1⟩
  | absorb _ _ _ _ read positive ih =>
    obtain ⟨prepared, solver⟩ := read.stored_ready ih.2 positive
    exact ⟨prepared, solver.2.1⟩
  | move _ _ step ih => exact ⟨step.ready (ih.2 0), fun i => step.positive i (ih.2 i)⟩
  | narrow _ _ _ prepared cut ih => exact ⟨cut.rawReady prepared, fun i => cut.positive prepared i (ih.2 i)⟩
  | implicit _ _ _ _ step _ => exact ⟨step.prepared, step.ready.2.1⟩
  | adjust _ _ _ _ _ ih => exact ih
  | subsequence _ _ _ ih => exact ih

/-- The order, data and real room of the actual positive equations
are read directly from the prepared list. -/
theorem solverReady (H : PreparedChain later source free Y B) : Stage.SolverReady Y :=
  ⟨H.ready.1.1.complex, H.ready.2, H.ready.1.2.2.1, H.ready.1.2.2.2⟩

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

/-- The reference clock composes the actual selected indices.
Source: `05-elimination.tex:256–262,319–332,387–400`. -/
def index : {Tag : Type} → {n d : ℕ} → {b : Space n} →
    {Y : Fin (d + 1) → RealPacketField Tag F n b} → {B : PacketRegimeWitness (Y 0).core} →
    PreparedChain later source free Y B → ℕ → ℕ
  | _, _, _, _, _, _, .start origin _ _ => origin.index
  | _, _, _, _, _, _, .startRetested origin _ => origin.anchorMap.subsequence
  | _, _, _, _, _, _, .absorb H _ _ _ read _ => H.index ∘ read.storedMap.subsequence
  | _, _, _, _, _, _, .move H _ step => H.index ∘ step.clock
  | _, _, _, _, _, _, .narrow H _ _ _ _ => H.index
  | _, _, _, _, _, _, .implicit H _ _ _ step => H.index ∘ step.clock
  | _, _, _, _, _, _, .adjust H _ _ _ _ => H.index
  | _, _, _, _, _, _, .subsequence H sub _ => H.index ∘ sub

theorem strict (H : PreparedChain later source free Y B) : StrictMono (H.index : ℕ → ℕ) := by
  induction H with
  | start origin _ _ => exact origin.strict
  | startRetested origin _ => exact origin.anchorMap.strictMono
  | absorb _ _ _ _ read _ ih => exact ih.comp read.storedMap.strictMono
  | move _ _ step ih => exact ih.comp step.strict
  | narrow _ _ _ _ _ ih => exact ih
  | implicit _ _ _ _ step ih => exact ih.comp step.strict
  | adjust _ _ _ _ _ ih => exact ih
  | subsequence _ _ strict ih => exact ih.comp strict

/-- Exact elimination reads the entire original anchor on the selected
clock. Source: `05-elimination.tex:383–400,623–626,723–726,1098–1125`. -/
def Through (H : PreparedChain later source free Y B) : Prop :=
  ∀ a : ℕ, H.rootMap.map (B.point a) = A.point (H.index a)

def anchoredMap (H : PreparedChain later source free Y B) (through : H.Through) :
    AnchoredPacketMap P A (Y 0) :=
  ⟨H.rootMap, B, H.index, H.strict, through⟩

#print axioms PreparedChain.ready
#print axioms PreparedChain.rootMap
#print axioms PreparedChain.anchoredMap

end PreparedChain

end Hilbert16.CleanRoom
