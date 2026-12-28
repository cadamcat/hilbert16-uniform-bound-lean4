import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchoredMap
import Hilbert16.CleanRoom.Calculus.PreparedRetestOrigin
import Hilbert16.CleanRoom.Calculus.PreparedRouteNarrow
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootStart
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
/-! # Root maps and clocks of scheduled histories -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

namespace ScheduledPreparedChain

variable {RootTag : Type} {m₀ k₀ n₀ m k : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {P : RealPacketField RootTag F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {free : Fin k₀ ↪o Fin k}
  {Tag : Type} {n d : ℕ} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

/-- Every graph step reads the same root scalar on its actual independent
inputs. Source: `05-elimination.tex:48–58,256–262,319–332,623–626`. -/
def rootMap : {Tag : Type} → {n d : ℕ} → {b : Space n} →
    {Y : Fin (d + 1) → RealPacketField Tag F n b} → {B : PacketRegimeWitness (Y 0).core} →
    ScheduledPreparedChain source free Y B → RealPacketMap P (Y 0)
  | _, _, _, _, _, _, .start origin _ _ =>
      ((StageHistory.start origin).anchoredMap origin.hit).toRealPacketMap
  | _, _, _, _, _, _, .startRetested origin _ => origin.anchorMap.toRealPacketMap
  | _, _, _, _, _, _, .absorb H _ _ read _ => H.rootMap.comp read.storedMap.toRealPacketMap
  | _, _, _, _, _, _, .move H _ step => H.rootMap.comp (step.scalarMap 0)
  | _, _, _, _, _, _, .narrow H _ _ prepared cut => H.rootMap.comp (cut.scheduledScalarMap prepared).toRealPacketMap
  | _, _, _, _, _, _, .implicit H _ _ _ step => H.rootMap.comp (step.scalarMap 0)
  | _, _, _, _, _, _, .adjust H _ _ _ _ => H.rootMap
  | _, _, _, _, _, _, .subsequence H _ _ => H.rootMap

/-- The reference clock composes the actual selected indices.
Source: `05-elimination.tex:256–262,319–332,387–400`. -/
def index : {Tag : Type} → {n d : ℕ} → {b : Space n} →
    {Y : Fin (d + 1) → RealPacketField Tag F n b} → {B : PacketRegimeWitness (Y 0).core} →
    ScheduledPreparedChain source free Y B → ℕ → ℕ
  | _, _, _, _, _, _, .start origin _ _ => origin.index
  | _, _, _, _, _, _, .startRetested origin _ => origin.anchorMap.subsequence
  | _, _, _, _, _, _, .absorb H _ _ read _ => H.index ∘ read.storedMap.subsequence
  | _, _, _, _, _, _, .move H _ step => H.index ∘ step.clock
  | _, _, _, _, _, _, .narrow H _ _ _ _ => H.index
  | _, _, _, _, _, _, .implicit H _ _ _ step => H.index ∘ step.clock
  | _, _, _, _, _, _, .adjust H _ _ _ _ => H.index
  | _, _, _, _, _, _, .subsequence H sub _ => H.index ∘ sub

theorem strict (H : ScheduledPreparedChain source free Y B) : StrictMono (H.index : ℕ → ℕ) := by
  induction H with
  | start origin _ _ => exact origin.strict
  | startRetested origin _ => exact origin.anchorMap.strictMono
  | absorb _ _ _ read _ ih => exact ih.comp read.storedMap.strictMono
  | move _ _ step ih => exact ih.comp step.strict
  | narrow _ _ _ _ _ ih => exact ih
  | implicit _ _ _ _ step ih => exact ih.comp step.strict
  | adjust _ _ _ _ _ ih => exact ih
  | subsequence _ _ strict ih => exact ih.comp strict

/-- Exact elimination reads the entire original anchor on the selected
clock. Source: `05-elimination.tex:383–400,623–626,723–726,1098–1125`. -/
def Through (H : ScheduledPreparedChain source free Y B) : Prop :=
  ∀ a : ℕ, H.rootMap.map (B.point a) = A.point (H.index a)

def anchoredMap (H : ScheduledPreparedChain source free Y B) (through : H.Through) :
    AnchoredPacketMap P A (Y 0) :=
  ⟨H.rootMap, B, H.index, H.strict, through⟩

#print axioms ScheduledPreparedChain.rootMap
#print axioms ScheduledPreparedChain.anchoredMap

end ScheduledPreparedChain

end Hilbert16.CleanRoom
