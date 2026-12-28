import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRetestOrigin
import Hilbert16.CleanRoom.Calculus.PreparedRouteNarrow
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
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
/-! # The initial chart and its scale and free coordinates -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedChain

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T Tag : Type} {m₀ k₀ n₀ m k n d : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {F : FlagSignature m k} {b : Space n} {free : Fin k₀ ↪o Fin k}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

/-- The actual initial chart with its original list and samples. -/
def initial : {Tag : Type} → {n d : ℕ} → {b : Space n} →
    {Y : Fin (d+1) → RealPacketField Tag F n b} → {B : PacketRegimeWitness (Y 0).core} →
    ScheduledPreparedChain source free Y B → ScheduledPreparedEndpoint source
  | _, _, _, _, _, _, H@(.start _ _ _) => H.endpoint
  | _, _, _, _, _, _, H@(.startRetested _ _) => H.endpoint
  | _, _, _, _, _, _, .absorb H _ _ _ _ => H.initial
  | _, _, _, _, _, _, .move H _ _ => H.initial
  | _, _, _, _, _, _, .narrow H _ _ _ _ => H.initial
  | _, _, _, _, _, _, .implicit H _ _ _ _ => H.initial
  | _, _, _, _, _, _, .adjust H _ _ _ _ => H.initial
  | _, _, _, _, _, _, .subsequence H _ _ => H.initial

/-- Every operation of a calculation keeps the signature and the
embedding of the original free coordinates of its first chart.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–269`. -/
theorem initial_signature (H : ScheduledPreparedChain source free Y B) :
    H.initial.m = m ∧ H.initial.k = k ∧ HEq H.initial.F F ∧ HEq H.initial.oldFree free := by
  induction H with
  | start | startRetested => exact ⟨rfl, rfl, HEq.rfl, HEq.rfl⟩
  | absorb _ _ _ _ _ ih | move _ _ _ ih | narrow _ _ _ _ _ ih | implicit _ _ _ _ _ ih
  | adjust _ _ _ _ _ ih | subsequence _ _ _ ih => exact ih

#print axioms initial_signature

end Hilbert16.CleanRoom.ScheduledPreparedChain
