import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRetestOrigin
import Hilbert16.CleanRoom.Calculus.PreparedRouteNarrow
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
/-! # The automatically restricted products of the preceding positions -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T Tag : Type} {m₀ n₀ k₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {F : FlagSignature m k} {b : Space n} {free : Fin k₀ ↪o Fin k}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

namespace ScheduledPreparedPosition

private theorem earlier_uncut_append {E : ScheduledPreparedEndpoint source} {N : ℕ}
    {i : Instruction} {f : Space N → Space (E.n + E.k)} {s : ℕ → ℕ} {strict : StrictMono s}
    (old : E.NoCut → ∀ p ∈ E.path, p.before.NoCut)
    (all : AllSteps (append E E.path i f s strict) Instruction.NoCut) :
    ∀ p ∈ append E E.path i f s strict, p.before.NoCut := by
  have prev := (allSteps_append.mp all).1
  intro p hp
  rw [append, List.mem_append] at hp
  rcases hp with earlier | last
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp earlier
    exact old prev q hq
  · obtain rfl := List.mem_singleton.mp last
    exact prev

end ScheduledPreparedPosition

/-- All earlier stages admit the same free room argument before
evaluating their own independent expressions.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:233–269,410–435`. -/
theorem ScheduledPreparedChain.earlier_uncut (H : ScheduledPreparedChain source free Y B)
    (uncut : H.endpoint.NoCut) : ∀ p ∈ H.path, p.before.NoCut := by
  induction H with
  | start | startRetested => intro p hp; exact (List.not_mem_nil hp).elim
  | absorb H _ _ _ _ ih | move H _ _ ih | narrow H _ _ _ _ ih | implicit H _ _ _ _ ih
  | adjust H _ _ _ _ ih | subsequence H _ _ ih =>
    exact ScheduledPreparedPosition.earlier_uncut_append (E := H.endpoint) ih uncut

#print axioms ScheduledPreparedChain.earlier_uncut

end Hilbert16.CleanRoom
