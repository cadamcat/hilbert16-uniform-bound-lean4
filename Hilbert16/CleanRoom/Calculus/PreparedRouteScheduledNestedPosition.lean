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
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
/-! # A position of a prefix as a position of the whole graph -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T Tag : Type} {m₀ n₀ k₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {F : FlagSignature m k} {b : Space n} {free : Fin k₀ ↪o Fin k}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

namespace ScheduledPreparedPosition

def beneath {N : ℕ} (q : ScheduledPreparedPosition source N)
    (p : ScheduledPreparedPosition source (q.before.n + q.before.k)) :
    ScheduledPreparedPosition source N :=
  ⟨p.before, p.instruction, p.input ∘ q.input, p.index ∘ q.index, p.strict.comp q.strict⟩

private theorem beneath_append {E : ScheduledPreparedEndpoint source} {N : ℕ}
    {i : Instruction} {f : Space N → Space (E.n + E.k)} {s : ℕ → ℕ} {strict : StrictMono s}
    (prior : ∀ q ∈ E.path, ∀ p ∈ q.before.path, q.beneath p ∈ E.path) :
    ∀ q ∈ append E E.path i f s strict, ∀ p ∈ q.before.path,
      q.beneath p ∈ append E E.path i f s strict := by
  intro q hq
  rcases List.mem_append.mp hq with old | last
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp old
    intro p hp
    exact List.mem_append_left _ (List.mem_map.mpr ⟨z.beneath p, prior z hz p hp, rfl⟩)
  · obtain rfl := List.mem_singleton.mp last
    intro p hp
    exact List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩)

end ScheduledPreparedPosition

/-- The suffix input and clock through two positions are precisely
the composites, including after a change of reference.
Source: `05-elimination.tex:233–269,387–400,660–673`. -/
theorem ScheduledPreparedChain.beneath_mem (H : ScheduledPreparedChain source free Y B) :
    ∀ q ∈ H.path, ∀ p ∈ q.before.path, q.beneath p ∈ H.path := by
  induction H with
  | start | startRetested => intro q hq; exact (List.not_mem_nil hq).elim
  | absorb H _ _ _ _ ih | move H _ _ ih | narrow H _ _ _ _ ih | implicit H _ _ _ _ ih
  | adjust H _ _ _ _ ih | subsequence H _ _ ih =>
    exact ScheduledPreparedPosition.beneath_append (E := H.endpoint) ih

#print axioms ScheduledPreparedChain.beneath_mem

end Hilbert16.CleanRoom
