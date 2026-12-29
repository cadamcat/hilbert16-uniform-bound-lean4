import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixMap
/-! # The value of an earlier slot on a completed graph -/

noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {T Tag : Type} {m₀ n₀ k₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {F : FlagSignature m k} {b : Space n} {free : Fin k₀ ↪o Fin k}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

namespace ScheduledPreparedPosition

private theorem slot_append {E : ScheduledPreparedEndpoint source}
    (prior : ∀ p ∈ E.path, ∀ i : Fin (p.before.d+1), ∃ j : Fin (E.d+1),
      ∀ x ∈ E.field.core.realDomain, (E.slots j).value x = (p.before.slots i).value (p.input x))
    (L : RealPacketMap E.field (Y 0)) (index : Fin (E.d+1) → Fin (d+1))
    (read : ∀ i, ∀ x ∈ (Y 0).core.realDomain, (Y (index i)).value x = (E.slots i).value (L.map x))
    {i : Instruction} {s : ℕ → ℕ} {strict : StrictMono s} :
    ∀ p ∈ append E E.path i L.map s strict, ∀ j : Fin (p.before.d+1), ∃ l : Fin (d+1),
      ∀ x ∈ (Y 0).core.realDomain, (Y l).value x = (p.before.slots j).value (p.input x) := by
  intro p hp
  rcases List.mem_append.mp hp with earlier | current
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp earlier
    intro j
    obtain ⟨l, hl⟩ := prior q hq j
    exact ⟨index l, fun x hx => (read l x hx).trans (hl _ (L.admissible x hx))⟩
  · obtain rfl := List.mem_singleton.mp current
    exact fun j => ⟨index j, read j⟩

end ScheduledPreparedPosition

/-- A scalar already available at an earlier instruction remains
an actual slot, evaluated at that instruction's independent input.
Source: `04-calculus.tex:197–241,1121–1133`, `05-elimination.tex:233–269,750–767`. -/
theorem ScheduledPreparedChain.suffix_slot (H : ScheduledPreparedChain source free Y B) :
    ∀ p ∈ H.path, ∀ i : Fin (p.before.d+1), ∃ j : Fin (d+1),
      ∀ x ∈ (Y 0).core.realDomain, (Y j).value x = (p.before.slots i).value (p.input x) := by
  induction H with
  | start | startRetested => intro p hp; exact (List.not_mem_nil hp).elim
  | absorb H _ _ read _ ih =>
    exact ScheduledPreparedPosition.slot_append (E := H.endpoint) ih
      read.storedMap.toRealPacketMap Fin.castSucc read.stored_old_value
  | move H _ step ih =>
    refine ScheduledPreparedPosition.slot_append (E := H.endpoint) ih (step.scalarMap 0) id ?_
    intro i x hx
    exact (step.scalarMap i).actual_pullback x ((step.domains i).symm.subset hx)
  | narrow H _ _ ready cut ih =>
    exact ScheduledPreparedPosition.slot_append (E := H.endpoint) ih
      (cut.scheduledScalarMap ready).toRealPacketMap id (fun i => (cut.scheduledProduct ready i).value)
  | implicit H _ _ _ step ih =>
    exact ScheduledPreparedPosition.slot_append (E := H.endpoint) ih (step.scalarMap 0) id step.slot_value
  | adjust H _ _ _ _ ih | subsequence H _ _ ih =>
    exact ScheduledPreparedPosition.slot_append (E := H.endpoint) ih
      (AnchoredPacketMap.identity _ H.endpoint.anchors).toRealPacketMap id (fun _ _ _ => rfl)

end Hilbert16.CleanRoom
