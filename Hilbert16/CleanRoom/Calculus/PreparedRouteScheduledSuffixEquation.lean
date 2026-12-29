import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleEquation
/-! # The vanishing of the scalar equation at a marked solve -/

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


open Route

private theorem equation_append {E : ScheduledPreparedEndpoint source}
    (prior : ∀ p ∈ E.path, ∀ i : Fin (p.before.d+1), singleEquation p.instruction i →
      ∀ x ∈ E.field.core.realDomain, (p.before.slots i).value (p.input x) = 0)
    (L : RealPacketMap E.field (Y 0)) {i : Instruction} {s : ℕ → ℕ} {strict : StrictMono s}
    (last : ∀ j : Fin (E.d+1), singleEquation i j →
      ∀ x ∈ (Y 0).core.realDomain, (E.slots j).value (L.map x) = 0) :
    ∀ p ∈ append E E.path i L.map s strict, ∀ j : Fin (p.before.d+1), singleEquation p.instruction j →
      ∀ x ∈ (Y 0).core.realDomain, (p.before.slots j).value (p.input x) = 0 := by
  intro p hp
  rcases List.mem_append.mp hp with earlier | current
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp earlier
    exact fun j eq x hx => prior q hq j eq _ (L.admissible x hx)
  · obtain rfl := List.mem_singleton.mp current
    exact last

private theorem solve_index {n m q d : ℕ} {a : Space n} {b : Space m} {u : Space q} {v : Space 1}
    {idx : Fin q → Fin (d+1)} {j : Fin (d+1)}
    (eq : Instruction.solve a u idx = Instruction.solve b v (fun _ : Fin 1 => j)) :
    ∃ i, idx i = j := by
  cases eq
  exact ⟨0, rfl⟩

end ScheduledPreparedPosition

open Route

/-- At the independent input read by the suffix, the equation
of each earlier scalar solve holds throughout the current domain.
Source: `05-elimination.tex:233–269,731–767`. -/
theorem ScheduledPreparedChain.suffix_equation (H : ScheduledPreparedChain source free Y B) :
    ∀ p ∈ H.path, ∀ i : Fin (p.before.d+1), singleEquation p.instruction i →
      ∀ x ∈ (Y 0).core.realDomain, (p.before.slots i).value (p.input x) = 0 := by
  induction H with
  | start | startRetested => intro p hp; exact (List.not_mem_nil hp).elim
  | absorb H _ _ read _ ih =>
    refine ScheduledPreparedPosition.equation_append (E := H.endpoint) ih read.storedMap.toRealPacketMap ?_
    rintro _ ⟨_, _, _, eq⟩
    contradiction
  | move H M step ih =>
    refine ScheduledPreparedPosition.equation_append (E := H.endpoint) ih (step.scalarMap 0) ?_
    rintro _ ⟨_, _, _, eq⟩
    cases M <;> contradiction
  | narrow H _ _ ready cut ih =>
    refine ScheduledPreparedPosition.equation_append (E := H.endpoint) ih
      (cut.scheduledScalarMap ready).toRealPacketMap ?_
    rintro _ ⟨_, _, _, eq⟩
    contradiction
  | implicit H idx _ _ step ih =>
    refine ScheduledPreparedPosition.equation_append (E := H.endpoint) ih (step.scalarMap 0) ?_
    rintro j ⟨_, _, _, eq⟩ x hx
    obtain ⟨i, rfl⟩ := ScheduledPreparedPosition.solve_index (idx := idx) eq
    exact step.equation_zero i x hx
  | adjust H _ _ _ _ ih | subsequence H _ _ ih =>
    refine ScheduledPreparedPosition.equation_append (E := H.endpoint) ih
      (AnchoredPacketMap.identity _ H.endpoint.anchors).toRealPacketMap ?_
    rintro _ ⟨_, _, _, eq⟩
    contradiction

end Hilbert16.CleanRoom
