import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCharged
/-! # Earlier equations and division bounds through an extension -/

noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

/-- Record the suffix without altering the input or equation at
any earlier position. Charges are read at their own position, on
the width supplied to the extension.
Source: `05-elimination.tex:264–281,436–461,653–673`. -/
structure ScheduledExtension (D E : ScheduledPreparedEndpoint source)
    (f : Space (E.n+E.k) → Space (D.n+D.k)) {m : ℕ} (β : Space m) : Prop where
  prior : ∀ p ∈ D.path, ∃ q ∈ E.path, ∃ (s : ℕ → ℕ) (hs : StrictMono s),
    q = ⟨p.before, p.instruction, p.input ∘ f, p.index ∘ s, p.strict.comp hs⟩
  costs : ∀ {start}, ChargedSince D start β → ChargedSince E start β

namespace ScheduledExtension

variable {a : ℕ} {β : Space a} {J : ScheduledPreparedEndpoint source}
    {f : Space (E.n+E.k) → Space (D.n+D.k)} {g : Space (J.n+J.k) → Space (E.n+E.k)}

theorem plain {s : ℕ → ℕ} {hs : StrictMono s} (ext : PlainExtension D E f s hs) :
    ScheduledExtension D E f β :=
  ⟨fun p h => ⟨_, ext.prior p h, s, hs, rfl⟩, fun {_} h => h.plain ext⟩

theorem append {s : ℕ → ℕ} {hs : StrictMono s} {i : Instruction}
    (shape : E.path = ScheduledPreparedPosition.append D D.path i f s hs)
    (cost : ChargedAt D i β) : ScheduledExtension D E f β := by
  refine ⟨fun p hp => ?_, fun {_} h => h.append shape cost⟩
  rw [shape]
  exact ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩), s, hs, rfl⟩

theorem trans (first : ScheduledExtension D E f β) (next : ScheduledExtension E J g β) :
    ScheduledExtension D J (f ∘ g) β := by
  refine ⟨?_, fun {_} h => next.costs (first.costs h)⟩
  intro p hp
  obtain ⟨q, hq, s, hs, rfl⟩ := first.prior p hp
  obtain ⟨z, hz, t, ht, rfl⟩ := next.prior _ hq
  exact ⟨_, hz, s ∘ t, hs.comp ht, rfl⟩

end ScheduledExtension

end Hilbert16.CleanRoom.Route
