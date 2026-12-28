import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ChargePosition
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Consumers
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.ReadOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.UnexpandedUses
/-! # Corresponding uses of a stored formula in later solves

Follow the actual path of slot references to the selected
equations of a later solve. At every link, exposing monomial
names leaves the relevant read intact. The assigned slot numbers
then determine the order of the new uses.
Source: `05-elimination.tex:264–281,310–332,474–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k N M : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {p q : Position source (D.n + D.k)} {p' q' : Position source (E.n + E.k)}
  {slot : ℕ → ℕ}

def Position.assigned (slot : ℕ → ℕ) (p : Position source N) (p' : Position source M) : Prop :=
  (∀ j, p.instruction.writesSlot = some j → p'.instruction.writesSlot = some (slot j)) ∧
  ∀ j, p.instruction.readsSlot j → Factors.named p.before.m p.before.instructions j = none →
    p'.instruction.readsSlot (slot j)

theorem Endpoint.feeds.assigned (feed : D.feeds p q) (absent : p.unnamed)
    (hp : p' ∈ E.path) (hq : q' ∈ E.path)
    (first : Position.assigned slot p p') (last : Position.assigned slot q q') :
    E.feeds p' q' := by
  obtain ⟨j, write, read⟩ := feed.2.2.2
  exact feeds_of_slots hp hq (first.1 j write) (last.2 j read (feed.unnamed_at absent write))

theorem Endpoint.usedBy.later (used : D.usedBy p q) :
    p.before.instructions.length < q.before.instructions.length := by
  induction used with
  | single feed => exact feed.2.2.1
  | tail _ feed ih => exact ih.trans feed.2.2.1

theorem Endpoint.usedBy.assigned (used : D.usedBy p q) (absent : p.unnamed)
    (hp : p' ∈ E.path) (first : Position.assigned slot p p')
    (stores : ∀ t ∈ D.path, p.before.instructions.length < t.before.instructions.length →
      ∀ j, t.instruction.writesSlot = some j →
      ∃ t' ∈ E.path, Position.assigned slot t t')
    (hq : q' ∈ E.path) (last : Position.assigned slot q q') : E.usedBy p' q' := by
  induction used generalizing q' with
  | single feed => exact .single (feed.assigned absent hp hq first last)
  | tail earlier feed ih =>
    obtain ⟨j, write, _⟩ := feed.2.2.2
    obtain ⟨t', ht, prev⟩ := stores _ feed.1 (Endpoint.usedBy.later earlier) j write
    exact .tail (ih ht prev) (feed.assigned (Endpoint.usedBy.unnamed earlier absent) ht hq prev last)

theorem Segment.retainsUses_of_assigned {C : Segment Y J D} {V : Segment X I E}
    (absent : p.unnamed) (hp : p' ∈ E.path) (first : Position.assigned slot p p')
    (stores : ∀ t ∈ D.path, p.before.instructions.length < t.before.instructions.length →
      ∀ j, t.instruction.writesSlot = some j →
      ∃ t' ∈ E.path, Position.assigned slot t t')
    (solves : ∀ a < C.shape.length, ∀ t ∈ C.interval a, t.instruction.solves →
      ∃ t' ∈ V.interval (V.shape.length - C.shape.length + a),
        t'.instruction.solves ∧ Position.assigned slot t t') : C.retainsUses V p p' := by
  intro a ha t ht solve used
  obtain ⟨t', mem, solved, last⟩ := solves a ha t ht solve
  exact ⟨t', mem, solved, used.assigned absent hp first stores (interval_path mem).1 last⟩

#print axioms Endpoint.feeds.assigned
#print axioms Endpoint.usedBy.assigned
#print axioms Segment.retainsUses_of_assigned

end Hilbert16.CleanRoom
