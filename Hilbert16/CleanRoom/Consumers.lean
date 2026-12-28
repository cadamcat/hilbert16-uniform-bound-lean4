import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
/-! # The calculations used by a regular solve -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n d N : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}

namespace Endpoint

/-- Only storage adds a scalar slot. Every intervening chart
change transports the earlier slots with their indices intact.
The read and write sites are positions of the actual history.
Source: `05-elimination.tex:254–269,310–332,474–486`. -/
def feeds (E : Endpoint source) (p q : Position source (E.n + E.k)) : Prop :=
  p ∈ E.path ∧ q ∈ E.path ∧
  p.before.instructions.length < q.before.instructions.length ∧
  ∃ j, p.instruction.writesSlot = some j ∧ q.instruction.readsSlot j

def usedBy (E : Endpoint source) :=
  Relation.TransGen E.feeds

/-- A stored scalar with no subsequent read cannot supply the
occurrences compared in the equation of a later solve. -/
theorem usedBy.first_read {p q : Position source (E.n + E.k)} (h : E.usedBy p q) :
    ∃ i : Fin E.path.length, E.feeds p (E.path.get i) := by
  induction h with
  | single h =>
    obtain ⟨i,hi,eq⟩ := List.getElem_of_mem h.2.1
    exact ⟨⟨i,hi⟩,(congrArg (E.feeds p) eq).mpr h⟩
  | tail _ _ ih => exact ih

theorem unused {p : Position source (E.n + E.k)}
    (h : ∀ r, ¬ E.feeds p r) (q : Position source (E.n + E.k)) : ¬ E.usedBy p q := by
  intro used
  obtain ⟨r,read⟩ := used.first_read
  exact h (E.path.get r) read

end Endpoint

namespace Segment

/-- Retain the producing position of each analytic occurrence.
A match in an unrelated stored calculation at the same structural
stage cannot replace such an occurrence.
Source: `05-elimination.tex:264–332,474–493`. -/
def occurrences (C : Segment Y J D) (a : ℕ) :
    List (Position source (D.n + D.k) × AnalyticSite source) :=
  (C.interval a).flatMap fun p => p.sites.map (p,·)

/-- Every later equation using the old expression has to use its
replayed expression, possibly through several intervening stored
calculations. The equation belongs to its prescribed position in
the structural replay. Source: `05-elimination.tex:264–332,474–493`. -/
def retainsUses (C : Segment Y J D) (V : Segment X I E)
    (p : Position source (D.n + D.k)) (q : Position source (E.n + E.k)) : Prop :=
  ∀ a < C.shape.length, ∀ u ∈ C.interval a,
    u.instruction.solves → D.usedBy p u →
    ∃ v ∈ V.interval (V.shape.length - C.shape.length + a),
      v.instruction.solves ∧ E.usedBy q v

theorem retainsUses.excludes_unused {C : Segment Y J D} {V : Segment X I E}
    {p : Position source (D.n + D.k)} {q : Position source (E.n + E.k)}
    {a : ℕ} (ha : a < C.shape.length) {u : Position source (D.n + D.k)}
    (hu : u ∈ C.interval a) (solve : u.instruction.solves) (used : D.usedBy p u)
    (unused : ∀ r, ¬ E.feeds q r) : ¬ C.retainsUses V p q := by
  intro keep
  obtain ⟨v,_,_,hv⟩ := keep a ha u hu solve used
  exact Endpoint.unused unused v hv

#print axioms retainsUses.excludes_unused

end Segment
end Hilbert16.CleanRoom
