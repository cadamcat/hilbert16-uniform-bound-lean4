import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.AssignedUses
import Hilbert16.CleanRoom.CallMatch
import Hilbert16.CleanRoom.ChargePosition
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Consumers
import Hilbert16.CleanRoom.DivisorSite
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InstructionMatch
import Hilbert16.CleanRoom.IntervalCover
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.MatchSyntax
import Hilbert16.CleanRoom.MatchedSublist
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.OperandPositions
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Relative
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.UnexpandedUses
import Hilbert16.Retest.PrefixSupport
/-! # The use of each replayed scalar at later equations

Follow the actual chronology of the old list from a producing
store to any of its later uses. The store and solve assignments
give a path of reads in the lifted calculation, with the
corresponding relative factor still present.
Source: `05-elimination.tex:264–281,283–332,452–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem matchedSublist.find {α : Type*} {β : Type*} {r : α → β → Prop}
    {xs : List α} {ys : List β} (pairs : matchedSublist r xs ys) {x : α} (mem : x ∈ xs) :
    ∃ y ∈ ys, r x y := by
  obtain ⟨zs, sub, links⟩ := pairs
  suffices ∃ y ∈ zs, r x y by
    obtain ⟨y, hy, hx⟩ := this
    exact ⟨y, sub.subset hy, hx⟩
  clear sub
  induction links with
  | nil => contradiction
  | cons h _ ih =>
    rcases List.mem_cons.mp mem with rfl | rest
    · exact ⟨_, List.mem_cons_self, h⟩
    obtain ⟨y, hy, hx⟩ := ih rest
    exact ⟨y, List.mem_cons_of_mem _ hy, hx⟩

namespace LiftRequest

variable {T : Type} {m n k e r order accuracy pw a : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {slot : ℕ → ℕ}
  {q : Position source (D.n + D.k)} {w : Position source (E.n + E.k)}

theorem intervalMatch.retains (all : R.intervalMatch V slot pw order accuracy)
    (mem : q ∈ C.interval a) (target : w ∈ E.path)
    (assigned : Position.assigned slot q w) (absent : q.unnamed) : C.retainsUses V q w := by
  have low := (Segment.interval_path mem).2.1
  refine Segment.retainsUses_of_assigned absent target assigned ?_ ?_
  · intro t path later j write
    obtain ⟨l, hl, inside⟩ := C.interval_cover path (low.trans later.le)
    obtain ⟨s, hs, pair⟩ := (all l hl).find (List.mem_filter.mpr ⟨inside, t.active_store write⟩)
    exact ⟨s, (Segment.interval_path hs).1, pair.assigned_store path write⟩
  · intro l hl t inside solve
    obtain ⟨s, hs, pair⟩ := (all l hl.le).find (List.mem_filter.mpr ⟨inside, t.active_solve solve⟩)
    exact ⟨s, hs, pair.assigned_solve solve⟩

theorem intervalMatch.operands (all : R.intervalMatch V slot pw order accuracy)
    (mono : StrictMono slot) (initial : ∀ l ≤ J.d, slot l = I.d + 1 + l) :
    R.operands V R.ambientReferenceTransverse (fun _ => pw) order accuracy := by
  refine ⟨slot, mono, initial, ?_⟩
  intro l hl t inside
  constructor
  · intro f store
    have write : t.instruction.writesSlot = some (t.before.d + 1) := by rw [store]; rfl
    obtain ⟨s, hs, pair⟩ := (all l hl).find (List.mem_filter.mpr ⟨inside, t.active_store write⟩)
    exact ⟨s, hs, pair.store f store⟩
  · intro n d count b v idx solve
    have active : t.instruction.solves := by rw [solve]; trivial
    obtain ⟨s, hs, pair⟩ := (all l hl).find (List.mem_filter.mpr ⟨inside, t.active_solve active⟩)
    exact ⟨s, hs, pair.2 n d count b v idx solve⟩

theorem intervalMatch.divisors (all : R.intervalMatch V slot pw order accuracy) :
    R.relativeDivisors V R.ambientReferenceTransverse (fun _ => pw) order accuracy := by
  intro l hl t inside _ f store γ seen neg
  have write : t.instruction.writesSlot = some (t.before.d + 1) := by rw [store]; rfl
  obtain ⟨s, hs, pair⟩ := (all l hl).find (List.mem_filter.mpr ⟨inside, t.active_store write⟩)
  obtain ⟨_, g, p, step, keep, matched⟩ := pair.1 f store
  obtain ⟨δ, H, seen', eq, correct, rel⟩ := matched.2.2.2 γ ⟨seen, neg⟩ neg
  have path := (Segment.interval_path inside).1
  have unnamed := D.unnamed_of_site t path f store (.inr ⟨γ, seen, neg⟩)
  exact ⟨s, hs, g, H, p, δ, step,
    all.retains inside (Segment.interval_path hs).1 (pair.assigned_store path write) unnamed,
    keep, eq, seen', correct, rel⟩

#print axioms intervalMatch.retains
#print axioms intervalMatch.operands
#print axioms intervalMatch.divisors

end LiftRequest
#print axioms matchedSublist.find
end Hilbert16.CleanRoom
