import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AllSites
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.CallDepth
import Hilbert16.CleanRoom.ChargePosition
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Consumers
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.InstructionMatch
import Hilbert16.CleanRoom.IntervalUses
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.MatchSyntax
import Hilbert16.CleanRoom.MatchedSites
import Hilbert16.CleanRoom.MatchedSublist
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.Retest.PrefixSupport
/-! # The common order of analytic calls at the actual solves

Each compared store yields its own ordered sublist. Concatenate
these in each structural interval and retain only the requested
derivative occurrences. Every extra operation in the lifted
history has an ordinary room on its own chart.
Source: `05-elimination.tex:264–281,310–332,408–423,452–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem matchedSublist.with_mem {α : Type*} {β : Type*} {r : α → β → Prop}
    {xs : List α} {ys : List β} (pairs : matchedSublist r xs ys) :
    matchedSublist (fun a b => a ∈ xs ∧ b ∈ ys ∧ r a b) xs ys := by
  obtain ⟨zs, sub, links⟩ := pairs
  refine ⟨zs, sub, ?_⟩
  suffices ∀ (u : List α) (v : List β), List.Forall₂ r u v → u ⊆ xs → v ⊆ ys →
      List.Forall₂ (fun a b => a ∈ xs ∧ b ∈ ys ∧ r a b) u v from
    this xs zs links (fun _ hx => hx) sub.subset
  intro u v linked
  induction linked with
  | nil => exact fun _ _ => .nil
  | cons h _ ih =>
    intro left right
    exact .cons ⟨left List.mem_cons_self, right List.mem_cons_self, h⟩
      (ih (fun _ hx => left (List.mem_cons_of_mem _ hx)) (fun _ hy => right (List.mem_cons_of_mem _ hy)))

variable {T : Type} {m n k e r order accuracy pw N : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {slot : ℕ → ℕ}

theorem Position.no_calls (q : Position source N)
    (none : ¬ ∃ f : q.before.Expression, q.instruction = .absorb f) :
    q.sitesAt = [] := by
  rw [sitesAt, dite_eq_right none]

theorem Position.only_active_calls (xs : List (Position source N)) :
    (xs.filter Position.storeOrSolve).flatMap (fun q => q.sitesAt.map fun s => ((q,s.2),s.1)) =
      xs.flatMap (fun q => q.sitesAt.map fun s => ((q,s.2),s.1)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases active : x.storeOrSolve = true
    · simp only [List.filter_cons, active, ite_true, List.flatMap_cons, ih]
    · have none : ¬ ∃ f : x.before.Expression, x.instruction = .absorb f := by
        rintro ⟨f, store⟩
        apply active
        rw [Position.storeOrSolve, store]
      simp only [List.filter_cons, ite_eq_right active, List.flatMap_cons, x.no_calls none,
        List.map_nil, List.nil_append, ih]

def LiftRequest.intervalMatch.Calls (_ : R.intervalMatch V slot pw order accuracy) : Prop :=
  R.compareCalls V R.ambientReferenceTransverse (fun _ => pw) order accuracy

/-- Each original analytic call retains its ordinary room on the selected segment. -/
def Segment.SiteRooms (V : Segment X I E) : Prop :=
  ∀ a s, s ∈ V.sites a → s.ordinaryRoom

theorem Segment.site_rooms_of_calculus (V : Segment X I E) (calculus : Packages.FormulaPacketClosure source) :
    V.SiteRooms :=
  fun a s hs => (V.admitted_sites_of_calculus calculus a s hs).2

theorem LiftRequest.intervalMatch.calls_of_rooms (rooms : V.SiteRooms)
    (all : R.intervalMatch V slot pw order accuracy) :
    R.compareCalls V R.ambientReferenceTransverse (fun _ => pw) order accuracy := by
  refine ⟨rooms, ?_⟩
  intro i hi
  suffices full : matchedSublist (R.sitePair V pw order accuracy)
      (C.orderedCalls i) (V.occurrences (V.shape.length - C.shape.length + i)) by
    exact full.smaller (List.filter_sublist)
  rw [Segment.orderedCalls, ← Position.only_active_calls, Segment.occurrences]
  apply (all i hi).with_mem.flatMap
  rintro q w ⟨active, target, paired⟩
  by_cases has : ∃ f : q.before.Expression, q.instruction = .absorb f
  · obtain ⟨f, store⟩ := has
    obtain ⟨_, g, _, step, _, linked⟩ := paired.1 f store
    have inside := (List.mem_filter.mp active).1
    have path := (Segment.interval_path inside).1
    have write : q.instruction.writesSlot = some (q.before.d + 1) := by rw [store]; rfl
    exact linked.sites path store step
      (all.retains inside (Segment.interval_path target).1 (paired.assigned_store path write))
  · rw [q.no_calls has]
    exact matchedSublist.nil _ _

#print axioms matchedSublist.with_mem
#print axioms Position.only_active_calls
#print axioms LiftRequest.intervalMatch.calls_of_rooms

end Hilbert16.CleanRoom
