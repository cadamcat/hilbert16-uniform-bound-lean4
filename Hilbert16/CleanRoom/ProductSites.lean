import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.CallDepth
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CorrespondingSites
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FrontInstruction
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.FrontSignatures
import Hilbert16.CleanRoom.FrontSpecial
import Hilbert16.CleanRoom.InsertionIndex
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.MatchedRows
import Hilbert16.CleanRoom.MatchedSites
import Hilbert16.CleanRoom.NonstructuralStep
import Hilbert16.CleanRoom.OnePosition
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixInterval
import Hilbert16.CleanRoom.PrefixProfiles
import Hilbert16.CleanRoom.QuietEnd
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.UnitCalls
/-! # The common reciprocal at the first replay interval

The last operation before replay evaluates the regular inverse
of the product of Taylor units. Its one argument has constant
germ one on the chart with the transverse variable first.
This is the only analytic argument in the interval so far.
Source: `05-elimination.tex:264–281,283–317,408–423,452–461`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E Z : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {W : Segment X I Z}

theorem Position.no_writes {N : ℕ} {xs : List (Position source N)}
    (none : ∀ q ∈ xs, q.instruction.writesSlot = Option.none) :
    xs.flatMap Position.sites = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro t ht
  obtain ⟨q, hq, seen⟩ := List.mem_flatMap.mp ht
  rw [q.no_sites (none q hq)] at seen
  cases seen

def OrdinaryBase.unit (a : OrdinaryBase) : AnalyticProfile := AnalyticProfile.unit a.2

namespace LiftRequest

def startingSites (R : LiftRequest X I L) (V : Segment X I E) : Prop :=
  R.mode.fresh = 1 → ∀ {P : Endpoint source} (F : Segment X I P),
    E.Earlier P → F.changes.take V.changes.length = V.changes → ∀ i,
    AnalyticSite.corresponds R.mode.baseValue (J.unitProfiles R.mode.baseValue i) []
      ((F.prefixInterval V.changes.length (V.shape.length + i)).flatMap Position.sites)

theorem unit_sites {N : ℕ} {w : Position source N} {g : E.Expression}
    (calls : E.unitCalls g) (occurs : g.calls ≠ [])
    (before : w.before = E) (item : w.instruction = .absorb g)
    (base : E.ordinaryBase = OrdinaryBase.front R.mode.baseValue J.ordinaryBase) :
    AnalyticSite.corresponds R.mode.baseValue (J.unitProfiles R.mode.baseValue 0) [] w.sites := by
  subst E
  have eq := congrArg OrdinaryBase.unit base
  change AnalyticProfile.unit w.before.b = AnalyticProfile.unit (Fin.cons R.mode.baseValue J.b) at eq
  rw [(w.store_sites g item).1, Endpoint.unitProfiles, if_pos rfl, ← eq]
  refine ⟨fun _ h => (by cases h), ?_, ?_⟩
  · intro a ha
    obtain rfl := List.mem_singleton.mp ha
    have has : ∃ op, op ∈ g.calls := by
      cases h : g.calls with
      | nil => exact False.elim (occurs h)
      | cons op _ => exact ⟨op, List.mem_cons_self⟩
    obtain ⟨op, seen⟩ := has
    exact AnalyticSite.atSite.of_mem (List.mem_map_of_mem seen) (calls _ seen)
  · intro t ht
    obtain ⟨op, seen, rfl⟩ := List.mem_map.mp ht
    exact .inr ⟨_, List.mem_cons_self, calls _ seen⟩

theorem startingSites.of_store (S : Segment E E Z)
    {g : E.Expression} (step : S.changes = [.store g])
    (quiet : R.mode.fresh = 1 → V.quietEnd)
    (calls : E.unitCalls g) (occurs : g.calls ≠ [])
    (base : R.mode.fresh = 1 → E.ordinaryBase = OrdinaryBase.front R.mode.baseValue J.ordinaryBase) :
    R.startingSites (V.extend S) := by
  intro thick P F later initial i
  have length : (V.extend S).changes.length = V.changes.length + 1 := by
    rw [V.extend_changes, step, List.length_append, List.length_map, List.length_singleton]
  have sub : F.changes.take V.changes.length = V.changes := by
    have eq := congrArg (List.take V.changes.length) initial
    rw [List.take_take, length, Nat.min_eq_left (Nat.le_succ _), V.extend_changes, List.take_left] at eq
    exact eq
  have index := (V.structuralIndex_prefix sub le_rfl).1.trans V.structuralIndex_last
  have empty := Position.no_writes ((quiet thick).no_write sub i)
  have last : (V.extend S).changes[V.changes.length]? =
      some (Change.cast V.sameFlag.symm V.sameFree.symm (.store g)) := by
    rw [V.extend_changes, step, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  have ins : (Change.cast V.sameFlag.symm V.sameFree.symm (.store g)).instructions = [.absorb g] :=
    Change.instructions_cast _ _ _
  obtain ⟨w, single, atStage, item⟩ := (V.extend S).prefix_position later initial last ins
  rw [V.extend_stage S le_rfl, V.stage_last] at atStage
  have none : S.shape = [] := by rw [Segment.shape, step]; rfl
  rw [length, Segment.extend_shape_empty V none, F.prefixInterval_succ, index, List.flatMap_append, empty,
    List.nil_append]
  cases i with
  | zero =>
    rw [Nat.add_zero, if_pos rfl, single, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact unit_sites calls occurs atStage item (base thick)
  | succ i =>
    rw [if_neg (by omega : V.shape.length ≠ V.shape.length + (i + 1)), Endpoint.unitProfiles,
      if_neg (Nat.succ_ne_zero _)]
    exact AnalyticSite.corresponds.nil

#print axioms startingSites.of_store

end LiftRequest
end Hilbert16.CleanRoom
