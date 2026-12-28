import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AuxiliaryStore
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveChronology
import Hilbert16.CleanRoom.PassiveOpening
import Hilbert16.CleanRoom.PassivePair
import Hilbert16.CleanRoom.PassiveSegment
import Hilbert16.CleanRoom.PassiveSizes
import Hilbert16.CleanRoom.ResidualPath
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
/-! # The recorded input through the paired prefix

The residual of the next promotion is different from
every exogenous input of the center layout. Consequently
it is retained at the opening, including its reorder,
and then passes through each corresponding change.
Source: `05-elimination.tex:84–98,137–146,254–269,305–308`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r t d l : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {a : Space l} {p : Promotion l J.m J.k}
  {v : Option (PacketFormula d (l + 1) J.m J.k)}

theorem orderedThrough.split_shape (chron : R.orderedThrough V t) :
    ∃ (s : ℕ) (perm rest : List (Change I.m I.k)), R.mode.reorder perm ∧
      V.shape = (R.mode.withStored s :: perm).filterMap Change.shape ++
        rest.filterMap Change.shape ∧
      List.Forall₂ Shape.lifted ((C.changes.take t).filterMap Change.shape)
        (rest.filterMap Change.shape) := by
  obtain ⟨_, _, depth, extra, perm, rest, _, reorder, stores, changes, pair⟩ := chron
  have none : (reverseBlock J.n (I.d + 1) I.m I.k depth ++ extra).filterMap Change.shape = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun s hs => ?_
    obtain ⟨c, hc, eq⟩ := List.mem_filterMap.mp hs
    rcases List.mem_append.mp hc with left | right
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp left
      cases eq
    obtain ⟨_, _, _, rfl⟩ := (stores _ right).isStore
    cases eq
  refine ⟨I.d + 1 + extra.length, perm, rest, reorder, ?_, pair.1⟩
  rw [Segment.shape, changes, List.filterMap_append, List.filterMap_append, List.filterMap_append,
    List.filterMap_append, none,
    show ([Change.select] : List (Change I.m I.k)).filterMap Change.shape = [] from rfl,
    show ([Change.select, Change.adjust] : List (Change I.m I.k)).filterMap Change.shape = [] from rfl,
    List.nil_append, List.nil_append, List.append_nil]

theorem orderedThrough.residual (chron : R.orderedThrough V t)
    (hc : C.changes[t]? = some (.promotion d a p v))
    {j : Fin (J.n + J.k)} (added : j ∉ range C.retention.position)
    (path : Change.preserves (C.changes.take t) (InputPlace.ofIndex j)
      (InputPlace.residual p.residual)) :
    R.ambientSlot j ∉ range V.retention.position ∧
      Change.preserves V.changes (InputPlace.ofIndex (R.ambientSlot j))
        ((InputPlace.residual p.residual).shift R.mode.fresh) := by
  constructor
  · rw [chron.1, R.ambientSlot_mem]
    exact added
  rw [R.place_ambientSlot]
  have hi : (InputPlace.ofIndex j).retained J.n := by
    induction j using Fin.addCases with
    | left u => rw [InputPlace.ofIndex_left]; exact u.isLt
    | right u => rw [InputPlace.ofIndex_right]; trivial
  have other {s : ℕ} (count : ℕ) (b : Space s) (q : Promotion s I.m I.k) (ξ : Fin e)
      (mode : R.mode = .promotion count b q ξ) :
      InputPlace.ofIndex j ≠ InputPlace.residual q.residual := by
    have spec := R.prescribed
    rw [mode, Transverse.matchesWidth] at spec
    have dim : s = J.n := Nat.succ.inj (spec.2.1.trans R.augmented.1)
    have read := InputPlace.ofIndex_residual dim R.augmented.2.1
      (R.promotion_slot s count b q ξ mode)
    exact fun eq => (L.passive ξ).ne_residual hc path (read.trans eq.symm)
  obtain ⟨s, perm, rest, reorder, split, pair⟩ := chron.split_shape
  have size := V.shape_fits
  rw [split, follows_append, R.augmented.1] at size
  obtain ⟨_, start, tail⟩ := size
  obtain ⟨dim, first⟩ := reorder.opening s hi other start
  have fit := C.shape_fits
  rw [Segment.shape, ← List.take_append_drop t C.changes, List.filterMap_append, follows_append] at fit
  obtain ⟨_, prefixFit, _⟩ := fit
  change Follows Shape.keeps V.shape _ _
  rw [split, follows_append]
  exact ⟨_, first, Shape.follows_lifted pair prefixFit tail dim path⟩

#print axioms orderedThrough.split_shape
#print axioms orderedThrough.residual

end Hilbert16.CleanRoom.LiftRequest
