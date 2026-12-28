import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AssignedAt
import Hilbert16.CleanRoom.AssignedSlots
import Hilbert16.CleanRoom.AuxiliaryStore
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.ComparisonInterior
import Hilbert16.CleanRoom.ComparisonRow
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.DivisorSite
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaStep
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InitialBall
import Hilbert16.CleanRoom.IntervalCalls
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.MatchesStore
import Hilbert16.CleanRoom.MatchesThrough
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.PairedPrefix
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixTests
import Hilbert16.CleanRoom.ProductSites
import Hilbert16.CleanRoom.ReadsRoom
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
/-! # The common prefix of the two chronological lists

Keep the opening chart, its sequence of anchors, the slot
assignment and both comparisons on the preceding stages.
The number of stores and the Taylor depth may depend on the
requested precision.
Source: `05-elimination.tex:233–245,264–332,403–435,653–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r order accuracy pw B t offset depth budget : ℕ} {F : FlagSignature m k}
  {b : Space n} {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E O U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {slot time : ℕ → ℕ} {dim : I.k = O.k}
  {old : J.Earlier U} {after : U.Earlier D}
  {p : CommonInputs U E R.mode.fresh} {proj : CommonInputs J I 1}

def assignedPrefix (R : LiftRequest X I L) (pw B order accuracy t budget : ℕ) : Prop :=
  Reached source fun E =>
    ∃ (V : Segment X I E) (O : Endpoint source) (dim : I.k = O.k)
      (time slot : ℕ → ℕ) (offset depth : ℕ),
      R.liftedThrough V dim time R.ambientReferenceTransverse pw order accuracy t ∧
      R.matchesThrough V O slot pw order accuracy offset t ∧
      R.testsThrough V O pw order accuracy offset t ∧
      ∃ (old : J.Earlier (C.stage t)) (after : (C.stage t).Earlier D)
        (p : CommonInputs (C.stage t) E R.mode.fresh) (proj : CommonInputs J I 1),
        R.assignedAt V.earlier V.sameFree old after p proj time slot pw B budget depth

theorem assignedPrefix.of_stage (atStage : U = C.stage t)
    (lift : R.liftedThrough V dim time R.ambientReferenceTransverse pw order accuracy t)
    (paired : R.matchesThrough V O slot pw order accuracy offset t)
    (tests : R.testsThrough V O pw order accuracy offset t)
    (values : R.assignedAt V.earlier V.sameFree old after p proj time slot pw B budget depth) :
    R.assignedPrefix pw B order accuracy t budget := by
  refine E.reached _ ⟨V, O, dim, time, slot, offset, depth, lift, paired, tests, ?_⟩
  rw [← atStage]
  exact ⟨old, after, p, proj, values⟩

theorem assignedPrefix.start (calculus : Packages.FormulaPacketClosure source)
    {powers : Powers} (moderate : R.Moderate powers order)
    (large : powers.availableSource ≤ pw) (one : 1 ≤ pw) (enough : 2 ≤ budget) :
    R.assignedPrefix pw B order accuracy 0 budget := by
  obtain ⟨T', m', k', n', d', F', b', Y', B', H, V, time, p, proj, _, _, sites, lift, values⟩ :=
    assigned_start calculus moderate budget accuracy pw B large one enough
  exact assignedPrefix.of_stage C.stage_zero.symm lift (matchesThrough.start _ _ _ _ _ _ _ sites)
    (fun _ _ _ _ _ hi => (Nat.not_lt_zero _ hi).elim) values

theorem assignedPrefix.weaken {small : ℕ} (prev : R.assignedPrefix pw B order accuracy t budget)
    (fit : small ≤ budget) : R.assignedPrefix pw B order accuracy t small := by
  obtain ⟨_, _, _, _, _, _, _, _, _, H, V, O, dim, time, slot, offset, depth,
    lift, paired, tests, old, after, p, proj, values⟩ := prev
  exact assignedPrefix.of_stage rfl lift paired tests (values.weaken fit)

def assignedPrefix.Finish (_ : R.assignedPrefix pw B order accuracy C.changes.length budget) : Prop :=
  Reached source fun E =>
    ∃ (V : Segment X I E) (O : Endpoint source) (dim : I.k = O.k)
      (time : ℕ → ℕ) (p : CommonInputs D E R.mode.fresh) (proj : CommonInputs J I 1),
      R.liftedThrough V dim time R.ambientReferenceTransverse pw order accuracy C.changes.length ∧
      R.argumentComparisons V R.ambientReferenceTransverse (fun _ => pw) order accuracy ∧
      R.compared V C.earlier (.inl rfl) p proj time R.ambientReferenceTransverse pw budget
        (Fin.elim0 : Fin 0 → Space D.m)

theorem assignedPrefix.finish_of_calculus (calculus : Packages.FormulaPacketClosure source)
    (prev : R.assignedPrefix pw B order accuracy C.changes.length budget) : assignedPrefix.Finish prev := by
  obtain ⟨T', m', k', n', d', F', b', Y', B', H, V, O, dim, time, slot, offset, depth,
    lift, paired, tests, last⟩ := prev
  rw [C.stage_last] at last
  obtain ⟨_, _, p, proj, values⟩ := last
  have ordered := lift.2.2.2.1
  exact ⟨T', m', k', n', d', F', b', Y', B', H, V, O, dim, time, p, proj, lift,
    tests.finish_of_rooms (V.site_rooms_of_calculus calculus) paired lift values.mono values.assigned.1,
    values.row.boundary ordered.1 ordered.2.1⟩

#print axioms assignedPrefix.of_stage
#print axioms assignedPrefix.start
#print axioms assignedPrefix.weaken
#print axioms assignedPrefix.finish_of_calculus

end Hilbert16.CleanRoom.LiftRequest
