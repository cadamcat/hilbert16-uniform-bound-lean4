import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AssignedPrefix
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InitialBall
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.ProductSites
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RoomAcrossLift
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.AssignedAt
import Hilbert16.CleanRoom.Tools.Sel.FormulaStep
import Hilbert16.CleanRoom.Tools.Sel.LiftedThrough
import Hilbert16.CleanRoom.Tools.Sel.MatchesStore
import Hilbert16.CleanRoom.Tools.Sel.MatchesThrough
import Hilbert16.CleanRoom.Tools.Sel.PrefixTests
import Hilbert16.CleanRoom.Tools.Sel.StartSlices
import Hilbert16.CleanRoom.Tools.SelCovers
/-! # The common prefix of the two chronological lists, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:233–245,264–332,403–435,653–673`.  -/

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

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

def assignedPrefixSel (R : LiftRequest X I L) (fr : Fin kF → Fin X.k) (pw B order accuracy t budget : ℕ) : Prop :=
  Reached source fun E =>
    ∃ (V : Segment X I E) (O : Endpoint source) (dim : I.k = O.k)
      (time slot : ℕ → ℕ) (offset depth : ℕ),
      R.liftedThroughSel fr V dim time R.ambientReferenceTransverse pw order accuracy t ∧
      R.matchesThroughSel fr V O slot pw order accuracy offset t ∧
      R.testsThroughSel fr V O pw order accuracy offset t ∧
      ∃ (old : J.Earlier (C.stage t)) (after : (C.stage t).Earlier D)
        (p : CommonInputs (C.stage t) E R.mode.fresh) (proj : CommonInputs J I 1),
        R.assignedAtSel fr V.earlier V.sameFree old after p proj time slot pw B budget depth

theorem assignedPrefixSel.of_stage (atStage : U = C.stage t)
    (lift : R.liftedThroughSel fr V dim time R.ambientReferenceTransverse pw order accuracy t)
    (paired : R.matchesThroughSel fr V O slot pw order accuracy offset t)
    (tests : R.testsThroughSel fr V O pw order accuracy offset t)
    (values_sel : R.assignedAtSel fr V.earlier V.sameFree old after p proj time slot pw B budget depth) :
    R.assignedPrefixSel fr pw B order accuracy t budget := by
  refine E.reached _ ⟨V, O, dim, time, slot, offset, depth, lift, paired, tests, ?_⟩
  rw [← atStage]
  exact ⟨old, after, p, proj, values_sel⟩

theorem assignedPrefixSel.start (calculus : Packages.FormulaPacketClosure source)
    {powers : Powers} (moderate : R.Moderate powers order) [R.LowerRoomAcross fr R.referenceTransverse powers.availableSource] [R.StartSlices]
    (large : powers.availableSource ≤ pw) (one : 1 ≤ pw) (enough : 2 ≤ budget) :
    R.assignedPrefixSel fr pw B order accuracy 0 budget := by
  obtain ⟨T', m', k', n', d', F', b', Y', B', H, V, time, p, proj, _, _, sites, lift, values_sel⟩ :=
    assigned_start_sel (fr := fr) calculus moderate budget accuracy pw B large one enough
  exact assignedPrefixSel.of_stage C.stage_zero.symm lift (matchesThroughSel.start _ _ _ _ _ _ _ sites)
    (fun _ _ _ _ _ hi => (Nat.not_lt_zero _ hi).elim) values_sel

theorem assignedPrefixSel.weaken {small : ℕ} (prev : R.assignedPrefixSel fr pw B order accuracy t budget)
    (fit : small ≤ budget) : R.assignedPrefixSel fr pw B order accuracy t small := by
  obtain ⟨_, _, _, _, _, _, _, _, _, H, V, O, dim, time, slot, offset, depth,
    lift, paired, tests, old, after, p, proj, values_sel⟩ := prev
  exact assignedPrefixSel.of_stage rfl lift paired tests (values_sel.weaken fit)

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.assignedPrefixSel.of_stage
#print axioms Hilbert16.CleanRoom.LiftRequest.assignedPrefixSel.start
#print axioms Hilbert16.CleanRoom.LiftRequest.assignedPrefixSel.weaken
