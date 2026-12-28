import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AssignedAt
import Hilbert16.CleanRoom.AssignedPrefix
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
import Hilbert16.CleanRoom.FinalSelection
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.IntervalCalls
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedEstimates
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.LowerRecord
import Hilbert16.CleanRoom.MatchesThrough
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.PairedPrefix
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixTests
import Hilbert16.CleanRoom.PromotionThreshold
import Hilbert16.CleanRoom.ReadsRoom
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedMatches
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
/-! # The assigned comparisons and correction on a common chart

Apply the inverse estimates at the end of the chronological
calculation. The final history keeps the assigned occurrences
and uses the same powers for the lower derivatives, trials and
comparisons, independently of the chosen Taylor depth.
Source: `05-elimination.tex:233–252,264–332,334–400,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy budget B : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L} {old : Powers}

set_option maxHeartbeats 3200000 in
theorem assignedPrefix.output (calculus : Packages.FormulaPacketClosure source)
    (moderate : R.Moderate old order)
    (done : R.assignedPrefix (liftRadius old) B order accuracy C.changes.length budget)
    (paid : liftBudget old order accuracy ≤ budget) (member : ℕ) :
    let w := R.ambientReferenceTransverse
    let pw := liftRadius old
    let out := R.liftPowers old order
    let threshold := promotionThreshold old order
    Reached source fun Z =>
      ∃ (V : Segment X I Z) (e' r' : ℕ) (M : Layout V e' r'),
        R.keeps M ∧
        R.Comparisons V w (fun _ => pw) (fun _ => pw) order accuracy ∧
        R.Tubes V w (fun _ => pw) (fun _ => pw) order accuracy ∧
        R.argumentComparisons V w (fun _ => pw) order accuracy ∧
        (∀ i c, V.changes[i]? = some c → V.validChange i c) ∧
        V.StoredStart ∧ R.lowerRecords M w pw pw accuracy ∧
        (R.mode.fresh = 1 ∨ (threshold ≤ member ∧ R.SchurAt old (max order 2 + 1) member) →
          M.Bounds (V.hitScale w) order out none ∧
          R.correction M w old out threshold accuracy) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, H, V, O, dim, time, slot, offset, depth,
    lift, matched, tests, current⟩ := done
  rw [C.stage_last] at current
  obtain ⟨_, _, p, proj, values⟩ := current
  have ordered := lift.2.2.2.1
  have row := values.row.boundary (V := V) ordered.1 ordered.2.1
  obtain ⟨T', m', k', n', d', F', b', Y', B', H', W, e', r', M, tail, kept, selection, compare,
    tubes, valid, stored, lower, estimate⟩ :=
    lifted_estimates calculus moderate lift row paid member
  have args := selection.arguments_of_rooms (W.site_rooms_of_calculus calculus) lift.2.2.2.2.2.1
    tail matched tests values.mono values.assigned.1
  exact ⟨T', m', k', n', d', F', b', Y', B', H', W, e', r', M, kept, compare, tubes,
    args, valid, stored, lower, estimate⟩

#print axioms assignedPrefix.output

end Hilbert16.CleanRoom.LiftRequest
