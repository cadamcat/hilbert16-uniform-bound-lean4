import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AffinePosition
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.PrefixAffine
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.AffineExtension
import Hilbert16.CleanRoom.Tools.Sel.AssignedAffine
import Hilbert16.CleanRoom.Tools.Sel.AssignedAt
import Hilbert16.CleanRoom.Tools.Sel.AssignedPrefix
import Hilbert16.CleanRoom.Tools.Sel.LiftedThrough
import Hilbert16.CleanRoom.Tools.Sel.MatchesThrough
import Hilbert16.CleanRoom.Tools.Sel.PrefixTests
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.Transport
/-! # The affine step of the chronological lift, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:254–269`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

namespace LiftRequest

variable {T : Type} {m k n e r B t pw order accuracy budget : ℕ} {F : FlagSignature m k}
  {b : Space n} {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

set_option maxHeartbeats 2600000 in

theorem assignedPrefixSel.affine (calculus : Packages.FormulaPacketClosure source)
    {l : ℕ} {a c : Space l} {M : Space l ≃L[ℝ] Space l}
    (hc : C.changes[t]? = some (.affine a c M)) (fit : order + accuracy ≤ budget)
    (prev : R.assignedPrefixSel fr pw B order accuracy t (budget + 1)) :
    R.assignedPrefixSel fr pw B order accuracy (t + 1) budget := by
  obtain ⟨_, _, _, _, _, _, _, _, _, H, V, O, dim, time, slot, offset, depth,
    lift, paired, tests, old, _, p, proj, values_sel⟩ := prev
  obtain ⟨c', A', ok, points, equal, next⟩ := C.affine_at hc l a c M rfl
  have later := C.stage_earlier (t + 1)
  rw [← next] at later
  have item : C.changes[t]? = some (.affine (C.stage t).b c' A') :=
    hc.trans (congrArg some (Change.affine_of_instruction equal))
  obtain ⟨d, B', retained, Y', W', H', S, _, step, _, _, kept, row⟩ :=
    assignedAtSel.affine (after := later) calculus (C.stage t).history H c' A' ok points values_sel
  exact assignedPrefixSel.affine_extension c' A' item rfl next lift paired tests values_sel fit
    S d B' retained step kept row

end LiftRequest

end Hilbert16.CleanRoom

#print axioms Hilbert16.CleanRoom.LiftRequest.assignedPrefixSel.affine
