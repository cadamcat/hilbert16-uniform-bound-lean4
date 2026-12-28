import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AffineExtension
import Hilbert16.CleanRoom.AffinePosition
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.AssignedAffine
import Hilbert16.CleanRoom.AssignedAt
import Hilbert16.CleanRoom.AssignedPrefix
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.MatchesThrough
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.PrefixTests
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Transport
/-! # The affine step of the chronological lift

Extend the matrix by the identity on the additional
ordinary inputs and read the earlier estimates through
this extension.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:254–269`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem Change.affine_of_instruction {n n' m k : ℕ} {a b : Space n} {c d : Space n'}
    {A : Space n ≃L[ℝ] Space n} {B : Space n' ≃L[ℝ] Space n'}
    (same : Instruction.affine a b A = .affine c d B) :
    (Change.affine a b A : Change m k) = .affine c d B := by
  cases same
  rfl

namespace LiftRequest

variable {T : Type} {m k n e r B t pw order accuracy budget : ℕ} {F : FlagSignature m k}
  {b : Space n} {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}

set_option maxHeartbeats 2600000 in
theorem assignedPrefix.affine (calculus : Packages.FormulaPacketClosure source)
    {l : ℕ} {a c : Space l} {M : Space l ≃L[ℝ] Space l}
    (hc : C.changes[t]? = some (.affine a c M)) (fit : order + accuracy ≤ budget)
    (prev : R.assignedPrefix pw B order accuracy t (budget + 1)) :
    R.assignedPrefix pw B order accuracy (t + 1) budget := by
  obtain ⟨_, _, _, _, _, _, _, _, _, H, V, O, dim, time, slot, offset, depth,
    lift, paired, tests, old, _, p, proj, values⟩ := prev
  obtain ⟨c', A', ok, points, equal, next⟩ := C.affine_at hc l a c M rfl
  have later := C.stage_earlier (t + 1)
  rw [← next] at later
  have item : C.changes[t]? = some (.affine (C.stage t).b c' A') :=
    hc.trans (congrArg some (Change.affine_of_instruction equal))
  obtain ⟨d, B', retained, Y', W', H', S, _, step, _, _, kept, row⟩ :=
    assignedAt.affine (after := later) calculus (C.stage t).history H c' A' ok points values
  exact assignedPrefix.affine_extension c' A' item rfl next lift paired tests values fit
    S d B' retained step kept row

#print axioms assignedPrefix.affine

end LiftRequest
end Hilbert16.CleanRoom
