import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AssignedAt
import Hilbert16.CleanRoom.AssignedPrefix
import Hilbert16.CleanRoom.AssignedSelections
import Hilbert16.CleanRoom.AuxiliaryStore
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.MatchesThrough
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.PairedPrefix
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixTests
import Hilbert16.CleanRoom.ReadsRoom
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SampleStep
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
/-! # Sampling the old chart without a new structural change

The actual final center hit already selects the required
indices and the correct room. Keep the assigned stores,
both comparisons and the lifted calculation unchanged.
Source: `05-elimination.tex:43–58,254–269,383–400,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r B t pw order accuracy budget : ℕ} {F : FlagSignature m k}
  {b : Space n} {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}

set_option maxHeartbeats 2800000 in
theorem assignedPrefix.sample (calculus : Packages.FormulaPacketClosure source)
    {powers : Powers} {N : ℕ} (moderate : R.Moderate powers N)
    (large : powers.availableSource ≤ pw)
    {c : Change J.m J.k} (hc : C.changes[t]? = some c) (inactive : c.shape = none)
    {a : Instruction} (one : c.instructions = [a]) (sample : a.sample)
    (prev : R.assignedPrefix pw B order accuracy t budget) :
    R.assignedPrefix pw B order accuracy (t + 1) budget := by
  obtain ⟨_, _, _, _, _, _, _, _, _, H, V, O, dim, time, slot, offset, depth,
    lift, paired, tests, old, _, p, proj, values⟩ := prev
  have more := lift.skip hc inactive
  have ordered := lift.2.2.2.1
  have matched := paired.skip hc inactive (by
    intro i hi
    rw [one] at hi
    obtain rfl := List.mem_singleton.mp hi
    cases i <;> first | exact False.elim sample | exact ⟨rfl, fun h => False.elim h⟩)
  have tested : R.testsThrough V O pw order accuracy offset (t + 1) :=
    tests.skip (W := V) hc inactive (.inl rfl) List.take_length
  have target := C.stage_earlier (t + 1)
  rcases C.sample_at hc one sample with ⟨s, hs, eq⟩ | ⟨offset, small, fixed, ok, eq⟩ |
    ⟨S, B', cut, pts, eq⟩
  · rw [← eq] at target
    exact assignedPrefix.of_stage eq more matched tested
      (assignedAt.subsequence (after := target) calculus ordered.1 ordered.2.1
        (C.stage t).history s hs values)
  · rw [← eq] at target
    exact assignedPrefix.of_stage eq more matched tested
      (assignedAt.adjust (after := target) calculus ordered.1 ordered.2.1
        (C.stage t).history offset small fixed ok values)
  · rw [← eq] at target
    exact assignedPrefix.of_stage eq more matched tested
      (assignedAt.narrow (after := target) calculus ordered.1 ordered.2.1
        (C.stage t).history S B' cut pts values moderate large)

#print axioms assignedPrefix.sample

end Hilbert16.CleanRoom.LiftRequest
