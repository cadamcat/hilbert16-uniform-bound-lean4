import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AssignedReadings
import Hilbert16.CleanRoom.AssignedSlots
import Hilbert16.CleanRoom.CallEvaluation
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChargePosition
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CoveredFormula
import Hilbert16.CleanRoom.DivisorProduct
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreshPositions
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixRegular
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.ReplacementPositions
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.ReverseExponents
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StoredReverse
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RoomAcrossLift
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.AssignedAt
import Hilbert16.CleanRoom.Tools.Sel.AssignedPrefix
import Hilbert16.CleanRoom.Tools.Sel.AssignedSlots
import Hilbert16.CleanRoom.Tools.Sel.ComparisonInterior
import Hilbert16.CleanRoom.Tools.Sel.FormulaStep
import Hilbert16.CleanRoom.Tools.Sel.InteriorPowers
import Hilbert16.CleanRoom.Tools.Sel.LiftedThrough
import Hilbert16.CleanRoom.Tools.Sel.MatchSyntax
import Hilbert16.CleanRoom.Tools.Sel.MatchesThrough
import Hilbert16.CleanRoom.Tools.Sel.PrefixTests
import Hilbert16.CleanRoom.Tools.Sel.RegularStage
import Hilbert16.CleanRoom.Tools.Sel.StartSlices
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.WrittenSlot
import Hilbert16.Retest.PrefixSupport
/-! # A regular coordinate replacement in the chronological lift, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:254–281,310–332,439–493,710–724`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r t d l B N : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {u z : Space 1} {c : Space l} {operand : PacketFormula d (l + 1) J.m J.k}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

set_option maxHeartbeats 3200000 in

theorem assignedPrefixSel.regular (calculus : Packages.FormulaPacketClosure source)
    {powers : Powers} (moderate : R.Moderate powers N) [R.LowerRoomAcross fr R.referenceTransverse powers.availableSource] [R.StartSlices]
    (low : ∀ ν ∈ Factors.inventory J.F J.instructions C.changes, ∀ᶠ i in atTop,
      R.referenceTransverse i ^ B ≤ monomialValue J.field ν (R.hit i))
    (hc : C.changes[t]? = some (.regular c z u operand))
    (pw order accuracy small : ℕ) (power : 1 ≤ pw) :
    ∃ required ≥ small, R.assignedPrefixSel fr pw B order accuracy t required →
      R.assignedPrefixSel fr pw B order accuracy (t + 1) small := by
  let out := max 2 (max small (order + accuracy))
  let used := out + pw + B + 7
  have large : 2 ≤ out := le_max_left _ _
  have need : small ≤ out := le_trans (le_max_left _ _) (le_max_right _ _)
  have fit : order + accuracy ≤ out := le_trans (le_max_right _ _) (le_max_right _ _)
  have ref : out + pw + 3 ≤ used := by unfold used; omega
  have ord : out + (B + 4) + 3 ≤ used := by unfold used; omega
  obtain ⟨q, mem, before, read, _⟩ :=
    Segment.fresh_first (b₀ := c) (z := z) (u := u) (f := operand)
      (g := Replacement.regularEquation d l J.m J.k) hc rfl
  have write : q.instruction.writesSlot = some d := by rw [read]; rfl
  obtain ⟨_, _, f, eq, _⟩ := D.write_at_position q (Segment.interval_path mem).1 d write
  have lt := (List.getElem?_eq_some_iff.mp hc).choose
  have index := (C.boundaries_mono lt.le).2.trans_eq C.structuralIndex_last
  obtain ⟨required, le, step⟩ := storage_request_sel (fr := fr) calculus moderate low index mem f eq
    pw order accuracy (readingBudget pw B used + 2) power
  have high := readingBudget.ge pw B used
  refine ⟨required, by omega, ?_⟩
  rintro ⟨T', m', k', n', d', F', b', Y', B', H, V, O, dim, time, slot, offset, depth,
    lift, paired, tests, atStep⟩
  rw [← before] at atStep
  obtain ⟨old, after, p, proj, prev⟩ := atStep
  obtain ⟨g, admW, charged, calls, okW, posW, canW, values_sel, uses⟩ := step le_rfl prev.reserve prev.row
    V.sameFlag prev.inside prev.equation prev.stored prev.inverse prev.ordinary prev.assigned
  exact (assignedPrefixSel.regular_stage calculus hc before.symm f (eq.symm.trans read) large fit
    ref ord le lift paired tests prev g admW okW posW canW charged calls values_sel uses).weaken need

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.assignedPrefixSel.regular
