import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AssignedReadings
import Hilbert16.CleanRoom.CallEvaluation
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChargePosition
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CoveredFormula
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreshPositions
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixFloor
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.ReplacementPositions
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RoomAcrossLift
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.AssignedAt
import Hilbert16.CleanRoom.Tools.Sel.AssignedPrefix
import Hilbert16.CleanRoom.Tools.Sel.AssignedSlots
import Hilbert16.CleanRoom.Tools.Sel.FormulaStep
import Hilbert16.CleanRoom.Tools.Sel.LiftedThrough
import Hilbert16.CleanRoom.Tools.Sel.MatchSyntax
import Hilbert16.CleanRoom.Tools.Sel.MatchesThrough
import Hilbert16.CleanRoom.Tools.Sel.PrefixTests
import Hilbert16.CleanRoom.Tools.Sel.Relative
import Hilbert16.CleanRoom.Tools.Sel.StartSlices
import Hilbert16.CleanRoom.Tools.Sel.WidthCalculation
import Hilbert16.CleanRoom.Tools.Sel.WidthStage
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.WidthPositions
import Hilbert16.CleanRoom.WidthShape
import Hilbert16.Retest.PrefixSupport
/-! # Lifting the two changes with a fresh width coordinate, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:254–281,283–332,345–352,750–766,917–926`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r t d l B N : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {u : Space 1} {a : Space l} {c : Change J.m J.k} {floor : ThicknessFloor d l J.m J.k}
  {powers : Powers}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

set_option maxHeartbeats 4400000 in

theorem assignedPrefixSel.floor_step (calculus : Packages.FormulaPacketClosure source)
    (moderate : R.Moderate powers N) [R.LowerRoomAcross fr R.referenceTransverse powers.availableSource] [R.StartSlices]
    (low : ∀ ν ∈ Factors.inventory J.F J.instructions C.changes, ∀ᶠ i in atTop,
      R.referenceTransverse i ^ B ≤ monomialValue J.field ν (R.hit i))
    (hc : C.changes[t]? = some c)
    (steps : c.instructions = Replacement.thickness a u floor)
    (form : c.floorShape a u floor)
    (cost : floor.width.exponent ∈ Factors.widthCosts J.F c)
    (reg : ∃ w : StageWidth (C.stage t), HEq w floor.width ∧ w.Regular (C.stage t))
    (pw order accuracy small : ℕ) :
    ∃ required ≥ small, R.assignedPrefixSel fr pw (B + B) order accuracy t required →
      R.assignedPrefixSel fr pw (B + B) order accuracy (t + 1) small := by
  let out := max 2 (max small (order + accuracy))
  let used := out + pw + (B + B) + 7
  have large : 2 ≤ out := le_max_left _ _
  have need : small ≤ out := le_trans (le_max_left _ _) (le_max_right _ _)
  have fit : order + accuracy ≤ out := le_trans (le_max_right _ _) (le_max_right _ _)
  have ref : out + pw + 3 ≤ used := by unfold used; omega
  have ord : out + (B + B + 4) + 3 ≤ used := by unfold used; omega
  obtain ⟨q, mem, before, read, _⟩ :=
    Segment.fresh_first (b₀ := a) (z := 0) (u := u) (f := floor.width.formula)
      (g := Replacement.widthEquation d l J.m J.k floor.power) hc steps
  obtain ⟨w, regular, store, same, bound⟩ := Segment.width_at_position hc mem before read cost reg
  have lt := (List.getElem?_eq_some_iff.mp hc).choose
  have index := (C.boundaries_mono lt.le).2.trans_eq C.structuralIndex_last
  obtain ⟨required, le, step⟩ := width_calculation_sel (fr := fr) calculus moderate low index mem w regular store
    bound pw order accuracy (readingBudget pw (B + B) used + 2)
  have high := readingBudget.ge pw (B + B) used
  refine ⟨required, by omega, ?_⟩
  rintro ⟨T', m', k', n', d', F', b', Y', B', H, V, O, dim, time, slot, offset, depth,
    lift, paired, tests, atStep⟩
  rw [← before] at atStep
  obtain ⟨old, after, p, proj, prev⟩ := atStep
  obtain ⟨v, regW, charged, calls, equal, values_sel, relative, uses⟩ := step le_rfl prev
  exact (assignedPrefixSel.floor_stage calculus hc steps form before.symm w (store.symm.trans read)
    same large fit ref ord le lift paired tests prev v regW equal charged calls values_sel relative uses).weaken need

theorem assignedPrefixSel.thickness (calculus : Packages.FormulaPacketClosure source)
    (moderate : R.Moderate powers N) [R.LowerRoomAcross fr R.referenceTransverse powers.availableSource] [R.StartSlices]
    (low : ∀ ν ∈ Factors.inventory J.F J.instructions C.changes, ∀ᶠ i in atTop,
      R.referenceTransverse i ^ B ≤ monomialValue J.field ν (R.hit i))
    (hc : C.changes[t]? = some (.thickness a u floor))
    (pw order accuracy small : ℕ) :
    ∃ required ≥ small, R.assignedPrefixSel fr pw (B + B) order accuracy t required →
      R.assignedPrefixSel fr pw (B + B) order accuracy (t + 1) small :=
  assignedPrefixSel.floor_step (fr := fr) (floor := floor) (a := a) (u := u) calculus moderate low hc rfl
    (.inl rfl) List.mem_cons_self (moderate.1.2.2.1 _ _ hc) pw order accuracy small

theorem assignedPrefixSel.scaling (calculus : Packages.FormulaPacketClosure source)
    (moderate : R.Moderate powers N) [R.LowerRoomAcross fr R.referenceTransverse powers.availableSource] [R.StartSlices]
    (low : ∀ ν ∈ Factors.inventory J.F J.instructions C.changes, ∀ᶠ i in atTop,
      R.referenceTransverse i ^ B ≤ monomialValue J.field ν (R.hit i))
    {ν : Space J.m} {strict : 0 < exponentOfCoordinates J.m ν} {j : ℕ} {pos : 0 < j}
    {v : Option (PacketFormula d (l + 1) J.m J.k)}
    (hc : C.changes[t]? = some (.scaling d a u ν strict j pos v))
    (pw order accuracy small : ℕ) :
    ∃ required ≥ small, R.assignedPrefixSel fr pw (B + B) order accuracy t required →
      R.assignedPrefixSel fr pw (B + B) order accuracy (t + 1) small := by
  let raw : Width d (l + 1) J.m J.k := ⟨ν, strict, .const 1⟩
  let floor : ThicknessFloor d l J.m J.k := ⟨raw.corrected v, 1, Nat.one_pos⟩
  have cost : floor.width.exponent = ν := by cases v <;> rfl
  obtain ⟨_, w, same, reg, _⟩ := moderate.1.2.2.1 _ _ hc
  refine assignedPrefixSel.floor_step (fr := fr) (floor := floor) (a := a) (u := u) calculus moderate low hc rfl
    (.inr ⟨j, ?_, rfl⟩) ?_ ⟨w, same, reg⟩ pw order accuracy small
  · rw [cost]
    rfl
  · rw [cost]
    exact List.mem_cons_self

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.assignedPrefixSel.floor_step
#print axioms Hilbert16.CleanRoom.LiftRequest.assignedPrefixSel.thickness
#print axioms Hilbert16.CleanRoom.LiftRequest.assignedPrefixSel.scaling
