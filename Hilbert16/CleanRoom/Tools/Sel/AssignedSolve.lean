import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.AssignedReadings
import Hilbert16.CleanRoom.AssignedSlots
import Hilbert16.CleanRoom.AssignedSolve
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.DivisorProduct
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.GeneratedSteps
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.GraphSelection
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OrdinaryTestPoints
import Hilbert16.CleanRoom.PairedEquationGerms
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.ReverseExponents
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SolveOpening
import Hilbert16.CleanRoom.SolveStageCore
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoredReverse
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.AnchorTests
import Hilbert16.CleanRoom.Tools.Sel.AssignedAt
import Hilbert16.CleanRoom.Tools.Sel.AssignedReadings
import Hilbert16.CleanRoom.Tools.Sel.AssignedSlots
import Hilbert16.CleanRoom.Tools.Sel.BothEstimates
import Hilbert16.CleanRoom.Tools.Sel.ComparisonInterior
import Hilbert16.CleanRoom.Tools.Sel.ComparisonRow
import Hilbert16.CleanRoom.Tools.Sel.ComparisonSolve
import Hilbert16.CleanRoom.Tools.Sel.EquationAssignment
import Hilbert16.CleanRoom.Tools.Sel.InteriorPowers
import Hilbert16.CleanRoom.Tools.Sel.LiftedThrough
import Hilbert16.CleanRoom.Tools.Sel.OrdinarySolvedPair
import Hilbert16.CleanRoom.Tools.Sel.SampledReadings
import Hilbert16.CleanRoom.Tools.SelCovers
/-! # The assigned tuple through a square solve, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:264–281,319–332,439–493,528–573`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric

open scoped Topology

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {TU : Type} {MU NU KU dU q : ℕ} {GU : FlagSignature MU KU} {bU : Space NU}
  {u : Space q} {YU : Fin (dU + 1) → RealPacketField TU GU (NU + q) (Fin.append bU u)}
  {BU : PacketRegimeWitness (YU 0).core}
  {TW : Type} {MW NW KW dW : ℕ} {GW : FlagSignature MW KW} {bW : Space NW}
  {YW : Fin (dW + 1) → RealPacketField TW GW (NW + q) (Fin.append bW u)}
  {BW : PacketRegimeWitness (YW 0).core}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

set_option maxHeartbeats 4200000 in

theorem assignedAtSel.solve (calculus : Packages.FormulaPacketClosure source)
    (HU : StageHistory source YU BU)
    (HW : StageHistory source YW BW) (start : I.Earlier HW.endpoint)
    (idx : Fin q → Fin (dU + 1)) (reg : Stage.Regular YU idx)
    (ok : (Stage.solveWithRaws YU BU idx HU.ready reg).isSome)
    (sc : ℕ → ℕ) (hsc : StrictMono sc)
    (along : RegimeAt (((Stage.solveWithRaws YU BU idx HU.ready reg).get ok).scalar 0).core
      (fun a => eraseGraphState (BU.point (sc a))))
    (after : (HU.implicit idx reg ok sc hsc along).endpoint.Earlier D)
    (σ : Fin NU ↪ Fin NW) (count : NW = NU + R.mode.fresh)
    (base : ∀ i, bW (σ i) = bU i) (free : KW = KU)
    (retained : ∀ j, (σ j).val = R.mode.fresh + j.val) (hk : I.k = KW)
    {time slot : ℕ → ℕ} {pw B budget depth used small : ℕ}
    {old : J.Earlier HU.endpoint} {proj : CommonInputs J I 1}
    (enough : 2 ≤ small) (preparation : readingBudget pw B used ≤ budget)
    (reference : small + pw + 3 ≤ used) (ordinary : small + (B + 4) + 3 ≤ used)
    (prev : R.assignedAtSel fr start hk old
      ((HU.implicit_earlier idx reg ok sc hsc along).trans after)
      (HU.selectionWithUnknown HW σ count base free) proj time slot pw B budget depth) :
    ∃ (τB : Fin (dU + 1) → Fin (dW + 1)) (regW : Stage.Regular YW (τB ∘ idx))
      (okW : (Stage.solveWithRaws YW BW (τB ∘ idx) HW.ready regW).isSome)
      (sw : ℕ → ℕ) (strict : StrictMono sw)
      (alongW : RegimeAt (((Stage.solveWithRaws YW BW (τB ∘ idx) HW.ready regW).get okW).scalar 0).core
        (fun a => eraseGraphState (BW.point (sw a)))),
      let U' := (HU.implicit idx reg ok sc hsc along).endpoint
      let W' := (HW.implicit (τB ∘ idx) regW okW sw strict alongW).endpoint
      let step := HW.implicit_earlier (τB ∘ idx) regW okW sw strict alongW
      let p : CommonInputs U' W' R.mode.fresh := ⟨σ, count, base, free⟩
      (∀ i, (τB i).val = slot i.val) ∧
      (∀ V : Segment X I W', V.retention = R.retention → V.clock = R.clock →
        R.assignedAtSel fr (start.trans step) hk (old.trans (HU.implicit_earlier idx reg ok sc hsc along))
          after p proj (time ∘ sw) slot pw B small depth) ∧
      (∀ a, a + 1 ≤ used → R.pairedEquation HU.endpoint HW.endpoint a idx (τB ∘ idx)) ∧
      (∀ {O : Endpoint source} (dim : I.k = O.k),
        O.StableThrough HW.endpoint (fun j => Fin.cast dim (R.retention.free (fr j)))
          (R.ambientReferenceTransverse ∘ I.indexAt HW.endpoint start) pw →
        O.StableThrough W' (fun j => Fin.cast dim (R.retention.free (fr j)))
          (R.ambientReferenceTransverse ∘ I.indexAt W' (start.trans step)) pw) ∧
      ∀ {E : Endpoint source} (V : Segment X I E), V.retention = R.retention →
        ∀ trial order accuracy, pw ≤ trial → 2 + max (pw + 1) accuracy ≤ used →
          order + accuracy ≤ used →
          R.trialAtAnchorSel fr V HU.endpoint HW.endpoint R.ambientReferenceTransverse pw order accuracy NU NW idx (τB ∘ idx) ∧
          R.tubeAtAnchorSel fr V HU.endpoint U' HW.endpoint W' R.ambientReferenceTransverse pw trial order accuracy NU NW idx (τB ∘ idx) := by
  obtain ⟨τB, same, readings⟩ := prev.readings calculus preparation
  have fit := (readingBudget.ge _ _ _).trans preparation
  have prior := prev.weaken fit
  have samples := samples_of_paired_sel readings
  obtain ⟨regW, okW, sw, strict, alongW, row, solved, stable, trials⟩ :=
    comparedAtSel.solve R HU HW (calculus.2.1 (l := NW) (q := q) HW) start idx reg ok sc hsc along
      after σ count base free retained hk reference prior.row τB samples
  let step := HW.implicit_earlier (τB ∘ idx) regW okW sw strict alongW
  let W' := (HW.implicit (τB ∘ idx) regW okW sw strict alongW).endpoint
  let U' := (HU.implicit idx reg ok sc hsc along).endpoint
  let p : CommonInputs U' W' R.mode.fresh := ⟨σ, count, base, free⟩
  have test := prior.row.test_inputs prior.power
  have equation := prior.equation.solve HW (by intro one; omega) (τB ∘ idx)
    regW okW sw strict alongW
  obtain ⟨inputs, fields⟩ := ordinaryBudget.implicit_step_sel calculus HU HW old start proj
    idx reg ok sc hsc along (τB ∘ idx) regW okW sw strict alongW σ count base free
    τB (fun _ => rfl) ordinary prior.equation test prior.ordinary readings
    (row.test_inputs prior.power)
  refine ⟨τB, regW, okW, sw, strict, alongW, same, ?_, ?_, stable, trials⟩
  · intro V retain clock
    have whole := comparedAtSel.boundary (V := V) row retain clock
    have inside := whole.interior_powers calculus equation enough prior.power
    exact ⟨prior.power, (by omega : small ≤ used).trans prior.reserve, prior.mono,
      row, inside, equation, prior.stored.extend step, prior.inverse.extend step, inputs, prior.generated.no_store start step rfl,
      assignedSlotsSel.of_samples (p := p) (ι := τB) prior.assigned.1 same solved fields⟩
  · exact fun _ ha => pairedEquation.of_paired_sel calculus prior.equation prior.row.1 test readings idx ha
      (by omega)

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.assignedAtSel.solve
