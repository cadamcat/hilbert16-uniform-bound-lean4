import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.OrdinaryTestPoints
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SampledReadings
import Hilbert16.CleanRoom.ScalarEstimate
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SolveStageCore
import Hilbert16.CleanRoom.StoreCompare
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.AssignedSlots
import Hilbert16.CleanRoom.Tools.Sel.BothEstimates
import Hilbert16.CleanRoom.Tools.Sel.ComparisonSolve
import Hilbert16.CleanRoom.Tools.Sel.OrdinarySolvedPair
import Hilbert16.CleanRoom.Tools.Sel.OrdinaryTuple
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.TrialBlock
/-! # The assigned tuple in the two tests of an equation, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:264–281,319–332,439–493,528–573`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r pw B budget q accuracy : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {h : I.Earlier E} {dim : I.k = E.k} {slot time : ℕ → ℕ}
  {p : CommonInputs U E R.mode.fresh} {ι : Fin (U.d + 1) → Fin (E.d + 1)}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

theorem samples_of_paired_sel
    (slots : ∀ i, R.pairedValuesSel fr h dim p pw B budget (U.slots i).value (E.slots (ι i)).value) :
    SlotSamples p.ordinary (Fin.cast p.free.symm) ι E.anchors.point
      (fun j => Fin.cast dim (R.retention.free (fr j))) (R.ambientReferenceTransverse ∘ I.indexAt E h)
      pw budget (fun i => (U.slots i).value) (fun i => (E.slots i).value) := by
  intro o a fit i
  have cmp := (slots i o a fit).1
  unfold CommonInputs.scalarEstimate at cmp
  rw [show p.project = ⇑(select p.ordinary (Fin.cast p.free.symm)) from funext p.project_eq_select] at cmp
  exact cmp

theorem assignedSlotsSel.of_samples (initial : ∀ l ≤ J.d, slot l = I.d + 1 + l)
    (same : ∀ i, (ι i).val = slot i.val)
    (samples : SlotSamples p.ordinary (Fin.cast p.free.symm) ι E.anchors.point
      (fun j => Fin.cast dim (R.retention.free (fr j))) (R.ambientReferenceTransverse ∘ I.indexAt E h)
      pw budget (fun i => (U.slots i).value) (fun i => (E.slots i).value))
    (ordinary : ∀ i o a, o + a ≤ budget → R.ordinaryJets h p (B + 4) o a 0
      (U.slots i).value (E.slots (ι i)).value) :
    R.assignedSlotsSel fr h dim p slot pw B budget := by
  refine ⟨initial, ?_⟩
  intro i _
  refine ⟨ι i, (same i).symm, ?_⟩
  intro o a fit
  refine ⟨?_, ordinary i o a fit⟩
  unfold CommonInputs.scalarEstimate
  rw [show p.project = ⇑(select p.ordinary (Fin.cast p.free.symm)) from funext p.project_eq_select]
  exact samples o a fit i

theorem ordinaryEquation.of_paired_sel (calculus : Packages.FormulaPacketClosure source)
    (equation : R.openingEquation h time) (test : R.testInputsSel fr h dim p pw)
    (slots : ∀ i, R.pairedValuesSel fr h dim p pw B budget (U.slots i).value (E.slots (ι i)).value)
    (idx : Fin q → Fin (U.d + 1)) (enough : accuracy + 1 ≤ budget) :
    R.ordinaryEquation U E accuracy idx (ι ∘ idx) := by
  refine ⟨p, rfl, rfl, test.2.1, ?_⟩
  exact bothEstimatesSel.tuple (order := 0) (B := B) (loss := fun _ => 0)
    calculus equation test (fun i => slots (idx i) 0 (accuracy + 1) (by omega))

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.samples_of_paired_sel
#print axioms Hilbert16.CleanRoom.LiftRequest.assignedSlotsSel.of_samples
#print axioms Hilbert16.CleanRoom.LiftRequest.ordinaryEquation.of_paired_sel
