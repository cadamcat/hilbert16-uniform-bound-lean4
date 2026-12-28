import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AssignedReadings
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LeafBudget
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.ReverseExponents
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.AssignedAt
import Hilbert16.CleanRoom.Tools.Sel.AssignedSlots
import Hilbert16.CleanRoom.Tools.Sel.BaseCalculation
import Hilbert16.CleanRoom.Tools.Sel.BothArithmetic
import Hilbert16.CleanRoom.Tools.Sel.BothEstimates
import Hilbert16.CleanRoom.Tools.SelCovers
/-! # The common tuple of readings before a solve, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:264–281,319–332,439–493`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r pw B depth budget small : ℕ}
  {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {h : I.Earlier E} {dim : I.k = E.k} {slot time : ℕ → ℕ}
  {old : J.Earlier U} {after : U.Earlier D}
  {p : CommonInputs U E R.mode.fresh} {proj : CommonInputs J I 1}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

set_option maxHeartbeats 1300000 in

theorem assignedAtSel.readings (calculus : Packages.FormulaPacketClosure source)
    (prev : R.assignedAtSel fr h dim old after p proj time slot pw B budget depth)
    (reserve : readingBudget pw B small ≤ budget) :
    ∃ τ : Fin (U.d + 1) → Fin (E.d + 1), (∀ i, (τ i).val = slot i.val) ∧
      ∀ i, R.pairedValuesSel fr h dim p pw B small (U.slots i).value (E.slots (τ i)).value := by
  suffices each : ∀ i : Fin (U.d + 1), ∃ j : Fin (E.d + 1), j.val = slot i.val ∧
      R.pairedValuesSel fr h dim p pw B small (U.slots i).value (E.slots j).value by
    choose τ same values_sel using each
    exact ⟨τ, same, values_sel⟩
  intro i
  rcases le_or_gt i.val J.d with initial | later
  · let a := pw + B + small + 5
    have high : small + 1 + 1 + leafAccuracy B (small + 1) a ≤ budget := reserve
    have hd := high.trans prev.reserve
    obtain ⟨j, same, both⟩ := prev.row.initial_pair (o := small + 1) (a := a)
      calculus prev.inside prev.equation prev.power (Nat.succ_pos small)
      (by unfold a; omega) (by unfold a; omega) prev.stored high
      (by omega) (prev.ordinary _ _ high) i initial
    refine ⟨j, same.trans (prev.assigned.1 _ initial).symm, ?_⟩
    intro o t fit
    exact both.weaken calculus prev.equation (prev.row.test_inputs prev.power)
      (by omega) (by unfold a; omega) le_rfl
  · obtain ⟨j, same, both⟩ := prev.assigned.2 i later
    exact ⟨j, same.symm, fun o t fit => both o t (fit.trans ((readingBudget.ge _ _ _).trans reserve))⟩

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.assignedAtSel.readings
