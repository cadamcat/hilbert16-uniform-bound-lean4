import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AssignedAt
import Hilbert16.CleanRoom.AssignedSlots
import Hilbert16.CleanRoom.BaseCalculation
import Hilbert16.CleanRoom.BothArithmetic
import Hilbert16.CleanRoom.BothEstimates
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LeafBudget
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.ReverseExponents
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
/-! # The common tuple of readings before a solve

The initial slots use the reverse calculation. For each
later slot the preceding steps already give the comparison
at its assigned index. Restriction of the resulting tuple
to the equation indices uses the very same assignment for
all orders, on both domains.
Source: `05-elimination.tex:264–281,319–332,439–493`. -/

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

def readingBudget (pw B small : ℕ) :=
  small + 1 + 1 + leafAccuracy B (small + 1) (pw + B + small + 5)

theorem readingBudget.ge (pw B small : ℕ) : small ≤ readingBudget pw B small :=
  (Nat.le_succ small).trans ((Nat.le_succ _).trans (Nat.le_add_right _ _))

set_option maxHeartbeats 1300000 in
theorem assignedAt.readings (calculus : Packages.FormulaPacketClosure source)
    (prev : R.assignedAt h dim old after p proj time slot pw B budget depth)
    (reserve : readingBudget pw B small ≤ budget) :
    ∃ τ : Fin (U.d + 1) → Fin (E.d + 1), (∀ i, (τ i).val = slot i.val) ∧
      ∀ i, R.pairedValues h dim p pw B small (U.slots i).value (E.slots (τ i)).value := by
  suffices each : ∀ i : Fin (U.d + 1), ∃ j : Fin (E.d + 1), j.val = slot i.val ∧
      R.pairedValues h dim p pw B small (U.slots i).value (E.slots j).value by
    choose τ same values using each
    exact ⟨τ, same, values⟩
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

#print axioms readingBudget.ge
#print axioms assignedAt.readings

end Hilbert16.CleanRoom.LiftRequest
