import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PreparedFreeClockOrder
import Hilbert16.CleanRoom.Calculus.ScheduledChildCut
import Hilbert16.CleanRoom.Calculus.WindowDatumAdmissionExact
import Hilbert16.CleanRoom.Calculus.WindowDatumCleanupReply
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowReadingCut
import Hilbert16.CleanRoom.Calculus.WindowServingReads
/-! # The cleaned analytic probe at its admitted trial -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C chart : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ}
  {D : PacketData C} {Q : ChildCut m k b}
  {n₀ : ℕ} {b₀ : Space n₀} {R₀ : PacketRequest m n₀ k b₀} {ι : Type}
  {A : ControlledPacketTests F b₀ R₀ ι} {near : Set (ComplexSpace n)} {order : ℕ}
  {X : WindowFrameTrials chart near order A}

/-- At the literal working cut the admitted reference pays the
consecutive floor and the lead at the original trial point.
Source: `04-calculus.tex:42–77,494–537,839–869`. -/
theorem reading_of_admittedServedWindow
    (served : WindowFrameServing chart mark power
      (Q.working.familyAdmission (Q.reserve) (Q.nonnegative)) X)
    {lead span : ℝ} (enough : max lead 0 + Q.reserve < span)
    (started : ∀ i, (served.actual.test i).geometry.commonStart = X.start i)
    (start : ∀ i, X.start i = (X.point i).re - span)
    (explicit : ∀ i, ExplicitRulesTo (A.test i).path ((A.test i).workingAnchor - R₀.backstep))
    (carries : ChartCarries chart power served.actual → D.carrier.Carries served.actual)
    (floor : FloorAfterStarts served.actual) :
    ∃ reading : WindowFrameServing chart mark power Q.working X,
      Q.Admits D reading.actual ∧ FloorAfterStarts reading.actual ∧
      ∀ i, (reading.actual.test i).geometry.commonStart + lead < (X.point i).re := by
  have room (i : ι) :
      (served.actual.test i).geometry.commonStart + Q.reserve + max lead 0 < (X.point i).re := by
    rw [started i, start i]
    linarith only [enough]
  have late (i : ι) : (served.actual.test i).workingAnchor - Q.working.backstep < (X.point i).re := by
    have clock := (served.actual.test i).geometry_backstep
    change (served.actual.test i).geometry.commonStart =
      (served.actual.test i).workingAnchor - (Q.working.backstep + Q.reserve) at clock
    linarith only [clock, room i, le_max_right lead 0]
  let fit := Q.working.refines_familyAdmission (Q.nonnegative)
  let reading := served.atReadingCut (reserve0 := Q.nonnegative) fit late
  have carried := carries (served.chartCarries explicit fun i l =>
    FreePath.monotoneOn_freeReferenceLog _ (explicit i).tuned.follows l)
  obtain ⟨admitted, clock⟩ := served.admits_atChildCut D Q late carried
  have readingFloor : FloorAfterStarts reading.actual := by
    intro i u past
    exact floor i u (((served.actual.test i).commonStart_le_weakenCut fit).trans_lt past)
  refine ⟨reading, admitted, readingFloor, fun i => ?_⟩
  rw [show (reading.actual.test i).geometry.commonStart =
      (served.actual.test i).geometry.commonStart + Q.reserve from clock i]
  exact (add_le_add le_rfl (le_max_left _ _)).trans_lt (room i)

#print axioms reading_of_admittedServedWindow

end Hilbert16.CleanRoom.PositiveAnalytic
