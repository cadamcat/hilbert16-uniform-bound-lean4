import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartBarrier
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.LeftSlackControl
import Hilbert16.CleanRoom.Calculus.PreparedBefore
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PreparedTrialServing
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # Side bounds on trials over a prepared interval
Source: `02-flags.tex:581–634,659–697`; `04-calculus.tex:95–122,795–855`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {Tag : Type} {m n n₁ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₁ : Space n₁}
  {C : PacketCore Tag F n b} {R : PacketRequest m n₁ k b₁}
  {ι : Type} {A : ControlledPacketTests F b₁ R ι} {reserve : ℝ} {nonnegative : 0 ≤ reserve}
  {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order jets : ℕ}
  {near box : Set (ComplexSpace n)} {power weight₀ power₀ outer side lead backstep : ℝ}
  {ceiling : Fin m → ℝ}

/-- The side contour bound holds at the ready targets of the reading family
when its trials use the selected earlier reference and the side room fits. -/
theorem PreparedBeforeData.insideSideAtTrial (P : PreparedBeforeData A reserve nonnegative)
    (service : InsideSideIn C mark order power weight₀ power₀ outer ceiling side lead jets backstep box)
    (shape : LeftSlack.BlockShape F) (weight : side ≤ R.minimumSideWeight)
    (joins : ∀ j, 4 * R.maximumJoinEpsilon j ≤ ceiling j)
    (jet : jets ≤ R.jetOrder) (taylor : jets ≤ R.taylorOrder) (shorter : R.backstep + reserve < backstep)
    (angular : P.reference.InAngularRooms) {inner : ℝ} (less : inner < power)
    (powers : ∀ i, (P.reference.test i).geometry.sidePower ≤ inner)
    (X : FrameTrials C near order P.reference) (fit : X.box ⊆ box)
    {span step : ℝ} (span0 : 0 ≤ span) (step0 : 0 ≤ step) (enough : lead ≤ step) (long : lead < span)
    (room : span + step + 1 < reserve) (start : ∀ i, X.start i = (X.point i).re - span)
    (slow : X.tests.SlowAfter (fun i => X.start i - step))
    (ordinary : ∀ i t, X.start i - step < t → X.tests.reference i t ∈ C.ordinaryDomain)
    (ray : ∀ i, FreeRay C (P.reference.test i).path (X.start i - step)) :
    ∃ gate : RateThreshold m, CommonFar A gate ∧ ∀ i,
      (A.test i).workingAnchor - R.backstep ≤ (X.point i).re → gate.Ready (A.test i).path (X.point i).re →
      weight₀ ≤ (P.reference.test i).geometry.sideWeight → (P.reference.test i).geometry.sidePower ≤ outer →
      InsideSide C weight₀ power₀ (X.sign i) (X.band i) (mark (A.test i).path.freeLog (X.sign i) (X.band i))
        (X.input i) := by
  let Q := R.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right nonnegative)
  have explicit (i : ι) : ExplicitPath (P.reference.test i).path ((P.reference.test i).workingAnchor - Q.backstep) := by
    rw [← (P.reference.test i).geometry_backstep, P.cut]
    exact P.explicit i
  obtain ⟨far, common, inside⟩ :=
    service P.reference weight joins jet taylor shorter angular explicit inner less powers X fit
  have short : span + step < Q.backstep := by
    change span + step < R.backstep + reserve
    linarith only [room, R.backstep_positive]
  have earlier (i : ι) : (P.reference.test i).geometry.commonStart + (span + step) +
      LeftSlack.margin Q (span + step) < (A.test i).workingAnchor - R.backstep := by
    rw [P.cut]
    linarith only [room, LeftSlack.margin_le_one (R := Q) (c := span + step)]
  obtain ⟨gate, commonGate, ready⟩ := X.serves_before_workingCut_of_prepared (A := A) shape span0 step0 long short
    earlier P.floor (fun i e _ => P.rateAgreement i e) start slow ordinary ray common common
  refine ⟨gate, commonGate, fun i past atPoint weightAt powerAt => ?_⟩
  obtain ⟨leads, _, close⟩ := ready i past atPoint
  rw [← P.freeLog i]
  exact inside i (FrameTrials.ServedWith.of_leads close enough leads) weightAt powerAt

#print axioms PreparedBeforeData.insideSideAtTrial

end Hilbert16.CleanRoom
