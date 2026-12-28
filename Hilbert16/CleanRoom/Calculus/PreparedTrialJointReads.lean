import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.ExplicitFreePath
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.LeftSlackControl
import Hilbert16.CleanRoom.Calculus.PreparedBefore
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PreparedTrialServing
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialBandReads
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # Joint band reads on prepared trials
Source: `04-calculus.tex:46–77,95–122,197–205,795–855,948–1004`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {Tag : Type} {m n n₁ k s : ℕ} {F : FlagSignature m k} {b : Space n} {b₁ : Space n₁}
  {C : PacketCore Tag F n b} {K : Fin s → PacketCore Tag F n b}
  {R₁ : PacketRequest m n₁ k b₁} {R : PacketRequest m n k b}
  {ι : Type} {A : ControlledPacketTests F b₁ R₁ ι} {reserve : ℝ} {nonnegative : 0 ≤ reserve}
  {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order jets : ℕ}
  {near box : Set (ComplexSpace n)} {power lead side back : ℝ} {join : Fin m → ℝ}

/-- Read all the equations and the first-band real mark at the ready targets
of one trial family. The reference supplies the service columns before the
targets, and the original family supplies their marks and real logarithms. -/
theorem PreparedBeforeData.jointBandReadsAtTrial (P : PreparedBeforeData A reserve nonnegative)
    (reads : JointBandReadsIn C mark order power K R side back join jets box lead) (shape : LeftSlack.BlockShape F)
    (weight : side ≤ R₁.minimumSideWeight) (joins : ∀ j, R₁.maximumJoinEpsilon j ≤ join j)
    (jet : jets ≤ R₁.jetOrder) (taylor : jets ≤ R₁.taylorOrder) (shorter : R₁.backstep + reserve < R.backstep)
    (angular : P.reference.InAngularRooms) {inner : ℝ} (less : inner < power)
    (powers : ∀ i, (P.reference.test i).geometry.sidePower ≤ inner)
    (X : FrameTrials C near order P.reference) (fit : X.box ⊆ box)
    {span step : ℝ} (step0 : 0 ≤ step) (backStep : back ≤ step) (long : lead < span) (span0 : 0 ≤ span)
    (room : span + step + 1 < reserve) (start : ∀ i, X.start i = (X.point i).re - span)
    (slowOne : X.tests.SlowAfter (fun i => X.start i - 1))
    (slowStep : X.tests.SlowAfter (fun i => X.start i - step))
    (ordinary : ∀ i t, X.start i - step < t → X.tests.reference i t ∈ C.ordinaryDomain)
    (ray : ∀ i, FreeRay C (P.reference.test i).path (X.start i - step))
    (fringe : ∀ i,
      ((A.test i).geometry.room (X.sign i) (X.band i)).good (X.point i).re -
          ((A.test i).geometry.room (X.sign i) (X.band i)).collarWidth (X.point i).re < signedHeight (X.sign i) (X.point i) →
      ((P.reference.test i).geometry.room (X.sign i) (X.band i)).good (X.point i).re -
          ((P.reference.test i).geometry.room (X.sign i) (X.band i)).collarWidth (X.point i).re < signedHeight (X.sign i) (X.point i)) :
    ∃ M p : ℝ, 0 < M ∧ 0 < p ∧ ∀ w ε : ℝ, 0 < ε → ∃ gate : RateThreshold m, CommonFar A gate ∧
      ∀ i, (A.test i).workingAnchor - R₁.backstep ≤ (X.point i).re → gate.Ready (A.test i).path (X.point i).re →
        (∀ sign, mark (A.test i).path.freeLog sign C.firstBand =
          C.realLift (freePathInput (A.test i).path (X.tests.reference i) (X.point i).re)) ∧
        ∀ e, ∃ r : RepresentativeAt ((K e).raw (X.sign i) ⟨(X.band i).castSucc, 0⟩)
            (mark (A.test i).path.freeLog (X.sign i) (X.band i)) (X.input i),
          BandRead (K e) R M w ε (fun l => (A.test i).path.referenceLog (F.freeNode l) (X.point i).re) r ∧
          (((A.test i).geometry.room (X.sign i) (X.band i)).good (X.point i).re -
              ((A.test i).geometry.room (X.sign i) (X.band i)).collarWidth (X.point i).re < signedHeight (X.sign i) (X.point i) →
            BandSeam (K e) R (ε * Real.exp (-w * (A.test i).path.referenceLog (X.band i) (X.point i).re))
              (mark (A.test i).path.freeLog) r ∧ OwnSeam C (K e) R M p (mark (A.test i).path.freeLog) r) := by
  let Q := R₁.withBackstep (R₁.backstep + reserve) (le_add_of_nonneg_right nonnegative)
  have explicit (i : ι) : ExplicitPath (P.reference.test i).path ((P.reference.test i).workingAnchor - Q.backstep) := by
    rw [← (P.reference.test i).geometry_backstep, P.cut]
    exact P.explicit i
  obtain ⟨initial, M, p, initialCommon, M0, p0, read⟩ :=
    reads P.reference weight joins jet taylor shorter angular (fun i => (explicit i).tuned) explicit
      inner less powers X fit slowOne
  refine ⟨M, p, M0, p0, fun w ε ε0 => ?_⟩
  obtain ⟨target, targetCommon, read⟩ := read w ε ε0
  have short : span + step < Q.backstep := by
    change span + step < R₁.backstep + reserve
    linarith only [room, R₁.backstep_positive]
  have earlier (i : ι) : (P.reference.test i).geometry.commonStart + (span + step) +
      LeftSlack.margin Q (span + step) < (A.test i).workingAnchor - R₁.backstep := by
    rw [P.cut]
    linarith only [room, LeftSlack.margin_le_one (R := Q) (c := span + step)]
  obtain ⟨gate, common, ready⟩ := X.serves_before_workingCut_of_prepared (A := A) shape span0 step0 long short
    earlier P.floor (fun i e _ => P.rateAgreement i e) start slowStep ordinary ray initialCommon targetCommon
  refine ⟨gate, common, fun i past atPoint => ?_⟩
  obtain ⟨leads, before, atTarget⟩ := ready i past atPoint
  obtain ⟨marks, all⟩ := read i atTarget step backStep leads
  refine ⟨?_, fun e => ?_⟩
  · intro sign
    simpa only [freePathInput, P.freeLog i] using marks sign
  · obtain ⟨r, value, seam⟩ := all before e
    have logs (j : Fin m) : (P.reference.test i).path.referenceLog j (X.point i).re =
        (A.test i).path.referenceLog j (X.point i).re := P.rateAgreement i (.logarithm j) past
    rw [← P.freeLog i]
    simp only [← logs]
    exact ⟨r, value, fun h => seam (fringe i h)⟩

#print axioms PreparedBeforeData.jointBandReadsAtTrial

end Hilbert16.CleanRoom
