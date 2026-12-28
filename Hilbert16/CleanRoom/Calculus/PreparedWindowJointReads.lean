import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.ExplicitFreePath
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.LeftSlackControl
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PreparedReferenceData
import Hilbert16.CleanRoom.Calculus.SheetReads
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialBandReads
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WindowBandReads
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowPreparedTrialServing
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
  {ι κ : Type} {A : ControlledPacketTests F b₁ R₁ ι} {reserve : ℝ} {nonnegative : 0 ≤ reserve}
  {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order jets : ℕ}
  {near box : Set (ComplexSpace n)} {power lead side back : ℝ} {join : Fin m → ℝ}

/-- Read all the equations and the first-band real mark at the ready targets
of one trial family. The reference supplies the service columns before the
targets, and the original family supplies their marks and real logarithms. -/
theorem PreparedReferenceData.jointBandReadsAtWindowTrial (P : PreparedReferenceData A reserve nonnegative) (index : κ → ι)
    (reads : JointWindowBandReadsIn C mark order power K R side back join jets box lead) (shape : LeftSlack.BlockShape F)
    (weight : side ≤ R₁.minimumSideWeight) (joins : ∀ j, R₁.maximumJoinEpsilon j ≤ join j)
    (jet : jets ≤ R₁.jetOrder) (taylor : jets ≤ R₁.taylorOrder) (shorter : R₁.backstep + reserve < R.backstep)
    (angular : (P.reference.reindex index).InAngularRooms) {inner : ℝ} (less : inner < power)
    (powers : ∀ i, (P.reference.test (index i)).geometry.sidePower ≤ inner)
    (X : WindowFrameTrials C near order (P.reference.reindex index)) (fit : X.box ⊆ box)
    {span step : ℝ} (step0 : 0 ≤ step) (backStep : back ≤ step) (long : lead < span) (span0 : 0 ≤ span)
    (room : span + step + 1 < reserve) (start : ∀ i, X.start i = (X.point i).re - span)
    (slowStep : X.tests.SlowAbout (fun i => (P.reference.test (index i)).path.anchor) (fun i => X.start i - step))
    (ordinary : ∀ i t, X.start i - step < t → X.tests.reference i t ∈ C.ordinaryDomain)
    (ray : ∀ i, FreeRay C (P.reference.test (index i)).path (X.start i - step))
    (usable : ∀ i, X.point i ∈ usablePacketBand (A.test (index i)) (X.sign i) (X.band i))
    (terminal : ∀ i, (X.band i).val + 1 = m →
      ((A.test (index i)).geometry.room (X.sign i) (X.band i)).good (X.point i).re -
          ((A.test (index i)).geometry.room (X.sign i) (X.band i)).collarWidth (X.point i).re < signedHeight (X.sign i) (X.point i) →
      ((P.reference.test (index i)).geometry.room (X.sign i) (X.band i)).good (X.point i).re -
          ((P.reference.test (index i)).geometry.room (X.sign i) (X.band i)).collarWidth (X.point i).re < signedHeight (X.sign i) (X.point i)) :
    ∃ M p : ℝ, 0 < M ∧ 0 < p ∧ ∀ w ε : ℝ, 0 < ε → ∃ gate : RateThreshold m, CommonFar (A.reindex index) gate ∧
      ∀ i, (A.test (index i)).workingAnchor - R₁.backstep ≤ (X.point i).re → gate.Ready (A.test (index i)).path (X.point i).re →
        (∀ sign, mark (A.test (index i)).path.freeLog sign C.firstBand =
          C.realLift (freePathInput (A.test (index i)).path (X.tests.reference i) (X.point i).re)) ∧
        ∀ e, ∃ r : RepresentativeAt ((K e).raw (X.sign i) ⟨(X.band i).castSucc, 0⟩)
            (mark (A.test (index i)).path.freeLog (X.sign i) (X.band i)) (X.input i),
          BandRead (K e) R M w ε (fun l => (A.test (index i)).path.referenceLog (F.freeNode l) (X.point i).re) r ∧
          (((A.test (index i)).geometry.room (X.sign i) (X.band i)).good (X.point i).re -
              ((A.test (index i)).geometry.room (X.sign i) (X.band i)).collarWidth (X.point i).re < signedHeight (X.sign i) (X.point i) →
            BandSeam (K e) R (ε * Real.exp (-w * (A.test (index i)).path.referenceLog (X.band i) (X.point i).re))
              (mark (A.test (index i)).path.freeLog) r ∧ OwnSeam C (K e) R M p (mark (A.test (index i)).path.freeLog) r) := by
  let Q := R₁.withBackstep (R₁.backstep + reserve) (le_add_of_nonneg_right nonnegative)
  have explicit (i : κ) : ExplicitPath (P.reference.test (index i)).path ((P.reference.test (index i)).workingAnchor - Q.backstep) := by
    rw [← (P.reference.test (index i)).geometry_backstep, P.cut (index i)]
    exact P.explicit (index i)
  obtain ⟨initial, M, p, initialCommon, M0, p0, read⟩ :=
    reads (P.reference.reindex index) weight joins jet taylor shorter angular (fun i => (explicit i).tuned) explicit
      inner less powers X fit
  refine ⟨M, p, M0, p0, fun w ε ε0 => ?_⟩
  obtain ⟨target, targetCommon, read⟩ := read w ε ε0
  have short : span + step < Q.backstep := by
    change span + step < R₁.backstep + reserve
    linarith only [room, R₁.backstep_positive]
  have earlier (i : κ) : (P.reference.test (index i)).geometry.commonStart + (span + step) +
      LeftSlack.margin Q (span + step) < (A.test (index i)).workingAnchor - R₁.backstep := by
    rw [P.cut (index i)]
    linarith only [room, LeftSlack.margin_le_one (R := Q) (c := span + step)]
  obtain ⟨gate, common, ready⟩ := X.serves_before_workingCut_of_explicit (A := A.reindex index) shape span0 step0 long short
    earlier explicit (fun i e _ => P.rateAgreement (index i) e) start slowStep ordinary ray initialCommon targetCommon
  refine ⟨gate, common, fun i past atPoint => ?_⟩
  obtain ⟨leads, before, atTarget⟩ := ready i past atPoint
  obtain ⟨marks, all⟩ := read i atTarget step backStep leads
  refine ⟨?_, fun e => ?_⟩
  · intro sign
    have markAt := marks sign
    change mark (P.reference.test (index i)).path.freeLog sign C.firstBand =
      C.realLift (freePathInput (P.reference.test (index i)).path (X.tests.reference i) (X.point i).re) at markAt
    simpa only [freePathInput, P.freeLog (index i)] using markAt
  · obtain ⟨r, value, seam⟩ := all before e
    have logs (j : Fin m) : (P.reference.test (index i)).path.referenceLog j (X.point i).re =
        (A.test (index i)).path.referenceLog j (X.point i).re := P.rateAgreement (index i) (.logarithm j) past
    rw [← P.freeLog (index i)]
    simp only [← logs]
    refine ⟨r, value, fun h => seam ?_⟩
    let j := X.band i
    let z := X.point i
    let sign := X.sign i
    by_cases next : j.val + 1 < m
    · let G := (P.reference.test (index i)).geometry
      let l : Fin m := ⟨j.val + 1, next⟩
      have there := P.usable (index i) sign l
        (usablePacketBand_next (A.test (index i)) (usable i) h next)
      have past : G.commonStart < z.re := (G.common_start sign l).symm.trans_lt there.1.1
      have low : (G.room sign l).lower z.re < signedHeight sign z := there.1.2.1
      have previous : (⟨l.val - 1, by omega⟩ : Fin m) = j := Fin.ext (by simp [l])
      rw [G.entering_boundary sign l (Nat.zero_lt_succ j.val) z.re past, previous] at low
      exact low
    · have last : j.val + 1 = m := by have := j.isLt; omega
      exact terminal i last h

/-- The selected prepared family has the same explicit earlier reference. -/
theorem PreparedBeforeData.jointBandReadsAtWindowTrial (P : PreparedBeforeData A reserve nonnegative) (index : κ → ι)
    (reads : JointWindowBandReadsIn C mark order power K R side back join jets box lead) (shape : LeftSlack.BlockShape F)
    (weight : side ≤ R₁.minimumSideWeight) (joins : ∀ j, R₁.maximumJoinEpsilon j ≤ join j)
    (jet : jets ≤ R₁.jetOrder) (taylor : jets ≤ R₁.taylorOrder) (shorter : R₁.backstep + reserve < R.backstep)
    (angular : (P.reference.reindex index).InAngularRooms) {inner : ℝ} (less : inner < power)
    (powers : ∀ i, (P.reference.test (index i)).geometry.sidePower ≤ inner)
    (X : WindowFrameTrials C near order (P.reference.reindex index)) (fit : X.box ⊆ box)
    {span step : ℝ} (step0 : 0 ≤ step) (backStep : back ≤ step) (long : lead < span) (span0 : 0 ≤ span)
    (room : span + step + 1 < reserve) (start : ∀ i, X.start i = (X.point i).re - span)
    (slowStep : X.tests.SlowAbout (fun i => (P.reference.test (index i)).path.anchor) (fun i => X.start i - step))
    (ordinary : ∀ i t, X.start i - step < t → X.tests.reference i t ∈ C.ordinaryDomain)
    (ray : ∀ i, FreeRay C (P.reference.test (index i)).path (X.start i - step))
    (usable : ∀ i, X.point i ∈ usablePacketBand (A.test (index i)) (X.sign i) (X.band i))
    (terminal : ∀ i, (X.band i).val + 1 = m →
      ((A.test (index i)).geometry.room (X.sign i) (X.band i)).good (X.point i).re -
          ((A.test (index i)).geometry.room (X.sign i) (X.band i)).collarWidth (X.point i).re < signedHeight (X.sign i) (X.point i) →
      ((P.reference.test (index i)).geometry.room (X.sign i) (X.band i)).good (X.point i).re -
          ((P.reference.test (index i)).geometry.room (X.sign i) (X.band i)).collarWidth (X.point i).re < signedHeight (X.sign i) (X.point i)) :
    ∃ M p : ℝ, 0 < M ∧ 0 < p ∧ ∀ w ε : ℝ, 0 < ε → ∃ gate : RateThreshold m, CommonFar (A.reindex index) gate ∧
      ∀ i, (A.test (index i)).workingAnchor - R₁.backstep ≤ (X.point i).re → gate.Ready (A.test (index i)).path (X.point i).re →
        (∀ sign, mark (A.test (index i)).path.freeLog sign C.firstBand =
          C.realLift (freePathInput (A.test (index i)).path (X.tests.reference i) (X.point i).re)) ∧
        ∀ e, ∃ r : RepresentativeAt ((K e).raw (X.sign i) ⟨(X.band i).castSucc, 0⟩)
            (mark (A.test (index i)).path.freeLog (X.sign i) (X.band i)) (X.input i),
          BandRead (K e) R M w ε (fun l => (A.test (index i)).path.referenceLog (F.freeNode l) (X.point i).re) r ∧
          (((A.test (index i)).geometry.room (X.sign i) (X.band i)).good (X.point i).re -
              ((A.test (index i)).geometry.room (X.sign i) (X.band i)).collarWidth (X.point i).re < signedHeight (X.sign i) (X.point i) →
            BandSeam (K e) R (ε * Real.exp (-w * (A.test (index i)).path.referenceLog (X.band i) (X.point i).re))
              (mark (A.test (index i)).path.freeLog) r ∧ OwnSeam C (K e) R M p (mark (A.test (index i)).path.freeLog) r) :=
  P.toPreparedReferenceData.jointBandReadsAtWindowTrial index reads shape weight joins jet taylor shorter angular less powers
    X fit step0 backStep long span0 room start slowStep ordinary ray usable terminal

#print axioms PreparedReferenceData.jointBandReadsAtWindowTrial
#print axioms PreparedBeforeData.jointBandReadsAtWindowTrial

end Hilbert16.CleanRoom
