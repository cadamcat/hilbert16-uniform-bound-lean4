import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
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
import Hilbert16.CleanRoom.Calculus.PlainWindowBandReads
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLiteralReference
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowPreparedTrialServing
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # Plain analytic band estimates on literal reading tests -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {chart : PacketCore Tag F n b} {operands : Fin s → PacketCore Tag F n b}
  {O R : PacketRequest m n k b} {ι κ : Type}

/-- The explicit earlier reference pays one gate for the plain trial
reads. On the literal shorter tests the reads retain their marked input
and free reference logarithms at the prescribed accuracy.
Source: `04-calculus.tex:42–77,540–605,795–855`. -/
theorem plainReads_atAccuracy_of_literalWindowTrials
    (fam : ControlledPacketTests F b O ι) {reserve : ℝ} {nonnegative : 0 ≤ reserve}
    (P : AnalyticLiteralReference fam reserve nonnegative) (member : κ → ι)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) {order jets : ℕ}
    {power side back lead : ℝ} {join : Fin m → ℝ} {near room : Set (ComplexSpace n)}
    (law : PlainWindowBandReadsIn chart mark order power operands R side back join jets room lead)
    {accuracy : ℝ} (accuracy0 : 0 < accuracy) (shape : LeftSlack.BlockShape F)
    (sideFit : side ≤ O.minimumSideWeight) (joinFit : ∀ j, O.maximumJoinEpsilon j ≤ join j)
    (jetFit : jets ≤ O.jetOrder) (taylorFit : jets ≤ O.taylorOrder) (shorter : O.backstep + reserve < R.backstep)
    {inner : ℝ} (powerFit : inner < power) (powers : ∀ i, (fam.test i).geometry.sidePower ≤ inner)
    (X : WindowFrameTrials chart near order (P.reference.reindex member)) (box : X.box ⊆ room)
    {span step : ℝ} (span0 : 0 ≤ span) (step0 : 0 ≤ step) (backStep : back ≤ step) (long : lead < span)
    (enough : span + step + 1 < reserve) (start : ∀ a, X.start a = (X.point a).re - span)
    (slow : X.tests.SlowAbout (fun a => (P.reference.test (member a)).path.anchor) (fun a => X.start a - step))
    (ordinary : ∀ a t, X.start a - step < t → X.tests.reference a t ∈ chart.ordinaryDomain)
    (ray : ∀ a, FreeRay chart (P.reference.test (member a)).path (X.start a - step))
    (input : ∀ a, X.input a = (fam.test (member a)).input (X.point a)) :
    ∃ (M : ℝ) (far : RateThreshold m), 0 < M ∧ CommonFar (fam.reindex member) far ∧
      ∀ a, (fam.test (member a)).workingAnchor - O.backstep ≤ (X.point a).re →
        far.Ready (fam.test (member a)).path (X.point a).re →
        ∀ e, ∃ rep : RepresentativeAt ((operands e).raw (X.sign a) ⟨(X.band a).castSucc, 0⟩)
          (mark (fam.test (member a)).path.freeLog (X.sign a) (X.band a))
          ((fam.test (member a)).input (X.point a)),
          BandRead (operands e) R M 0 accuracy
            (fun l => (fam.test (member a)).path.referenceLog (F.freeNode l) (X.point a).re) rep := by
  let Q := O.withBackstep (O.backstep + reserve) (le_add_of_nonneg_right nonnegative)
  have explicit (a : κ) :
      ExplicitPath (P.reference.test (member a)).path ((P.reference.test (member a)).workingAnchor - Q.backstep) := by
    rw [← (P.reference.test (member a)).geometry_backstep, P.cut (member a)]
    exact P.explicit (member a)
  have angular : (P.reference.reindex member).InAngularRooms :=
    P.angular.elim fun p h => ⟨p, h.1, fun a => h.2 (member a)⟩
  have refPower (a : κ) : (P.reference.test (member a)).geometry.sidePower ≤ inner :=
    (P.sidePower (member a)).trans_le (powers (member a))
  obtain ⟨initial, M, initialCommon, M0, estimates⟩ :=
    law (P.reference.reindex member) sideFit joinFit jetFit taylorFit shorter angular
      (fun a => (explicit a).tuned) explicit inner powerFit refPower X box
  obtain ⟨target, targetCommon, read⟩ := estimates accuracy accuracy0
  have short : span + step < Q.backstep := by
    change span + step < O.backstep + reserve
    linarith only [enough, O.backstep_positive]
  have earlier (a : κ) : (P.reference.test (member a)).geometry.commonStart + (span + step) +
      LeftSlack.margin Q (span + step) < (fam.test (member a)).workingAnchor - O.backstep := by
    rw [P.cut (member a)]
    linarith only [enough, LeftSlack.margin_le_one (R := Q) (c := span + step)]
  obtain ⟨far, common, ready⟩ := X.serves_before_workingCut_of_explicit (A := fam.reindex member)
    shape span0 step0 long short earlier (fun a => (explicit a).rulesTo) (fun a e _ => P.rateAgreement (member a) e)
    start slow ordinary ray initialCommon targetCommon
  refine ⟨M, far, M0, common, fun a past readyAt e => ?_⟩
  obtain ⟨leads, before, atTarget⟩ := ready a past readyAt
  obtain ⟨rep, band⟩ := read a atTarget step backStep leads before e
  have logs (j : Fin m) : (P.reference.test (member a)).path.referenceLog j (X.point a).re =
      (fam.test (member a)).path.referenceLog j (X.point a).re :=
    P.rateAgreement (member a) (.logarithm j) past
  rw [← P.freeLog (member a), ← input a]
  simp only [← logs]
  exact ⟨rep, band⟩

#print axioms plainReads_atAccuracy_of_literalWindowTrials

end Hilbert16.CleanRoom.PositiveAnalytic
