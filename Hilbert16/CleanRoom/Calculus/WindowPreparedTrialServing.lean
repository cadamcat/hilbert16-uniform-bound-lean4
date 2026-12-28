import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.LeftSlackControl
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PreparedTrialRates
import Hilbert16.CleanRoom.Calculus.ReadyRay
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # Service from the earlier prepared paths -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint

section TrialInterval

variable {Tag : Type} {m n n₁ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₁ : Space n₁}
  {C : PacketCore Tag F n b} {R : PacketRequest m n₁ k b₁} {ι : Type}
  {A : ControlledPacketTests F b₁ R ι} {near : Set (ComplexSpace n)} {order : ℕ}

/-- The strip and an earlier free ray give the product room on the interval
preceding the trial. Readiness is evaluated at both ends of that interval. -/
theorem WindowFrameTrials.leadsBy_of_freeRay (X : WindowFrameTrials C near order A)
    {far : RateThreshold m} {step : ℝ} {i : ι}
    (cut : (A.test i).workingAnchor - R.backstep < X.start i - step)
    (early : far.Ready (A.test i).path (X.start i - step))
    (start : far.Ready (A.test i).path (X.start i))
    (slow : X.tests.SlowAbout (fun a => (A.test a).path.anchor) (fun a => X.start a - step))
    (ordinary : ∀ t, X.start i - step < t → X.tests.reference i t ∈ C.ordinaryDomain)
    (ray : FreeRay C (A.test i).path (X.start i - step)) : X.LeadsBy far step i := by
  refine ⟨cut, early, start, slow, fun t past => (C.real_domain_product _).mpr ⟨?_, ?_⟩⟩
  · simpa only [freePathInput, Fin.append_left] using ordinary t past
  · simpa only [freePathInput, Fin.append_right] using ray t past

end TrialInterval

variable {Tag : Type} {m n n₁ n₂ k : ℕ} {F : FlagSignature m k} {b : Space n}
  {b₁ : Space n₁} {b₂ : Space n₂} {R₁ : PacketRequest m n₁ k b₁}
  {R₂ : PacketRequest m n₂ k b₂} {ι : Type} {C : PacketCore Tag F n b}
  {near : Set (ComplexSpace n)} {order : ℕ}

/-- After interpolation and the selection of the service's numerical
thresholds, one further gate on the original family supplies the point and
both earlier ready columns of each trial. -/
private theorem WindowFrameTrials.serves_before_workingCut_using
    {A : ControlledPacketTests F b₁ R₁ ι} {B : ControlledPacketTests F b₂ R₂ ι}
    (X : WindowFrameTrials C near order B)
    {span step lead : ℝ} (span0 : 0 ≤ span) (step0 : 0 ≤ step)
    (long : lead < span) (short : span + step < R₂.backstep)
    (room : ∀ i, (B.test i).geometry.commonStart + (span + step) +
      LeftSlack.margin R₂ (span + step) < (A.test i).workingAnchor - R₁.backstep)
    (back : ∀ far : RateThreshold m, CommonFar B far →
      ∃ gate : RateThreshold m, CommonFar A gate ∧ ∀ i t,
        (A.test i).workingAnchor - R₁.backstep ≤ t → gate.Ready (A.test i).path t →
        far.Ready (B.test i).path (t - (span + step)))
    (start : ∀ i, X.start i = (X.point i).re - span)
    (slow : X.tests.SlowAbout (fun i => (B.test i).path.anchor) (fun i => X.start i - step))
    (ordinary : ∀ i t, X.start i - step < t → X.tests.reference i t ∈ C.ordinaryDomain)
    (ray : ∀ i, FreeRay C (B.test i).path (X.start i - step))
    {atStart atPoint : RateThreshold m} (commonStart : CommonFar B atStart) (commonPoint : CommonFar B atPoint) :
    ∃ gate : RateThreshold m, CommonFar A gate ∧ ∀ i,
      (A.test i).workingAnchor - R₁.backstep ≤ (X.point i).re → gate.Ready (A.test i).path (X.point i).re →
      X.LeadsBy atStart step i ∧ X.start i + lead < (X.point i).re ∧ atPoint.Ready (B.test i).path (X.point i).re := by
  obtain ⟨far, common, readyRay⟩ := CommonFar.exists_readyRay B (commonStart.append commonPoint)
  have total0 : 0 ≤ span + step := add_nonneg span0 step0
  obtain ⟨gate, commonGate, ready⟩ :=
    back far common
  refine ⟨gate, commonGate, fun i cut gateReady => ?_⟩
  have shifted : X.start i - step = (X.point i).re - (span + step) := by rw [start, sub_sub]
  have past : LeftSlack.Past B (span + step) i (X.point i).re := by
    simpa only [LeftSlack.Past, max_eq_left total0] using (room i).trans_le cut
  have early : (B.test i).workingAnchor - R₂.backstep < X.start i - step := by
    rw [← (B.test i).geometry_backstep, shifted]
    exact past.sub short
  have readyEarly : far.Ready (B.test i).path (X.start i - step) := by
    rw [shifted]
    exact ready i _ cut gateReady
  have later := readyRay i _ early readyEarly
  have atEarly : atStart.Ready (B.test i).path (X.start i - step) := fun e he =>
    later _ le_rfl e (List.mem_append_left _ he)
  have atTrial : atStart.Ready (B.test i).path (X.start i) := fun e he =>
    later _ (sub_le_self _ step0) e (List.mem_append_left _ he)
  refine ⟨X.leadsBy_of_freeRay early atEarly atTrial slow (ordinary i) (ray i), ?_, fun e he => ?_⟩
  · rw [start]
    linarith
  · exact later _ (by rw [shifted]; exact sub_le_self _ total0) e (List.mem_append_right _ he)

/-- The earlier interval is read using its floor. -/
theorem WindowFrameTrials.serves_before_workingCut_of_prepared
    {A : ControlledPacketTests F b₁ R₁ ι} {B : ControlledPacketTests F b₂ R₂ ι}
    (X : WindowFrameTrials C near order B) (shape : LeftSlack.BlockShape F)
    {span step lead : ℝ} (span0 : 0 ≤ span) (step0 : 0 ≤ step)
    (long : lead < span) (short : span + step < R₂.backstep)
    (room : ∀ i, (B.test i).geometry.commonStart + (span + step) +
      LeftSlack.margin R₂ (span + step) < (A.test i).workingAnchor - R₁.backstep)
    (floor : FloorAfterStarts B)
    (same : ∀ i (e : RateExpression m), RateGapExpression e →
      EqOn (e.eval (B.test i).path) (e.eval (A.test i).path) (Ici ((A.test i).workingAnchor - R₁.backstep)))
    (start : ∀ i, X.start i = (X.point i).re - span)
    (slow : X.tests.SlowAbout (fun i => (B.test i).path.anchor) (fun i => X.start i - step))
    (ordinary : ∀ i t, X.start i - step < t → X.tests.reference i t ∈ C.ordinaryDomain)
    (ray : ∀ i, FreeRay C (B.test i).path (X.start i - step))
    {atStart atPoint : RateThreshold m} (commonStart : CommonFar B atStart) (commonPoint : CommonFar B atPoint) :
    ∃ gate : RateThreshold m, CommonFar A gate ∧ ∀ i,
      (A.test i).workingAnchor - R₁.backstep ≤ (X.point i).re → gate.Ready (A.test i).path (X.point i).re →
      X.LeadsBy atStart step i ∧ X.start i + lead < (X.point i).re ∧ atPoint.Ready (B.test i).path (X.point i).re :=
  X.serves_before_workingCut_using span0 step0 long short room
    (ready_before_workingCut_of_prepared A B shape (add_nonneg span0 step0) short room floor same)
    start slow ordinary ray commonStart commonPoint

/-- At the prepared trial, the earlier readiness may come from the
explicit tuning of the reference. -/
theorem WindowFrameTrials.serves_before_workingCut_of_explicit
    {A : ControlledPacketTests F b₁ R₁ ι} {B : ControlledPacketTests F b₂ R₂ ι}
    (X : WindowFrameTrials C near order B) (shape : LeftSlack.BlockShape F)
    {span step lead : ℝ} (span0 : 0 ≤ span) (step0 : 0 ≤ step)
    (long : lead < span) (short : span + step < R₂.backstep)
    (room : ∀ i, (B.test i).geometry.commonStart + (span + step) +
      LeftSlack.margin R₂ (span + step) < (A.test i).workingAnchor - R₁.backstep)
    (explicit : ∀ i, ExplicitRulesTo (B.test i).path ((B.test i).workingAnchor - R₂.backstep))
    (same : ∀ i (e : RateExpression m), RateGapExpression e →
      EqOn (e.eval (B.test i).path) (e.eval (A.test i).path) (Ici ((A.test i).workingAnchor - R₁.backstep)))
    (start : ∀ i, X.start i = (X.point i).re - span)
    (slow : X.tests.SlowAbout (fun i => (B.test i).path.anchor) (fun i => X.start i - step))
    (ordinary : ∀ i t, X.start i - step < t → X.tests.reference i t ∈ C.ordinaryDomain)
    (ray : ∀ i, FreeRay C (B.test i).path (X.start i - step))
    {atStart atPoint : RateThreshold m} (commonStart : CommonFar B atStart) (commonPoint : CommonFar B atPoint) :
    ∃ gate : RateThreshold m, CommonFar A gate ∧ ∀ i,
      (A.test i).workingAnchor - R₁.backstep ≤ (X.point i).re → gate.Ready (A.test i).path (X.point i).re →
      X.LeadsBy atStart step i ∧ X.start i + lead < (X.point i).re ∧ atPoint.Ready (B.test i).path (X.point i).re :=
  X.serves_before_workingCut_using span0 step0 long short room
    (ready_before_workingCut_of_explicit A B shape (add_nonneg span0 step0) short room explicit same)
    start slow ordinary ray commonStart commonPoint

#print axioms WindowFrameTrials.serves_before_workingCut_of_prepared
#print axioms WindowFrameTrials.serves_before_workingCut_of_explicit


end Hilbert16.CleanRoom
