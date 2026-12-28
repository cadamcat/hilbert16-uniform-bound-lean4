import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.LeftSlackControl
import Hilbert16.CleanRoom.Calculus.NearCutTrialLead
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PreparedTrialRates
import Hilbert16.CleanRoom.Calculus.ReadyRay
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # Serving trials on the earlier prepared paths
Source: `02-flags.tex:288–322,502–508`; `04-calculus.tex:40–77,223–241,795–855`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n n₁ n₂ k : ℕ} {F : FlagSignature m k} {b : Space n}
  {b₁ : Space n₁} {b₂ : Space n₂} {R₁ : PacketRequest m n₁ k b₁}
  {R₂ : PacketRequest m n₂ k b₂} {ι : Type} {C : PacketCore Tag F n b}
  {near : Set (ComplexSpace n)} {order : ℕ}

/-- After interpolation and the selection of the service's numerical
thresholds, one further gate on the original family supplies the point and
both earlier ready columns of each trial. -/
theorem FrameTrials.serves_before_workingCut_of_prepared
    {A : ControlledPacketTests F b₁ R₁ ι} {B : ControlledPacketTests F b₂ R₂ ι}
    (X : FrameTrials C near order B) (shape : LeftSlack.BlockShape F)
    {span step lead : ℝ} (span0 : 0 ≤ span) (step0 : 0 ≤ step)
    (long : lead < span) (short : span + step < R₂.backstep)
    (room : ∀ i, (B.test i).geometry.commonStart + (span + step) +
      LeftSlack.margin R₂ (span + step) < (A.test i).workingAnchor - R₁.backstep)
    (floor : FloorAfterStarts B)
    (same : ∀ i (e : RateExpression m), RateGapExpression e →
      EqOn (e.eval (B.test i).path) (e.eval (A.test i).path) (Ici ((A.test i).workingAnchor - R₁.backstep)))
    (start : ∀ i, X.start i = (X.point i).re - span)
    (slow : X.tests.SlowAfter (fun i => X.start i - step))
    (ordinary : ∀ i t, X.start i - step < t → X.tests.reference i t ∈ C.ordinaryDomain)
    (ray : ∀ i, FreeRay C (B.test i).path (X.start i - step))
    {atStart atPoint : RateThreshold m} (commonStart : CommonFar B atStart) (commonPoint : CommonFar B atPoint) :
    ∃ gate : RateThreshold m, CommonFar A gate ∧ ∀ i,
      (A.test i).workingAnchor - R₁.backstep ≤ (X.point i).re → gate.Ready (A.test i).path (X.point i).re →
      X.LeadsBy atStart step i ∧ X.start i + lead < (X.point i).re ∧ atPoint.Ready (B.test i).path (X.point i).re := by
  obtain ⟨far, common, readyRay⟩ := CommonFar.exists_readyRay B (commonStart.append commonPoint)
  have total0 : 0 ≤ span + step := add_nonneg span0 step0
  obtain ⟨gate, commonGate, ready⟩ :=
    ready_before_workingCut_of_prepared A B shape total0 short room floor same far common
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

#print axioms FrameTrials.serves_before_workingCut_of_prepared

end Hilbert16.CleanRoom
