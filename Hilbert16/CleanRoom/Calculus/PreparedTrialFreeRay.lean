import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FarRay
import Hilbert16.CleanRoom.Calculus.FarRegion
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.LeftSlackControl
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PreparedTrialRates
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The real free ray of an earlier prepared trial
Source: `02-flags.tex:288–322,502–508`; `04-calculus.tex:34–77,795–812`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n n₁ n₂ k : ℕ} {F : FlagSignature m k} {b : Space n}
  {b₁ : Space n₁} {b₂ : Space n₂} {R₁ : PacketRequest m n₁ k b₁}
  {R₂ : PacketRequest m n₂ k b₂} {ι : Type}

/-- The selected earlier family's free paths give a real free ray from a
fixed time before a column of the reading family, also at its working cut. -/
private theorem freeRay_before_workingCut_using (D : PacketCore Tag F n b)
    (A : ControlledPacketTests F b₁ R₁ ι) (B : ControlledPacketTests F b₂ R₂ ι)
    {S : FlagSequence F} (sat : Saturated S)
    {step level : ℝ} (nonneg : 0 ≤ step) (level0 : 0 ≤ level) (short : step < R₂.backstep)
    (region : farFree F level ⊆ D.freeDomain)
    (room : ∀ i, (B.test i).geometry.commonStart + step + LeftSlack.margin R₂ step <
      (A.test i).workingAnchor - R₁.backstep)
    (readyBefore : ∀ threshold : RateThreshold m, CommonFar B threshold →
      ∃ gate : RateThreshold m, CommonFar A gate ∧ ∀ i t,
        (A.test i).workingAnchor - R₁.backstep ≤ t → gate.Ready (A.test i).path t →
        threshold.Ready (B.test i).path (t - step))
    (tuned : ∀ i, TunedFreeRules (B.test i).path)
    (free : ∀ i, (B.test i).path.freeLog = (A.test i).path.freeLog) :
    ∃ gate : RateThreshold m, CommonFar A gate ∧ ∀ i t,
      (A.test i).workingAnchor - R₁.backstep ≤ t → gate.Ready (A.test i).path t →
      FreeRay D (A.test i).path (t - step) := by
  obtain ⟨far, common, rays⟩ := controlledFamily_farRay sat B tuned level0
  obtain ⟨gate, commonGate, ready⟩ :=
    readyBefore far common
  refine ⟨gate, commonGate, fun i t cut gateReady => ?_⟩
  have past : LeftSlack.Past B step i t := by
    simpa only [LeftSlack.Past, max_eq_left nonneg] using (room i).trans_le cut
  have earlier : (B.test i).workingAnchor - R₂.backstep < t - step := by
    rw [← (B.test i).geometry_backstep]
    exact past.sub short
  obtain ⟨lower, _, before, ray⟩ := rays i _ earlier (ready i t cut gateReady)
  intro s late
  change pathFreePoint (A.test i).path s ∈ D.freeDomain
  have equal : pathFreePoint (B.test i).path s = pathFreePoint (A.test i).path s := by
    unfold pathFreePoint
    rw [free i]
  rw [← equal]
  exact region (ray s (before.trans late))

theorem freeRay_before_workingCut_of_prepared (D : PacketCore Tag F n b)
    (A : ControlledPacketTests F b₁ R₁ ι) (B : ControlledPacketTests F b₂ R₂ ι)
    {S : FlagSequence F} (sat : Saturated S) (shape : LeftSlack.BlockShape F)
    {step level : ℝ} (nonneg : 0 ≤ step) (level0 : 0 ≤ level) (short : step < R₂.backstep)
    (region : farFree F level ⊆ D.freeDomain)
    (room : ∀ i, (B.test i).geometry.commonStart + step + LeftSlack.margin R₂ step <
      (A.test i).workingAnchor - R₁.backstep)
    (floor : FloorAfterStarts B) (tuned : ∀ i, TunedFreeRules (B.test i).path)
    (free : ∀ i, (B.test i).path.freeLog = (A.test i).path.freeLog)
    (same : ∀ i (e : RateExpression m), RateGapExpression e →
      EqOn (e.eval (B.test i).path) (e.eval (A.test i).path) (Ici ((A.test i).workingAnchor - R₁.backstep))) :
    ∃ gate : RateThreshold m, CommonFar A gate ∧ ∀ i t,
      (A.test i).workingAnchor - R₁.backstep ≤ t → gate.Ready (A.test i).path t →
      FreeRay D (A.test i).path (t - step)
  := freeRay_before_workingCut_using D A B sat nonneg level0 short region room
    (ready_before_workingCut_of_prepared A B shape nonneg short room floor same) tuned free

/-- The selected explicit family's free rays begin before its reading
columns, at the same fixed lead. -/
theorem freeRay_before_workingCut_of_explicit (D : PacketCore Tag F n b)
    (A : ControlledPacketTests F b₁ R₁ ι) (B : ControlledPacketTests F b₂ R₂ ι)
    {S : FlagSequence F} (sat : Saturated S) (shape : LeftSlack.BlockShape F)
    {step level : ℝ} (nonneg : 0 ≤ step) (level0 : 0 ≤ level) (short : step < R₂.backstep)
    (region : farFree F level ⊆ D.freeDomain)
    (room : ∀ i, (B.test i).geometry.commonStart + step + LeftSlack.margin R₂ step <
      (A.test i).workingAnchor - R₁.backstep)
    (explicit : ∀ i, ExplicitRulesTo (B.test i).path ((B.test i).workingAnchor - R₂.backstep))
    (free : ∀ i, (B.test i).path.freeLog = (A.test i).path.freeLog)
    (same : ∀ i (e : RateExpression m), RateGapExpression e →
      EqOn (e.eval (B.test i).path) (e.eval (A.test i).path) (Ici ((A.test i).workingAnchor - R₁.backstep))) :
    ∃ gate : RateThreshold m, CommonFar A gate ∧ ∀ i t,
      (A.test i).workingAnchor - R₁.backstep ≤ t → gate.Ready (A.test i).path t →
      FreeRay D (A.test i).path (t - step)
  := freeRay_before_workingCut_using D A B sat nonneg level0 short region room
    (ready_before_workingCut_of_explicit A B shape nonneg short room explicit same) (fun i => (explicit i).tuned) free

#print axioms freeRay_before_workingCut_of_prepared
#print axioms freeRay_before_workingCut_of_explicit

end Hilbert16.CleanRoom
