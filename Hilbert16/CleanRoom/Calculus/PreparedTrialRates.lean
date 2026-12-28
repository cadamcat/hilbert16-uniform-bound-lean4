import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.LeftSlackControl
import Hilbert16.CleanRoom.Calculus.LeftSlackOneFamily
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.Targets
/-! # Rate readiness on an earlier prepared interval
Source: `02-flags.tex:288–322,502–508`; `04-calculus.tex:34–77,223–241`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint

variable {m n n₁ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₁ : Space n₁}
  {R : PacketRequest m n k b} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}

/-- A selected family prepared with an earlier cut pays readiness of its
numerical comparisons a fixed interval before every ready reading column. The
comparison gate is evaluated on the original family, including at its cut. -/
private theorem ready_before_workingCut_using (A : ControlledPacketTests F b R ι)
    (B : ControlledPacketTests F b₁ R₁ ι) {step : ℝ}
    (nonneg : 0 ≤ step) (short : step < R₁.backstep)
    (room : ∀ i, (B.test i).geometry.commonStart + step + LeftSlack.margin R₁ step <
      (A.test i).workingAnchor - R.backstep)
    (gaps : ∀ (j : Fin m) (hj : j.val + 1 < m),
      LeftSlack.LeftControlled B step (LeftSlack.gapOf j ⟨j.val + 1, hj⟩))
    (same : ∀ i (e : RateExpression m), RateGapExpression e →
      EqOn (e.eval (B.test i).path) (e.eval (A.test i).path) (Ici ((A.test i).workingAnchor - R.backstep)))
    (far : RateThreshold m) (common : CommonFar B far) :
    ∃ gate : RateThreshold m, CommonFar A gate ∧ ∀ i t,
      (A.test i).workingAnchor - R.backstep ≤ t → gate.Ready (A.test i).path t →
      far.Ready (B.test i).path (t - step) := by
  obtain ⟨gate, commonGate, ready⟩ :=
    LeftSlack.far_ready_before_cut short gaps far common
  refine ⟨gate, commonGate, fun i t cut gateReady => ready i t ?_ ?_⟩
  · simpa only [LeftSlack.Past, max_eq_left nonneg] using (room i).trans_le cut
  · intro e he
    rw [same i e.1 (commonGate e he) cut]
    exact gateReady e he

theorem ready_before_workingCut_of_prepared (A : ControlledPacketTests F b R ι)
    (B : ControlledPacketTests F b₁ R₁ ι) (shape : LeftSlack.BlockShape F) {step : ℝ}
    (nonneg : 0 ≤ step) (short : step < R₁.backstep)
    (room : ∀ i, (B.test i).geometry.commonStart + step + LeftSlack.margin R₁ step <
      (A.test i).workingAnchor - R.backstep)
    (floor : FloorAfterStarts B)
    (same : ∀ i (e : RateExpression m), RateGapExpression e →
      EqOn (e.eval (B.test i).path) (e.eval (A.test i).path) (Ici ((A.test i).workingAnchor - R.backstep)))
    (far : RateThreshold m) (common : CommonFar B far) :
    ∃ gate : RateThreshold m, CommonFar A gate ∧ ∀ i t,
      (A.test i).workingAnchor - R.backstep ≤ t → gate.Ready (A.test i).path t →
      far.Ready (B.test i).path (t - step)
  := ready_before_workingCut_using A B nonneg short room (LeftSlack.back_consecutive shape nonneg short floor) same far common

/-- The selected earlier reference pays the numerical readiness at the
reading window using its explicit tuning. -/
theorem ready_before_workingCut_of_explicit (A : ControlledPacketTests F b R ι)
    (B : ControlledPacketTests F b₁ R₁ ι) (shape : LeftSlack.BlockShape F) {step : ℝ}
    (nonneg : 0 ≤ step) (short : step < R₁.backstep)
    (room : ∀ i, (B.test i).geometry.commonStart + step + LeftSlack.margin R₁ step <
      (A.test i).workingAnchor - R.backstep)
    (explicit : ∀ i, ExplicitRulesTo (B.test i).path ((B.test i).workingAnchor - R₁.backstep))
    (same : ∀ i (e : RateExpression m), RateGapExpression e →
      EqOn (e.eval (B.test i).path) (e.eval (A.test i).path) (Ici ((A.test i).workingAnchor - R.backstep)))
    (far : RateThreshold m) (common : CommonFar B far) :
    ∃ gate : RateThreshold m, CommonFar A gate ∧ ∀ i t,
      (A.test i).workingAnchor - R.backstep ≤ t → gate.Ready (A.test i).path t →
      far.Ready (B.test i).path (t - step)
  := ready_before_workingCut_using A B nonneg short room
    (LeftSlack.back_consecutive_of_explicit shape nonneg short explicit) same far common

#print axioms ready_before_workingCut_of_prepared
#print axioms ready_before_workingCut_of_explicit

end Hilbert16.CleanRoom
