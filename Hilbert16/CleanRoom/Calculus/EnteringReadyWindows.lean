import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.LeftSlackControl
import Hilbert16.CleanRoom.Calculus.LeftSlackOneFamily
import Hilbert16.CleanRoom.Calculus.LeftSlackSteps
import Hilbert16.CleanRoom.Calculus.LowerEndFromFloor
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.ReadyRay
import Hilbert16.CleanRoom.Calculus.Targets
/-! # Numerical readiness throughout entering windows

A common numerical threshold at the trial's complex column pays a
given numerical threshold throughout a bounded real window around it.
The reserve is measured from the trial's cut.
Source: `02-flags.tex:288–336,389–419`;
`03-separation.tex:149–172`; `04-calculus.tex:46–77,101–127`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

/-- Every column to the right of the lower end of the window pays the
requested threshold, given one stronger comparison at its centre. -/
private theorem controlledFamily_ready_entering_window_using (A : ControlledPacketTests F b R ι)
    (back : ∀ {step : ℝ}, 0 ≤ step → step < R.backstep →
      ∀ (j : Fin m) (hj : j.val + 1 < m), LeftSlack.LeftControlled A step (LeftSlack.gapOf j ⟨j.val + 1, hj⟩)) {span : ℝ} (span0 : 0 ≤ span)
    {H : RateThreshold m} (common : CommonFar A H) :
    ∃ gate : RateThreshold m, CommonFar A gate ∧
      ∀ i v, (A.test i).geometry.commonStart + span + 3 < v →
        gate.Ready (A.test i).path v → ∀ t, v - span ≤ t → H.Ready (A.test i).path t := by
  let c := min (R.backstep / 2) 1
  have c0 : 0 < c := lt_min (half_pos R.backstep_positive) one_pos
  have c1 : c ≤ 1 := min_le_right _ _
  have short : c < R.backstep := (min_le_left _ _).trans_lt (half_lt_self R.backstep_positive)
  let N := ⌈span / c⌉₊
  have lower : span ≤ (N : ℝ) * c := (div_le_iff₀ c0).mp (Nat.le_ceil _)
  have upper : (N : ℝ) * c < span + c := by
    have h := Nat.ceil_lt_add_one (div_nonneg span0 c0.le)
    have h' := mul_lt_mul_of_pos_right h c0
    rwa [add_mul, div_mul_cancel₀ _ c0.ne', one_mul] at h'
  obtain ⟨ray, commonRay, readyOn⟩ := common.exists_readyRay A
  obtain ⟨gate, commonGate, back⟩ := LeftSlack.far_ready_before_steps_cut c0.le short
    (back c0.le short) ray commonRay N
  refine ⟨gate, commonGate, fun i v past ready t ht => ?_⟩
  have early := back i v (by linarith) ready
  have cut : (A.test i).workingAnchor - R.backstep < v - (N : ℝ) * c := by
    rw [← (A.test i).geometry_backstep]
    linarith
  exact readyOn i _ cut early t (by linarith)

theorem controlledFamily_ready_entering_window (A : ControlledPacketTests F b R ι)
    (shape : LeftSlack.BlockShape F) (floor : FloorAfterStarts A) {span : ℝ} (span0 : 0 ≤ span)
    {H : RateThreshold m} (common : CommonFar A H) :
    ∃ gate : RateThreshold m, CommonFar A gate ∧
      ∀ i v, (A.test i).geometry.commonStart + span + 3 < v →
        gate.Ready (A.test i).path v → ∀ t, v - span ≤ t → H.Ready (A.test i).path t
  := controlledFamily_ready_entering_window_using A (fun h₀ h => LeftSlack.back_consecutive shape h₀ h floor) span0 common

/-- A ready column pays the earlier window using its explicit tuning. -/
theorem controlledFamily_ready_entering_window_of_explicit (A : ControlledPacketTests F b R ι)
    (shape : LeftSlack.BlockShape F)
    (explicit : ∀ i, ExplicitRulesTo (A.test i).path ((A.test i).workingAnchor - R.backstep))
    {span : ℝ} (span0 : 0 ≤ span)
    {H : RateThreshold m} (common : CommonFar A H) :
    ∃ gate : RateThreshold m, CommonFar A gate ∧
      ∀ i v, (A.test i).geometry.commonStart + span + 3 < v →
        gate.Ready (A.test i).path v → ∀ t, v - span ≤ t → H.Ready (A.test i).path t
  := controlledFamily_ready_entering_window_using A
    (fun h₀ h => LeftSlack.back_consecutive_of_explicit shape h₀ h explicit) span0 common

#print axioms controlledFamily_ready_entering_window
#print axioms controlledFamily_ready_entering_window_of_explicit

end Hilbert16.CleanRoom
