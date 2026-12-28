import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FixedLag
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.LeftSlackControl
import Hilbert16.CleanRoom.Calculus.LeftSlackFree
import Hilbert16.CleanRoom.Calculus.LeftSlackOneFamily
import Hilbert16.CleanRoom.Calculus.LeftSlackSteps
import Hilbert16.CleanRoom.Calculus.PreparedPersistentRateThreshold
import Hilbert16.CleanRoom.Calculus.Targets
/-! # A common ready lag measured after the physical cut -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

/-- The gap comparisons pay one fixed lag after the physical cut. At
sufficiently far points the same lag is used for every finite threshold,
and readiness persists after the moved column.
Source: `02-flags.tex:305–336`; `04-calculus.tex:46–77,223–241,663–713`. -/
theorem exists_fixedLag_forward_atCut {S : FlagSequence F} (sat : Saturated S) (A : ControlledPacketTests F b R ι)
    (floor : ∀ i u, (A.test i).geometry.commonStart < u → (LeftSlack.consecutiveFloor m).Ready (A.test i).path u)
    (L : ℝ) :
    ∃ lag : ℝ, L ≤ lag ∧ lag ≤ max L 0 + 1 ∧ 0 ≤ lag ∧ ∀ H : RateThreshold m, CommonFar A H →
      ∃ H' : RateThreshold m, CommonFar A H' ∧ ∀ i u, (A.test i).workingAnchor - R.backstep + lag + 1 < u →
        H'.Ready (A.test i).path u → ∀ t, u - lag ≤ t → H.Ready (A.test i).path t := by
  let c := min 1 (R.backstep / 2)
  have c0 : 0 < c := lt_min one_pos (half_pos R.backstep_positive)
  have short : c < R.backstep := (min_le_right _ _).trans_lt (half_lt_self R.backstep_positive)
  let N := ⌈max L 0 / c⌉₊
  have low : max L 0 ≤ N * c := (div_le_iff₀ c0).mp (Nat.le_ceil _)
  have high : (N : ℝ) * c < max L 0 + c := by
    have hl := Nat.ceil_lt_add_one (div_nonneg (le_max_right L 0) c0.le)
    simpa only [add_mul, div_mul_cancel₀ _ c0.ne', one_mul] using mul_lt_mul_of_pos_right hl c0
  let gaps := LeftSlack.back_consecutive (A := A) (LeftSlack.blockShape_of_saturated sat) c0.le short floor
  refine ⟨N * c, (le_max_left _ _).trans low, high.le.trans (add_le_add_right (min_le_left _ _) _),
    mul_nonneg (Nat.cast_nonneg _) c0.le, fun H common => ?_⟩
  obtain ⟨K, commonK, column⟩ := common.first_persistent_column
  obtain ⟨H', commonH', ready⟩ := LeftSlack.far_ready_before_steps_cut c0.le short gaps K commonK N
  refine ⟨H', commonH', fun i u late h t past => ?_⟩
  have readyK := ready i u (by rwa [(A.test i).geometry_backstep]) h
  obtain ⟨s, _, _, least, onward⟩ := column i
  have cut : (A.test i).workingAnchor - R.backstep ≤ u - N * c := by linarith
  exact (onward t ((least _ cut readyK).trans past)).2

#print axioms exists_fixedLag_forward_atCut

end Hilbert16.CleanRoom
