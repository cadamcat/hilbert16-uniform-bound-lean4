import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.LeftSlackControl
import Hilbert16.CleanRoom.Calculus.LeftSlackFree
import Hilbert16.CleanRoom.Calculus.LeftSlackOneFamily
import Hilbert16.CleanRoom.Calculus.LeftSlackSteps
import Hilbert16.CleanRoom.Calculus.PreparedPersistentRateThreshold
import Hilbert16.CleanRoom.Calculus.RecedingLag
import Hilbert16.CleanRoom.Calculus.Targets
/-! # A fixed lag behind points far out at every rate and gap level

On a family whose consecutive gaps are at least one after its common starts, for a signature with the block shape, a
common far threshold is read a whole number of steps before the columns which lie that many steps past the working
anchors. With steps of length at most one, every length `L` is reached by one lag between `L` and `max L 0 + 1`, the
same for every common far threshold: each is ready at a column moved back by the lag, and from there on, where one more
common far threshold is ready. Along points far out at every rate and gap level this holds eventually, at one fixed lag.
Source: `02-flags.tex:305–336`; `03-separation.tex:1335–1392`; `04-calculus.tex:34–77,223–241,663–713`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

/-- One lag between `L` and `max L 0 + 1`, fixed before the thresholds: every common far threshold is read at a column
moved back by the lag, where one more common far threshold is ready, once the column lies the lag past the working
anchor. Source: `02-flags.tex:305–336`; `04-calculus.tex:34–77,223–241`. -/
theorem exists_fixedLag {S : FlagSequence F} (sat : Saturated S) (A : ControlledPacketTests F b R ι)
    (floor : ∀ i u, (A.test i).geometry.commonStart < u → (LeftSlack.consecutiveFloor m).Ready (A.test i).path u)
    (L : ℝ) :
    ∃ lag : ℝ, L ≤ lag ∧ lag ≤ max L 0 + 1 ∧ 0 ≤ lag ∧ ∀ H : RateThreshold m, CommonFar A H →
      ∃ H' : RateThreshold m, CommonFar A H' ∧ ∀ i u, (A.test i).workingAnchor + lag ≤ u →
        H'.Ready (A.test i).path u → H.Ready (A.test i).path (u - lag) := by
  classical
  have shape : LeftSlack.BlockShape F := LeftSlack.blockShape_of_saturated sat
  set c : ℝ := min 1 (R.backstep / 2)
  have c0 : 0 < c := lt_min one_pos (half_pos R.backstep_positive)
  have short : c < R.backstep := (min_le_right _ _).trans_lt (half_lt_self R.backstep_positive)
  have c1 : c ≤ 1 := min_le_left _ _
  have gaps := LeftSlack.back_consecutive (A := A) shape c0.le short floor
  -- the least whole number of steps of length `c` reaching `max L 0`
  set N : ℕ := ⌈max L 0 / c⌉₊ with hN
  have hN₁ : max L 0 ≤ N * c := by
    have h := Nat.le_ceil (max L 0 / c)
    rw [← hN] at h
    rwa [div_le_iff₀ c0] at h
  have hN₂ : (N : ℝ) * c ≤ max L 0 + 1 := by
    have h : (N : ℝ) < max L 0 / c + 1 := by
      rw [hN]
      exact Nat.ceil_lt_add_one (div_nonneg (le_max_right L 0) c0.le)
    have h' : (N : ℝ) * c < (max L 0 / c + 1) * c := mul_lt_mul_of_pos_right h c0
    rw [add_mul, div_mul_cancel₀ _ c0.ne', one_mul] at h'
    linarith
  refine ⟨N * c, (le_max_left L 0).trans hN₁, hN₂, mul_nonneg (Nat.cast_nonneg N) c0.le, fun H common => ?_⟩
  exact LeftSlack.far_ready_before_steps c0.le short gaps H common N

/-- At the same fixed lag every common far threshold is ready from the moved column on, where one more common far
threshold is ready at the column. Source: `02-flags.tex:305–336`; `04-calculus.tex:46–77,223–241`. -/
theorem exists_fixedLag_forward {S : FlagSequence F} (sat : Saturated S) (A : ControlledPacketTests F b R ι)
    (floor : ∀ i u, (A.test i).geometry.commonStart < u → (LeftSlack.consecutiveFloor m).Ready (A.test i).path u)
    (L : ℝ) :
    ∃ lag : ℝ, L ≤ lag ∧ lag ≤ max L 0 + 1 ∧ 0 ≤ lag ∧ ∀ H : RateThreshold m, CommonFar A H →
      ∃ H' : RateThreshold m, CommonFar A H' ∧ ∀ i u, (A.test i).workingAnchor + lag ≤ u →
        H'.Ready (A.test i).path u → ∀ t, u - lag ≤ t → H.Ready (A.test i).path t := by
  obtain ⟨lag, hL, hU, h0, back⟩ := exists_fixedLag sat A floor L
  refine ⟨lag, hL, hU, h0, fun H common => ?_⟩
  obtain ⟨K, commonK, column⟩ := common.first_persistent_column
  obtain ⟨H', commonH', backK⟩ := back K commonK
  refine ⟨H', commonH', fun i u late ready t past => ?_⟩
  obtain ⟨s, -, -, least, after⟩ := column i
  have readyK := backK i u late ready
  have cutLe : (A.test i).workingAnchor - R.backstep ≤ u - lag := by
    linarith [R.backstep_positive]
  exact (after t ((least _ cutLe readyK).trans past)).2

/-- Along points far out at every rate and gap level and the fixed lag past the working anchors, every common far
threshold is eventually ready from the points moved back by the lag on.
Source: `02-flags.tex:305–336`; `03-separation.tex:1335–1392`; `04-calculus.tex:34–77,223–241,663–713`. -/
theorem fixedLag_eventually {A : ControlledPacketTests F b R ι} {lag : ℝ}
    (back : ∀ H : RateThreshold m, CommonFar A H →
      ∃ H' : RateThreshold m, CommonFar A H' ∧ ∀ i u, (A.test i).workingAnchor + lag ≤ u →
        H'.Ready (A.test i).path u → ∀ t, u - lag ≤ t → H.Ready (A.test i).path t)
    (i : ℕ → ι) (z : ℕ → ℂ)
    (far : ∀ H' : RateThreshold m, (∀ e ∈ H'.comparisons, RateGapExpression e.1) →
      ∀ᶠ q in atTop, H'.Ready (A.test (i q)).path (z q).re)
    {H : RateThreshold m} (common : CommonFar A H) :
    ∀ᶠ q in atTop, (A.test (i q)).workingAnchor + lag ≤ (z q).re →
      ∀ t, (z q).re - lag ≤ t → H.Ready (A.test (i q)).path t := by
  obtain ⟨H', commonH', backH⟩ := back H common
  filter_upwards [far H' commonH'] with q ready late
  exact backH (i q) (z q).re late ready

end Hilbert16.CleanRoom
