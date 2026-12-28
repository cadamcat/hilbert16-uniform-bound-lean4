import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Tools.JointLawLoweredSideProfile
import Hilbert16.CleanRoom.Tools.JointLawLoweredSideThreshold
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideRooms
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideWidthPayments
import Hilbert16.CleanRoom.Tools.JointLawUniformNativeRoomDrift
/-! # The prescribed side profiles after one common delay -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.CleanRoom.Calculation

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b}

set_option maxHeartbeats 1500000 in
/-- The clock-free forward comparisons choose one later cut offset
for the entire original cohort. Both room inventories can contribute
to the common buffer order before the sides are chosen.
Source: 02-flags.tex:581–630,659–697; 03-separation.tex:43–54,91–112,142–147,1335–1354. -/
theorem loweredSides_after_common_delay (A : ControlledPacketTests F b R ℕ)
    (forward : A.UniformClockFreeThresholds) (comparisons : CommonFar A A.threshold)
    {w c K eps : ℝ} (raises : ∀ i, (A.test i).geometry.sideWeight ≤ w)
    (low : 2 ≤ K) (power : ∀ i, K ≤ (A.test i).geometry.sidePower)
    (constant : 512 ≤ c) (clearance : 96 * Real.exp 1 ≤ c)
    (positive : 0 < eps) (angles : ∀ i j, eps ≤ (A.test i).geometry.epsilon j)
    (minimumBuffer : ℕ) :
    ∃ p : ℕ, max (max A.bufferBound 6) minimumBuffer ≤ p ∧ ∃ delay : ℝ, 1 ≤ delay ∧ ∀ i,
      let cut := (A.test i).geometry.commonStart + delay
      Nonempty (PaidInwardSideFamily (A.test i).geometry cut w c K) ∧
      ∀ j u, cut ≤ u → 11 ≤ (A.test i).path.referenceLog j u ∧
        (A.test i).path.rate j u ≤ (A.test i).geometry.epsilon j * (1 + (A.test i).path.referenceLog j u) ^ p := by
  have wNonnegative : 0 ≤ w := (A.test 0).geometry.sideWeight_positive.le.trans (raises 0)
  have powerUpper : K ≤ 4 := (power 0).trans (A.test 0).geometry.sidePower_upper
  obtain ⟨ratio, ratioPositive, smallRatio, floor, sideCut, sideNames, side⟩ :=
    loweredSide_threshold A wNonnegative (by linarith : 0 < c) powerUpper positive angles
  obtain ⟨widthPower, enough, widthCut, widthNames, widths⟩ := inwardSide_width_threshold A positive angles
  let H : RateThreshold m := ⟨sideCut.comparisons ++ widthCut.comparisons⟩
  have names (e : RateExpression m × ℝ) (held : e ∈ H.comparisons) :
      ∃ t ∈ A.threshold.comparisons, e.1 = t.1 :=
    (List.mem_append.mp held).elim (sideNames e) (widthNames e)
  have clockFree : H.ClockFree := by
    intro e used
    obtain ⟨d, hd, same⟩ := names e used
    rw [same]
    exact (comparisons d hd).clockFree
  obtain ⟨wait, waitPositive, ready⟩ := forward.exists_common_delay H clockFree names
  let delay := max (wait + 1) (floor + A.anchorFloor + R.backstep + 1)
  have delayMargined : wait + 1 ≤ delay := le_max_left _ _
  have delayPositive : 1 ≤ delay := by linarith
  let p := max widthPower minimumBuffer
  refine ⟨p, max_le_max_right _ enough, delay, delayPositive, fun i => ?_⟩
  let T := A.test i
  let G := T.geometry
  let start := G.commonStart + delay - 1
  have startLater : G.commonStart ≤ start := by dsimp [start]; linarith
  have startFloor : floor ≤ start := by
    have lower := (A.anchor_floor i).trans T.working_anchor_after_tuning
    dsimp [start, G]
    rw [T.geometry_backstep]
    linarith only [lower, le_max_right (wait + 1) (floor + A.anchorFloor + R.backstep + 1)]
  have enoughTime (u : ℝ) (late : start < u) : T.workingAnchor - R.backstep + wait ≤ u := by
    dsimp [start, G] at late
    rw [T.geometry_backstep] at late
    linarith
  have controls sign j u (late : start < u) : LoweredSideControls G sign j w c K ratio u :=
    side i sign j u (startFloor.trans late.le) (((G.common_start sign j).trans_le startLater).trans_lt late)
      (fun e h => ready i u (enoughTime u late) e (List.mem_append_left _ h))
  have eqCut : start + 1 = G.commonStart + delay := by dsimp [start]; ring
  refine ⟨eqCut ▸ loweredSideProfile G startLater (raises i) low (power i) ratioPositive smallRatio constant clearance controls, ?_⟩
  intro j u after
  have since : start < u := (lt_add_one start).trans_le (eqCut.symm ▸ after)
  have late := ((G.common_start true j).trans_le startLater).trans_lt since
  have large := (controls true j u since).logarithm
  have actual := widths i true j u late (fun e h =>
    ready i u (enoughTime u since) e (List.mem_append_right _ h))
  refine ⟨by linarith [Real.exp_pos 6], actual.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [Real.exp_pos 6]) (le_max_left _ _))
    (G.epsilon_positive j).le

#print axioms loweredSides_after_common_delay

end Hilbert16.CleanRoom.JointGrowth
