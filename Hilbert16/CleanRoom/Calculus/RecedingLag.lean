import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.LeftSlackControl
import Hilbert16.CleanRoom.Calculus.LeftSlackFree
import Hilbert16.CleanRoom.Calculus.LeftSlackOneFamily
import Hilbert16.CleanRoom.Calculus.LeftSlackSteps
import Hilbert16.CleanRoom.Calculus.LowerEndFromFloor
import Hilbert16.CleanRoom.Calculus.Targets
/-! # A receding lag behind points far out at every rate and gap level

On a family whose consecutive gaps are at least one after its common starts, for a signature with the block shape, a
common far threshold is read a whole number of steps before the columns which lie that many steps past the working
anchors. Along a sequence of points receding from the cuts of their members and far out at every rate and gap level, a
diagonal choice of the number of steps gives a lag which tends to infinity, at most half the distance of the column from
the anchor of the member, with the working anchor before the column moved back by the lag, where a given common far
threshold is ready.
Source: `02-flags.tex:305–336`; `03-separation.tex:1335–1392`; `04-calculus.tex:34–77,223–241,663–713`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Hilbert16.Blueprint
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

/-- Along points receding from the cuts of their members and far out at every rate and gap level, a lag tending to
infinity, at most half the distance of the column from the anchor, with the working anchor at most the column moved back
by the lag, where a given common far threshold is ready, eventually.
Source: `02-flags.tex:305–336`; `03-separation.tex:1335–1392`; `04-calculus.tex:34–77,223–241,663–713`. -/
theorem exists_recedingLag {S : FlagSequence F} (sat : Saturated S) (A : ControlledPacketTests F b R ι)
    (floor : ∀ i u, (A.test i).geometry.commonStart < u → (LeftSlack.consecutiveFloor m).Ready (A.test i).path u)
    {H : RateThreshold m} (common : CommonFar A H) (i : ℕ → ι) (z : ℕ → ℂ)
    (recede : Tendsto (fun q => (z q).re - ((A.test (i q)).workingAnchor - R.backstep)) atTop atTop)
    (far : ∀ H' : RateThreshold m, (∀ e ∈ H'.comparisons, RateGapExpression e.1) →
      ∀ᶠ q in atTop, H'.Ready (A.test (i q)).path (z q).re) :
    ∃ lag : ℕ → ℝ, Tendsto lag atTop atTop ∧ (∀ q, 0 ≤ lag q) ∧ ∀ᶠ q in atTop,
      lag q ≤ ((z q).re - (A.test (i q)).path.anchor) / 2 ∧
      (A.test (i q)).workingAnchor ≤ (z q).re - lag q ∧ H.Ready (A.test (i q)).path ((z q).re - lag q) := by
  classical
  have shape : LeftSlack.BlockShape F := LeftSlack.blockShape_of_saturated sat
  set c : ℝ := R.backstep / 2 with hc
  have c0 : 0 < c := half_pos R.backstep_positive
  have short : c < R.backstep := half_lt_self R.backstep_positive
  have gaps := LeftSlack.back_consecutive (A := A) shape c0.le short floor
  choose Hs commonHs backHs using fun N : ℕ => LeftSlack.far_ready_before_steps c0.le short gaps H common N
  -- the events for a number of steps, eventually true along the points
  let event (N : ℕ) (q : ℕ) : Prop := (Hs N).Ready (A.test (i q)).path (z q).re ∧
    (A.test (i q)).workingAnchor + N * c ≤ (z q).re ∧ 2 * (N * c) ≤ (z q).re - (A.test (i q)).path.anchor
  have eventually (N : ℕ) : ∀ᶠ q in atTop, event N q := by
    have ready := far (Hs N) (commonHs N)
    have distance := recede.eventually (eventually_ge_atTop (2 * (N * c) + R.backstep))
    filter_upwards [ready, distance] with q hr hd
    have anchor := (A.test (i q)).working_anchor_after_tuning
    have Nc : 0 ≤ (N : ℝ) * c := mul_nonneg (Nat.cast_nonneg N) c0.le
    exact ⟨hr, by linarith, by linarith⟩
  choose qN hqN using fun N => eventually_atTop.mp (eventually N)
  -- one start beyond which the events of all numbers of steps up to a bound hold
  let r : ℕ → ℕ := fun N => (Finset.range (N + 1)).sup qN
  have rLe {N N' : ℕ} (h : N' ≤ N) : qN N' ≤ r N :=
    Finset.le_sup (f := qN) (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
  let steps : ℕ → ℕ := fun q => Nat.findGreatest (fun N => r N ≤ q) q
  have stepsSpec (q : ℕ) (late : r 0 ≤ q) : r (steps q) ≤ q :=
    Nat.findGreatest_spec (P := fun N => r N ≤ q) (Nat.zero_le q) late
  have stepsGrow : Tendsto steps atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun K => ⟨max K (r K), fun q hq => ?_⟩
    exact Nat.le_findGreatest ((le_max_left _ _).trans hq) ((le_max_right _ _).trans hq)
  refine ⟨fun q => (steps q : ℝ) * c, ?_, fun q => mul_nonneg (Nat.cast_nonneg _) c0.le, ?_⟩
  · exact (tendsto_natCast_atTop_atTop.comp stepsGrow).atTop_mul_const c0
  · filter_upwards [eventually_ge_atTop (r 0)] with q late
    obtain ⟨ready, before, half⟩ := hqN (steps q) q ((rLe le_rfl).trans (stepsSpec q late))
    refine ⟨by linarith, by linarith, ?_⟩
    exact backHs (steps q) (i q) (z q).re before ready

#print axioms exists_recedingLag

end Hilbert16.CleanRoom
