import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.LeftSlackFree
import Hilbert16.CleanRoom.Calculus.PreparedPersistentRateThreshold
import Hilbert16.CleanRoom.Calculus.RecedingLag
import Hilbert16.CleanRoom.Calculus.Targets
/-! # One receding lag behind which countably many thresholds are ready

Along a sequence of points receding from the cuts of their members and far out at every rate and gap level, each common
far threshold has a receding lag behind which its first persistent column lies, so that it is ready at every later time.
A diagonal choice over countably many common far thresholds gives one lag which tends to infinity, at most half the
distance of the column from the anchor of the member, with the working anchor before the column moved back by the lag,
behind which each of the thresholds is eventually ready at every later time.
Source: `02-flags.tex:305–336`; `03-separation.tex:1335–1392`; `04-calculus.tex:34–77,223–241,663–713`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Hilbert16.Blueprint
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

/-- Along points receding from the cuts of their members and far out at every rate and gap level, one lag tending to
infinity, at most half the distance of the column from the anchor, with the working anchor at most the column moved back
by the lag, behind which each of countably many common far thresholds is eventually ready at every later time.
Source: `02-flags.tex:305–336`; `03-separation.tex:1335–1392`; `04-calculus.tex:34–77,223–241,663–713`. -/
theorem exists_recedingLag_forall {S : FlagSequence F} (sat : Saturated S) (A : ControlledPacketTests F b R ι)
    (floor : ∀ i u, (A.test i).geometry.commonStart < u → (LeftSlack.consecutiveFloor m).Ready (A.test i).path u)
    (H : ℕ → RateThreshold m) (common : ∀ M, CommonFar A (H M)) (i : ℕ → ι) (z : ℕ → ℂ)
    (recede : Tendsto (fun q => (z q).re - ((A.test (i q)).workingAnchor - R.backstep)) atTop atTop)
    (far : ∀ H' : RateThreshold m, (∀ e ∈ H'.comparisons, RateGapExpression e.1) →
      ∀ᶠ q in atTop, H'.Ready (A.test (i q)).path (z q).re) :
    ∃ lag : ℕ → ℝ, Tendsto lag atTop atTop ∧ (∀ q, 0 ≤ lag q) ∧
      (∀ᶠ q in atTop, lag q ≤ ((z q).re - (A.test (i q)).path.anchor) / 2 ∧
        (A.test (i q)).workingAnchor ≤ (z q).re - lag q) ∧
      ∀ M, ∀ᶠ q in atTop, ∀ t, (z q).re - lag q ≤ t → (H M).Ready (A.test (i q)).path t := by
  classical
  -- the first persistent columns of each threshold, and a receding lag for each
  choose Kp commonKp column using fun M => (common M).first_persistent_column
  choose s _cut _readyS least after using column
  choose lg tends nonneg good using fun M => exists_recedingLag sat A floor (commonKp M) i z recede far
  have ready (M : ℕ) : ∀ᶠ q in atTop, lg M q ≤ ((z q).re - (A.test (i q)).path.anchor) / 2 ∧
      (A.test (i q)).workingAnchor ≤ (z q).re - lg M q ∧
      ∀ t, (z q).re - lg M q ≤ t → (H M).Ready (A.test (i q)).path t := by
    filter_upwards [good M] with q held
    obtain ⟨half, anchorLe, readyK⟩ := held
    refine ⟨half, anchorLe, fun t late => ?_⟩
    have cutLe : (A.test (i q)).workingAnchor - R.backstep ≤ (z q).re - lg M q := by
      linarith [R.backstep_positive]
    exact (after M (i q) t ((least M (i q) _ cutLe readyK).trans late)).2
  -- the first `M + 1` lags are at least `M` and good, from one index on
  have bounded (M : ℕ) : ∀ᶠ q in atTop, ∀ M' ∈ Finset.range (M + 1), (M : ℝ) ≤ lg M' q ∧
      (lg M' q ≤ ((z q).re - (A.test (i q)).path.anchor) / 2 ∧ (A.test (i q)).workingAnchor ≤ (z q).re - lg M' q ∧
        ∀ t, (z q).re - lg M' q ≤ t → (H M').Ready (A.test (i q)).path t) :=
    (Finset.eventually_all _).mpr fun M' _ => ((tends M').eventually_ge_atTop (M : ℝ)).and (ready M')
  choose qM hqM using fun M => eventually_atTop.mp (bounded M)
  let r : ℕ → ℕ := fun M => max M ((Finset.range (M + 1)).sup qM)
  have rGe (M : ℕ) : qM M ≤ r M :=
    (Finset.le_sup (f := qM) (Finset.mem_range.mpr (Nat.lt_succ_self M))).trans (le_max_right _ _)
  have rSelf (M : ℕ) : M ≤ r M := le_max_left _ _
  let steps : ℕ → ℕ := fun q => Nat.findGreatest (fun M => r M ≤ q) q
  have stepsSpec (q : ℕ) (late : r 0 ≤ q) : r (steps q) ≤ q :=
    Nat.findGreatest_spec (P := fun M => r M ≤ q) (Nat.zero_le q) late
  have stepsGe (q M : ℕ) (late : r M ≤ q) : M ≤ steps q :=
    Nat.le_findGreatest (P := fun M => r M ≤ q) ((rSelf M).trans late) late
  have held (q : ℕ) (late : r 0 ≤ q) := hqM (steps q) q ((rGe _).trans (stepsSpec q late))
  have nonempty (q : ℕ) : (Finset.range (steps q + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  let lag : ℕ → ℝ := fun q => if r 0 ≤ q then (Finset.range (steps q + 1)).inf' (nonempty q) fun M' => lg M' q else 0
  have lagGe (q : ℕ) (late : r 0 ≤ q) : (steps q : ℝ) ≤ lag q := by
    change (steps q : ℝ) ≤ if r 0 ≤ q then _ else 0
    rw [if_pos late]
    exact Finset.le_inf' _ _ fun M' mem => (held q late M' mem).1
  have lagLe (q M : ℕ) (late : r 0 ≤ q) (mem : M ∈ Finset.range (steps q + 1)) : lag q ≤ lg M q := by
    change (if r 0 ≤ q then _ else 0) ≤ lg M q
    rw [if_pos late]
    exact Finset.inf'_le _ mem
  have zeroMem (q : ℕ) : 0 ∈ Finset.range (steps q + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
  refine ⟨lag, ?_, fun q => ?_, ?_, fun M => ?_⟩
  · refine tendsto_atTop.mpr fun c => ?_
    filter_upwards [eventually_ge_atTop (max (r 0) (r ⌈c⌉₊))] with q late
    have late₀ : r 0 ≤ q := (le_max_left _ _).trans late
    have lateC : r ⌈c⌉₊ ≤ q := (le_max_right _ _).trans late
    exact (Nat.le_ceil c).trans ((Nat.cast_le.mpr (stepsGe q _ lateC)).trans (lagGe q late₀))
  · by_cases late : r 0 ≤ q
    · exact (Nat.cast_nonneg _).trans (lagGe q late)
    · change 0 ≤ if r 0 ≤ q then _ else 0
      rw [if_neg late]
  · filter_upwards [eventually_ge_atTop (r 0)] with q late
    obtain ⟨-, half, anchorLe, -⟩ := held q late 0 (zeroMem q)
    have le := lagLe q 0 late (zeroMem q)
    exact ⟨le.trans half, anchorLe.trans (by linarith)⟩
  · filter_upwards [eventually_ge_atTop (max (r 0) (r M))] with q late t past
    have late₀ : r 0 ≤ q := (le_max_left _ _).trans late
    have mem : M ∈ Finset.range (steps q + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (stepsGe q M ((le_max_right _ _).trans late)))
    obtain ⟨-, -, -, readyM⟩ := held q late₀ M mem
    exact readyM t (by linarith [lagLe q M late₀ mem])

#print axioms exists_recedingLag_forall

end Hilbert16.CleanRoom
