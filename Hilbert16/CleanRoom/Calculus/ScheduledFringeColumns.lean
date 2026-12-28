import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.EnteringReadyWindows
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.ScheduledBandClock
import Hilbert16.CleanRoom.Calculus.ScheduledFringeColumn
import Hilbert16.CleanRoom.Calculus.ScheduledFringeRates
import Hilbert16.CleanRoom.Calculus.ScheduledFringeSlopes
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialLogPerturbation
/-! # One numerical threshold for the discs of the controlled family

The centre pays one unit of backward room. The entire horizontal
projection then has the same analytic and geometric estimates.
Source: `02-flags.tex:305–336,581–634`, `03-separation.tex:959–1058,1335–1374`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {J : RateThreshold m}

theorem fringeColumns (B : DifferentiatedPacketBounds A E) (rates : CommonFar A A.threshold)
    (shape : LeftSlack.BlockShape F)
    (explicit : ∀ i, ExplicitRulesTo (A.test i).path ((A.test i).workingAnchor - R.backstep))
    (empty : [] ∈ R.derivatives) (j : Fin m) (angle : R.maximumJoinEpsilon j ≤ 1)
    (start : ℝ) (named : CommonFar A J) :
    ∃ H, CommonFar A H ∧ ∀ i s z, z ∈ ((A.test i).geometry.room s j).fringe →
      (A.test i).geometry.commonStart + 4 < z.re → H.Ready (A.test i).path z.re →
      let T := A.test i
      FringeColumn T.geometry s j z ∧ ∀ t, |t - z.re| ≤ fringeRadius T.path j z.re →
        z.re - 1 ≤ t ∧ BandClock T t start ∧ J.Ready T.path t := by
  obtain ⟨G, cg, slopes⟩ := fringeSlopes B rates empty j
  obtain ⟨L, cl, time⟩ := bandClockThreshold A start
  obtain ⟨N, cn, late⟩ := controlledFamily_lateFloors A 2048 (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨H, ch, window⟩ := controlledFamily_ready_entering_window_of_explicit A shape explicit zero_le_one
    (((named.append cg).append cl).append cn)
  refine ⟨H, ch, ?_⟩
  intro i s z hit after ready T
  have rwnd (t) (ht : z.re - 1 ≤ t) := (RateThreshold.ready_append _ N).mp
    (window i z.re (by linarith) ready t ht)
  have past (t) (ht : z.re - 1 ≤ t) : T.geometry.commonStart < t := by linarith
  have first := sub_le_self z.re zero_le_one
  obtain ⟨err, high, _⟩ := late i z.re (T.geometry.path_start.trans_lt (past _ first)) (rwnd _ first).2
  have large := (high j).2
  have speed : 0 < T.path.rate j z.re := by linarith
  have short : fringeRadius T.path j z.re ≤ 1 := by
    unfold fringeRadius
    rw [div_le_iff₀ (sq_pos_of_pos speed)]
    nlinarith
  have small : fringeRadius T.path j z.re * T.path.rate j z.re ≤ 1 / 16 := by
    rw [fringeRadius, div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos speed)]
    nlinarith [mul_le_mul_of_nonneg_right large speed.le]
  have next (t) (ht : |t - z.re| ≤ fringeRadius T.path j z.re) : z.re - 1 ≤ t :=
    by linarith [(abs_le.mp ht).1]
  have rl (t) (ht : |t - z.re| ≤ fringeRadius T.path j z.re) :=
    (RateThreshold.ready_append _ L).mp (rwnd t (next t ht)).1
  have clock (t) (ht : |t - z.re| ≤ fringeRadius T.path j z.re) :=
    time i t (past t (next t ht)) (rl t ht).2
  refine ⟨⟨⟨by unfold fringeRadius; positivity, small, fun t ht => past _ (next t ht),
    fun t ht => (clock t ht).accurate.le⟩, hit,
    (A.geometry_error_bound i _ (T.cut_le_re_of_mem_room hit.1)).trans err,
    (T.join_epsilon_guard j).trans angle, ?_⟩, ?_⟩
  · intro t ht
    exact slopes i t (past t (next _ ht)) ((RateThreshold.ready_append J G).mp (rl t ht).1).2 s
  intro t ht
  exact ⟨next t ht, clock t ht, ((RateThreshold.ready_append J G).mp (rl t ht).1).1⟩

#print axioms fringeColumns

end Hilbert16.CleanRoom.Route
