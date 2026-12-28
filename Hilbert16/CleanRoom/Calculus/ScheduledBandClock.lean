import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ScheduledBandGeometry
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialLogPerturbation
/-! # The common numerical start for a lateral slab

The last reference logarithm is the exponential of the real
coordinate. Beyond a common level every retained logarithm
dominates this clock, and all rooms lie in the unit strip.
Source: `02-flags.tex:409–419,581–634`,
`03-separation.tex:91–112,1355–1374`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

structure BandClock (T : PacketTest F n b R) (u start : ℝ) : Prop where
  past : T.geometry.commonStart < u
  late : start < u
  nonnegative : 0 ≤ u
  accurate : T.geometry.error.value u < 1
  ordered : Antitone (fun j => T.path.referenceLog j u)
  speed : ∀ j, T.geometry.constant ≤ T.path.rate j u

theorem bandClockThreshold (A : ControlledPacketTests F b R ι) (start : ℝ) :
    ∃ H, CommonFar A H ∧ ∀ i u, (A.test i).geometry.commonStart < u →
      H.Ready (A.test i).path u → BandClock (A.test i) u start := by
  let a := max 0 (start + 1)
  let N := max A.commonBound (Real.exp a)
  obtain ⟨H, common, floors⟩ := controlledFamily_lateFloors A N (show 0 < (1 / 2 : ℝ) by norm_num)
  refine ⟨H, common, fun i u past ready => ?_⟩
  have started := (A.test i).geometry.path_start.trans_lt past
  obtain ⟨small, large, gaps⟩ := floors i u started ready
  have clock := (le_max_right _ _).trans (large (A.test i).path.smallestNode).1
  rw [(A.test i).path.smallest_log u started] at clock
  have later : a ≤ u := Real.exp_le_exp.mp clock
  have cut : (A.test i).workingAnchor - R.backstep ≤ u := by
    rw [← (A.test i).geometry_backstep]
    exact past.le
  have N0 : 0 ≤ N := A.commonBound_positive.le.trans (le_max_left _ _)
  refine ⟨past, by linarith [(le_max_right 0 (start + 1)).trans later],
    (le_max_left _ _).trans later, ((A.geometry_error_bound i u cut).trans small).trans_lt (by norm_num),
    ?_, fun j => (A.geometry_bound i).trans ((le_max_left _ _).trans (large j).2)⟩
  intro j l le
  rcases le.eq_or_lt with rfl | lt
  · exact le_rfl
  · exact sub_nonneg.mp (N0.trans (gaps j l lt))

namespace BandClock

variable {T : PacketTest F n b R} {w : ℂ} {s : Bool} {j : Fin m} {start : ℝ}

theorem strip (time : BandClock T w.re start) (room : w ∈ (T.geometry.room s j).domain) :
    |w.im| ≤ 1 :=
  (T.geometry.angular_width s j w room).trans
    ((div_le_iff₀ (T.geometry.rates_positive s j w.re room.1)).mpr (by simpa only [one_mul] using time.speed j))

theorem log_le (time : BandClock T w.re start) (room : w ∈ (T.geometry.room s j).domain)
    {l : Fin m} (later : j ≤ l) :
    |((T.geometry.determination s j).logarithm l w).re - T.path.referenceLog l w.re| ≤ 1 :=
  (T.geometry.angular_real s j l w later room).trans time.accurate.le

theorem real_le_log (time : BandClock T w.re start) (room : w ∈ (T.geometry.room s j).domain) :
    w.re ≤ ((T.geometry.determination s j).logarithm j w).re := by
  have last : j ≤ T.path.smallestNode := by
    have := T.path.smallest_last
    omega
  have exp := time.ordered last
  change T.path.referenceLog T.path.smallestNode w.re ≤ T.path.referenceLog j w.re at exp
  rw [T.path.smallest_log w.re (T.geometry.path_start.trans_lt time.past)] at exp
  linarith [(abs_le.mp (time.log_le room le_rfl)).1, Real.add_one_le_exp w.re]

theorem decay (time : BandClock T w.re start) (room : w ∈ (T.geometry.room s j).domain)
    {M value : ℝ} (pos : 0 ≤ value)
    (bound : Real.exp ((T.geometry.determination s j).logarithm j w).re * value ≤ M) :
    value ≤ M * Real.exp (-w.re) := by
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (time.real_le_log room)) pos).trans bound

end BandClock

#print axioms bandClockThreshold
#print axioms BandClock.decay

end Hilbert16.CleanRoom.Route
