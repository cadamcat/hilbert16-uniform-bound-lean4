import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Calculus.ScheduledBandClock
import Hilbert16.CleanRoom.Calculus.ScheduledFringeSlope
import Hilbert16.CleanRoom.Calculus.ScheduledScaleDefect
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialLogPerturbation
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.RateDefects
/-! # The common slope estimate from the band source bounds

The weighted defect of the scale bounds the path defect of its
logarithm at every good point. The numerical comparison is common
to the whole family, including moving anchors.
Source: `02-flags.tex:355–364,581–597`, `03-separation.tex:270–294`,
`04-calculus.tex:101–127,407–429`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}

theorem fringeSlopes (B : DifferentiatedPacketBounds A E) (rates : CommonFar A A.threshold)
    (empty : [] ∈ R.derivatives) (j : Fin m) :
    ∃ H, CommonFar A H ∧ ∀ i u, (A.test i).geometry.commonStart < u →
      H.Ready (A.test i).path u → ∀ s, |deriv ((A.test i).geometry.room s j).good u| ≤ 1 / 128 := by
  obtain ⟨H, K, ch, pos, defect⟩ := scaleDefectEstimate B rates empty
  obtain ⟨L, cl, time⟩ := bandClockThreshold A 0
  obtain ⟨N, cn, late⟩ := controlledFamily_lateFloors A
    (max (1024 * K) (2 * R.maximumJoinEpsilon j)) (by norm_num : (0 : ℝ) < 1 / 1024)
  refine ⟨⟨H.comparisons ++ L.comparisons ++ N.comparisons⟩, (ch.append cl).append cn, ?_⟩
  intro i u past ready s
  obtain ⟨r, rn⟩ := (RateThreshold.ready_append _ N).mp ready
  obtain ⟨rh, rl⟩ := (RateThreshold.ready_append H L).mp r
  let T := A.test i
  let D := T.geometry.determination s j
  let W := T.geometry.room s j
  let z := atHeight s u (W.good u)
  have started : W.start < u := by unfold W; rwa [T.geometry.common_start]
  have room : z ∈ W.domain := good_height_mem_band W started
  have clock : z.re = u := atHeight_re _ _ _
  have below : z ∈ W.belowSide := by
    refine ⟨room, ?_⟩
    rw [clock, show signedHeight s z = W.good u from signedHeight_atHeight _ _ _]
    linarith [(W.ordered u started).2.1, W.collar_positive u started, W.side_positive u started]
  obtain ⟨err, large, _⟩ := late i u (T.geometry.path_start.trans_lt past) rn
  have upper := (A.geometry_error_bound i u (clock ▸ T.cut_le_re_of_mem_room room)).trans err
  have first := (le_max_left _ _).trans (large j).2
  have second := (le_max_right _ _).trans (large j).2
  apply fringeSlope started upper (by linarith [T.join_epsilon_guard j])
  have now : BandClock T z.re 0 := by rw [clock]; exact time i u past rl
  have big : 1 ≤ ‖D.scale j z‖ := by
    rw [BandDetermination.scale, Complex.norm_exp]
    exact Real.one_le_exp (now.nonnegative.trans (now.real_le_log room))
  have small := defect i s j j le_rfl z below (by rwa [clock])
  rw [band_scale_defect T.geometry room j, norm_mul] at small
  have log := (le_mul_of_one_le_left (norm_nonneg _) big).trans small
  have cost := log.trans (mul_le_of_le_one_right pos.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr now.nonnegative)))
  exact cost.trans (by linarith)

#print axioms fringeSlopes

end Hilbert16.CleanRoom.Route
