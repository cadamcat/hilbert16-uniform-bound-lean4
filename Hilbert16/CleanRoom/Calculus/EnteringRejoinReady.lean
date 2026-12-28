import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.EnteringSideBuffer
import Hilbert16.CleanRoom.Calculus.EnteringSideFloor
import Hilbert16.CleanRoom.Calculus.PreparedPersistentRateThreshold
import Hilbert16.CleanRoom.Calculus.ReadyRay
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Separation.GoodPhase
/-! # Common numerical conditions before the entering trial cuts

A rate-gap threshold and a lower bound on the abscissa prepare every
later column for moving the good collar. The two side estimates are
uniform over the original trial family.
Source: `02-flags.tex:581–619,636–697`; `03-separation.tex:91–124`;
`04-calculus.tex:46–77,101–127`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

/-- The rejoin inequalities hold throughout the forward ray once the
preparation threshold is met at a column beyond a common abscissa. -/
theorem controlledFamily_rejoin_ready_from (A : ControlledPacketTests F b R ι) (angular : A.InAngularRooms)
    (rates : CommonFar A A.threshold) (p : Fin m) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ gate : RateThreshold m, CommonFar A gate ∧ ∃ U : ℝ,
      ∀ i s, (A.test i).geometry.commonStart ≤ s → gate.Ready (A.test i).path s →
      ∀ u, s ≤ u → (A.test i).geometry.commonStart < u → U ≤ u →
        (A.test i).geometry.error.value u ≤ 1 / 100 ∧
        (2 ≤ (A.test i).path.rate p u ∧ 4 * (A.test i).geometry.epsilon p ≤ (A.test i).path.rate p u) ∧
        (∀ sign, (A.test i).path.rate p u *
          Real.cos (signedPhase (A.test i).geometry sign p p u (((A.test i).geometry.room sign p).side u)) ≤ ε / 4) ∧
        ∀ sign, ((A.test i).geometry.room sign p).sideWidth u ≤ ε / (8 * ((A.test i).path.rate p u) ^ 2) := by
  have roomParameters := angular
  obtain ⟨angles, _, held⟩ := roomParameters
  obtain ⟨Hc, hc, cosBound⟩ := controlledFamily_side_cos_floor A rates
    (fun i => (held i).2.1.le) (show 0 < ε / 4 by positivity)
  obtain ⟨Hw, hw, widthBound⟩ := controlledFamily_side_width_small A angular (show 0 < ε / 8 by positivity)
  let fast : RateThreshold m := ⟨[(.speed p, max 2 (4 * R.maximumJoinEpsilon p))]⟩
  have commonFast : CommonFar A fast := by
    intro e mem
    have eq : e = (.speed p, max 2 (4 * R.maximumJoinEpsilon p)) := List.mem_singleton.mp mem
    rw [eq]
    exact Or.inr (Or.inl ⟨p, rfl⟩)
  let all : RateThreshold m := ⟨Hc.comparisons ++ Hw.comparisons ++ fast.comparisons⟩
  have common : CommonFar A all := (hc.append hw).append commonFast
  obtain ⟨gate, commonGate, later⟩ := common.persistent_logarithm_threshold
  obtain ⟨U, small⟩ := eventually_atTop.mp
    (A.geometry_error.tends_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 100 by norm_num)))
  refine ⟨gate, commonGate, U, fun i s start ready u hu past late => ?_⟩
  let T := A.test i
  have cut : T.workingAnchor - R.backstep ≤ s := T.geometry_backstep ▸ start
  have reach := (later i s cut ready u hu).2
  obtain ⟨both, speed⟩ := (RateThreshold.ready_append ⟨Hc.comparisons ++ Hw.comparisons⟩ fast).mp reach
  obtain ⟨c, w⟩ := (RateThreshold.ready_append Hc Hw).mp both
  have quick : max 2 (4 * R.maximumJoinEpsilon p) ≤ T.path.rate p u :=
    speed _ (List.mem_singleton.mpr rfl)
  have oldError := A.geometry_error_bound i u (cut.trans hu)
  refine ⟨oldError.trans (small u late).le,
    ⟨(le_max_left _ _).trans quick, (mul_le_mul_of_nonneg_left (T.join_epsilon_guard p) (by norm_num)).trans
      ((le_max_right _ _).trans quick)⟩, fun sign => cosBound i u past c sign p, ?_⟩
  intro sign
  simpa only [div_div] using widthBound i sign p u ((T.geometry.common_start sign p).trans_lt past) w

/-- If the preparation column is strictly inside the original range,
the rejoin estimates also hold at that column. -/
theorem controlledFamily_rejoin_ready (A : ControlledPacketTests F b R ι) (angular : A.InAngularRooms)
    (rates : CommonFar A A.threshold) (p : Fin m) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ gate : RateThreshold m, CommonFar A gate ∧ ∃ U : ℝ,
      ∀ i s, (A.test i).geometry.commonStart < s → U ≤ s → gate.Ready (A.test i).path s →
      ∀ u, s ≤ u →
        (A.test i).geometry.error.value u ≤ 1 / 100 ∧
        (2 ≤ (A.test i).path.rate p u ∧ 4 * (A.test i).geometry.epsilon p ≤ (A.test i).path.rate p u) ∧
        (∀ sign, (A.test i).path.rate p u *
          Real.cos (signedPhase (A.test i).geometry sign p p u (((A.test i).geometry.room sign p).side u)) ≤ ε / 4) ∧
        ∀ sign, ((A.test i).geometry.room sign p).sideWidth u ≤ ε / (8 * ((A.test i).path.rate p u) ^ 2) := by
  obtain ⟨gate, common, U, read⟩ := controlledFamily_rejoin_ready_from A angular rates p ε0
  exact ⟨gate, common, U, fun i s start late ready u hu =>
    read i s start.le ready u hu (start.trans_le hu) (late.trans hu)⟩

#print axioms controlledFamily_rejoin_ready_from
#print axioms controlledFamily_rejoin_ready

end Hilbert16.CleanRoom
