import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAngularPresence
import Hilbert16.CleanRoom.Calculus.ScheduledBandClock
import Hilbert16.CleanRoom.Calculus.ScheduledScaleJoined
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeAngle
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeCorrection
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeCover
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeFunctions
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeJoined
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialLogPerturbation
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Separation.InnerBarrierAngle
import Hilbert16.Separation.InnerLevels
import Hilbert16.Separation.Pending.InnerGoodSlab
import Hilbert16.Separation.RateDefects
import Hilbert16.Separation.RawLogarithms
import Hilbert16.Separation.StateSeams
/-! # The logarithmic coordinate on each corrected wedge

The principal logarithm of the corrected scale is holomorphic
throughout the wedge and continuous up to its two good contours.
Each retained piece has its original scale up to a unit error.
Choose one threshold for all later left cuts.
Source: `03-separation.tex:315–433,435–481`,
`04-calculus.tex:34–77,141–158`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus
open Hilbert16.InversePackets.DatumEstimates
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
  {T : PacketTest F n b R} {p : Fin m} {a : ℝ} {S : ℂ → ℂ}

structure WedgeCoordinate (T : PacketTest F n b R) (p : Fin m) (a : ℝ) (S : ℂ → ℂ) : Prop where
  regular : DiffContOnCl ℂ S (goodCut T p a)
  near : ∀ j, j ≤ p → ∀ z : ℂ, a ≤ z.re →
    z ∈ (T.geometry.room (wedgeSign z) j).domain →
    signedHeight (wedgeSign z) z ≤ (T.geometry.room (wedgeSign z) j).good z.re →
    ‖S z - (T.geometry.determination (wedgeSign z) j).scale p z‖ ≤ 1
  large : ∀ z ∈ closure (goodCut T p a), 1 ≤ (S z).re
  height : ∀ z ∈ closure (goodCut T p a), |(Complex.log (S z)).re - T.path.referenceLog p z.re| ≤ 1
  strip : ∀ z ∈ closure (goodCut T p a), |z.im| ≤ 1
  tilt : ∃ t : ℝ, 0 < t ∧ ∀ z ∈ closure (goodCut T p a),
    Real.exp (t * z.re) / 2 * (S z).re ≤ (S z * Complex.exp ((t : ℂ) * z)).re

theorem WedgeCoordinate.logarithm (h : WedgeCoordinate T p a S) :
    DiffContOnCl ℂ (fun z => Complex.log (S z)) (goodCut T p a) := by
  have slit (z) (hz : z ∈ closure (goodCut T p a)) : S z ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (zero_lt_one.trans_le (h.large z hz)))
  exact ⟨fun z hz => (h.regular.differentiableOn z hz).clog (slit z (subset_closure hz)),
    h.regular.continuousOn.clog slit⟩

theorem WedgeCoordinate.lift (h : WedgeCoordinate T p a S) (z) (hz : z ∈ closure (goodCut T p a)) :
    Complex.exp (Complex.log (S z)) = S z := by
  apply Complex.exp_log
  have pos := zero_lt_one.trans_le (h.large z hz)
  intro eq
  rw [eq, Complex.zero_re] at pos
  exact lt_irrefl _ pos

theorem WedgeCoordinate.angle (h : WedgeCoordinate T p a S) (z) (hz : z ∈ closure (goodCut T p a)) :
    |(Complex.log (S z)).im| < Real.pi / 2 := by
  rw [Complex.log_im]
  exact Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (zero_lt_one.trans_le (h.large z hz)))

theorem angleFloor (A : ControlledPacketTests F b R ι) :
    ∃ H, CommonFar A H ∧ ∀ i s j p, j ≤ p → ∀ z ∈ ((A.test i).geometry.room s j).domain,
      H.Ready (A.test i).path z.re → (A.test i).geometry.error.value z.re ≤ 1 / 2 ∧
        4 ≤ (((A.test i).geometry.determination s j).scale p z).re := by
  obtain ⟨L, bound⟩ := eventually_atTop.mp (eventually_mul_one_add_pow_le_exp 4 A.bufferBound)
  obtain ⟨H, common, time⟩ := controlledFamily_lateFloors A L (show 0 < (1 / 2 : ℝ) by norm_num)
  refine ⟨H, common, ?_⟩
  intro i s j p keep z room ready
  let T := A.test i
  have past := T.geometry.commonStart_lt_of_mem_room room
  obtain ⟨small, large, _⟩ := time i z.re (T.geometry.path_start.trans_lt past) ready
  refine ⟨(A.geometry_error_bound i _ (T.cut_le_re_of_mem_room room)).trans small, ?_⟩
  have pos := (T.geometry.reference_positive s j p z.re room.1)
  refine le_trans ?_ (T.geometry.retained_buffer s j p z keep room)
  rw [le_div_iff₀ (pow_pos (by linarith : 0 < 1 + T.path.referenceLog p z.re) _)]
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith : 1 ≤ 1 + T.path.referenceLog p z.re) (A.buffer_bound i))
    four_pos.le).trans (bound _ (large p).1)

set_option maxHeartbeats 3200000 in
theorem scaleWindow (O : FlagPacketResponse A seed) (rates : CommonFar A A.threshold)
    (angular : O.family.InAngularRooms) (empty : [] ∈ R.derivatives) (p : Fin m) :
    ∃ H, CommonFar A H ∧ ∀ i a, (O.family.test i).geometry.commonStart < a →
      (∀ u, a ≤ u → H.Ready (A.test i).path u) →
      ∃ S, WedgeCoordinate (O.family.test i) p a S := by
  obtain ⟨N, σ, J, K, common, pos, smooth⟩ := joinedScale_regular O rates angular empty p
  obtain ⟨start, correct⟩ := wedgeCorrection (F := F) (R := R) pos (show 0 < (1 / 2 : ℝ) by norm_num)
  obtain ⟨G, named, low⟩ := angleFloor O.family
  obtain ⟨L, cl, time⟩ := bandClockThreshold O.family start
  let H : RateThreshold m := ⟨J.comparisons ++ G.comparisons ++ L.comparisons⟩
  have names : CommonFar A H := by
    intro e he
    rcases List.mem_append.mp he with h|h
    · exact (List.mem_append.mp h).elim (common e) (named e)
    · exact cl e h
  refine ⟨H, names, ?_⟩
  intro i a past ready
  let T := O.family.test i
  have parts (u) (hu : a ≤ u) := (RateThreshold.ready_append _ L).mp (ready u hu)
  have started := (time i a past ((O.ready_iff i L a).mpr (parts _ le_rfl).2)).late
  have atPoint (z) (inside : z ∈ coupledDomain T.geometry (wedgeSign z) p) (late : a ≤ z.re) :=
    smooth i p le_rfl z inside ((RateThreshold.ready_append J G).mp (parts _ late).1).1
  obtain ⟨S, hol, close⟩ := correct (T := T) (p := p) (f := joinedScale (σ i) p) past started (by
    intro z inside late
    obtain ⟨reg, defect, thin, _⟩ := atPoint z inside late
    exact ⟨reg, defect, thin⟩)
  have near (j : Fin m) (hj : j ≤ p) (z : ℂ) (late : a ≤ z.re)
      (hit : z ∈ (T.geometry.room (wedgeSign z) j).domain)
      (high : signedHeight (wedgeSign z) z ≤ (T.geometry.room (wedgeSign z) j).good z.re) :
      ‖S z - (T.geometry.determination (wedgeSign z) j).scale p z‖ ≤ 1 := by
    have top : signedHeight (wedgeSign z) z ≤ (T.geometry.room (wedgeSign z) p).good z.re := by
      rcases eq_or_lt_of_le hj with rfl|before
      · exact high
      have start' := past.trans_le late
      have gap := collar_edges_separated T.geometry (wedgeSign z) start' before
      linarith [(T.geometry.room (wedgeSign z) j).collar_positive _ hit.1,
        (T.geometry.room (wedgeSign z) p).collar_positive z.re (by rwa [T.geometry.common_start])]
    have mem := wedgePoint (T := T) (past.trans_le late) top
    have approx := (atPoint z mem late).2.2.2 j hj hit (fun _ => high)
    exact (norm_sub_le_norm_sub_add_norm_sub _ (joinedScale (σ i) p z) _).trans
      ((add_le_add (close z) approx).trans (by norm_num))
  obtain ⟨t, t0, tilt⟩ := retainedTilt T.geometry
  have data (z : ℂ) (hz : z ∈ closure (goodCut T p a)) :
      1 ≤ (S z).re ∧ |(Complex.log (S z)).re - T.path.referenceLog p z.re| ≤ 1 ∧ |z.im| ≤ 1 ∧
        Real.exp (t * z.re) / 2 * (S z).re ≤ (S z * Complex.exp ((t : ℂ) * z)).re := by
    obtain ⟨late, below⟩ := (innerGoodDomain_slab_closure T.geometry p past).1 z hz
    obtain ⟨j, hj, room, high⟩ := wedgeCover (G := T.geometry) (past.trans_le late)
      (wedgeSign_height z) (below _)
    have rg := ((RateThreshold.ready_append J G).mp (parts _ late).1).2
    obtain ⟨small, large⟩ := low i _ j p hj z room.1 ((O.ready_iff i _ _).mpr rg)
    obtain ⟨big, _, height, rotate⟩ := tilt _ j p hj z room.1 (wedgeSign_height z) high small large _
      (near j hj z late room.1 high)
    exact ⟨big, height, (atPoint z (wedgePoint (T := T) (past.trans_le late) (below _)) late).2.2.1, rotate⟩
  exact ⟨S, hol, near, fun z hz => (data z hz).1, fun z hz => (data z hz).2.1,
    fun z hz => (data z hz).2.2.1, t, t0, fun z hz => (data z hz).2.2.2⟩

#print axioms WedgeCoordinate.logarithm
#print axioms angleFloor
#print axioms scaleWindow

end Hilbert16.CleanRoom.Route
