import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAngularPresence
import Hilbert16.CleanRoom.Calculus.ScheduledBandClock
import Hilbert16.CleanRoom.Calculus.ScheduledSideDomain
import Hilbert16.CleanRoom.Calculus.ScheduledSideLog
import Hilbert16.CleanRoom.Calculus.ScheduledSidePayment
import Hilbert16.CleanRoom.Calculus.ScheduledSideScale
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeAngle
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeFunctions
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialLogPerturbation
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Separation.InnerBarrierAngle
/-! # The common geometry for the two-stage estimate

A single numerical threshold gives all the angular and logarithmic
inequalities for the analytic scales. These inequalities hold on
the closure of the cut and on every later restriction.
Source: `02-flags.tex:581–630`, `03-separation.tex:435–481,799–899`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open Hilbert16.InversePackets.DatumEstimates
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
  {T : PacketTest F n b R} {p : Fin m} {a x : ℝ} {S : Fin m → ℂ → ℂ}

structure SideGeometry (T : PacketTest F n b R) (p : Fin m) (a : ℝ) (S : Fin m → ℂ → ℂ)
    : Prop extends SideScales T p a S where
  past : T.geometry.commonStart < a
  clock : ∀ u, a ≤ u → BandClock T u 0
  depth : ∀ u, a ≤ u → 4 ≤ T.path.referenceLog p u
  large : ∀ z ∈ closure (sideCut T p a), ∀ r, p ≤ r → 10 ≤ (S r z).re
  height : ∀ z ∈ closure (sideCut T p a), |(Complex.log (S p z)).re - T.path.referenceLog p z.re| ≤ 1

theorem SideGeometry.later (h : SideGeometry T p a S) (le : a ≤ x) : SideGeometry T p x S := by
  have sub := sideCut_mono T p le
  exact ⟨⟨fun r keep => (h.regular r keep).mono sub,
    fun r keep _ hz => h.near r keep _ (closure_mono sub hz)⟩,
    h.past.trans_le le, fun _ late => h.clock _ (le.trans late), fun _ late => h.depth _ (le.trans late),
    fun _ hz => h.large _ (closure_mono sub hz), fun _ hz => h.height _ (closure_mono sub hz)⟩

theorem SideGeometry.argument (h : SideGeometry T p a S) (z : ℂ) (hz : z ∈ closure (sideCut T p a)) :
    (0 ≤ z.im → -(1 / 8) ≤ (Complex.log (S p z)).im) ∧ (z.im ≤ 0 → (Complex.log (S p z)).im ≤ 1 / 8) := by
  obtain ⟨later, below⟩ := sideCut_closed hz
  obtain ⟨j, hj, hit, top⟩ := sideCover (T := T) (h.past.trans_le later) (wedgeSign_height z) (below _)
  exact sideArgument (T := T) hj hit.1 (h.clock _ later).accurate (wedgeSign_height z)
    (h.near p le_rfl z hz j hj hit.1 top) (h.large z hz p le_rfl)

theorem SideGeometry.proper (h : SideGeometry T p a S) (t : ℝ) :
    ∃ B, ∀ z ∈ closure (sideCut T p a), B ≤ ‖z‖ → t ≤ (Complex.log (S p z)).re := by
  obtain ⟨b, later⟩ := eventually_atTop.mp ((T.geometry.reference_diverges p).eventually_ge_atTop (t + 1))
  refine ⟨b + 1, ?_⟩
  intro z hz far
  obtain ⟨after, below⟩ := sideCut_closed hz
  obtain ⟨j, _, hit, _⟩ := sideCover (T := T) (h.past.trans_le after) (wedgeSign_height z) (below _)
  have time := h.clock _ after
  have low := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_nonneg time.nonnegative] at low
  have enough : b ≤ z.re := by linarith [time.strip hit.1]
  linarith [(abs_le.mp (h.height z hz)).1, later _ enough]

set_option maxHeartbeats 2100000 in
theorem sideGeometry (O : FlagPacketResponse A seed) (rates : CommonFar A A.threshold)
    (angular : O.family.InAngularRooms) (empty : [] ∈ R.derivatives) (p : Fin m) :
    ∃ H, CommonFar A H ∧ ∀ i a, (O.family.test i).geometry.commonStart < a →
      (∀ u, a ≤ u → H.Ready (A.test i).path u) →
      ∃ S, SideGeometry (O.family.test i) p a S := by
  obtain ⟨G, cg, choose⟩ := sideScales O rates angular empty p
  obtain ⟨J, cj, time⟩ := bandClockThreshold O.family 0
  obtain ⟨L, floor⟩ := eventually_atTop.mp (eventually_mul_one_add_pow_le_exp 11 O.family.bufferBound)
  obtain ⟨H, ch, enough⟩ := controlledFamily_lateFloors O.family (max 4 L) (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨⟨G.comparisons ++ J.comparisons ++ H.comparisons⟩, (cg.append cj).append ch, ?_⟩
  intro i a past ready
  let T := O.family.test i
  have rh (u) (hu : a ≤ u) := (RateThreshold.ready_append _ H).mp (ready u hu)
  have rj (u) (hu : a ≤ u) := (RateThreshold.ready_append G J).mp (rh u hu).1
  obtain ⟨S, sc⟩ := choose i a past (fun u hu => (rj u hu).1)
  have clock (u) (hu : a ≤ u) := time i u (past.trans_le hu) ((O.ready_iff i J _).mpr (rj _ hu).2)
  have high (u) (hu : a ≤ u) := (enough i u (T.geometry.path_start.trans_lt (past.trans_le hu))
    ((O.ready_iff i H _).mpr (rh _ hu).2)).2.1
  have estimates (z : ℂ) (hz : z ∈ closure (sideCut T p a)) (r : Fin m) (hr : p ≤ r) :
      10 ≤ (S r z).re ∧ |(Complex.log (S r z)).re - T.path.referenceLog r z.re| ≤ 1 := by
    obtain ⟨after, below⟩ := sideCut_closed hz
    obtain ⟨j, hj, hit, top⟩ := sideCover (T := T) (past.trans_le after) (wedgeSign_height z) (below _)
    let s := wedgeSign z
    let Z := (T.geometry.determination s j).scale r z
    have large : 11 ≤ Z.re := by
      refine le_trans ?_ (T.geometry.retained_buffer s j r z (hj.trans hr) hit.1)
      have low := T.geometry.reference_positive s j r z.re hit.1.1
      rw [le_div_iff₀ (pow_pos (by linarith : 0 < 1 + T.path.referenceLog r z.re) _)]
      exact (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by linarith : 1 ≤ 1 + T.path.referenceLog r z.re) (O.family.buffer_bound i))
        (by norm_num : (0 : ℝ) ≤ 11)).trans (floor _ ((le_max_right _ _).trans (high _ after r).1))
    have close := sc.near r hr z hz j hj hit.1 top
    have real : |(S r z).re - Z.re| ≤ 1 := (Complex.abs_re_le_norm _).trans close
    refine ⟨by linarith [(abs_le.mp real).1], ?_⟩
    have logs := (correctedScale (Z := Z) (by linarith) close).2.1
    rw [Complex.log_re]
    refine (abs_sub_le _ (Real.log ‖Z‖) _).trans ((add_le_add logs ?_).trans (by norm_num : (1 / 2 : ℝ) + 1 / 2 ≤ 1))
    rw [show Z = Complex.exp ((T.geometry.determination s j).logarithm r z) from rfl, Complex.norm_exp, Real.log_exp]
    exact (T.geometry.angular_real s j r z (hj.trans hr) hit.1).trans
      ((O.family.geometry_error_bound i _ (T.cut_le_re_of_mem_room hit.1)).trans
        (enough i _ (T.geometry.path_start.trans_lt (past.trans_le after)) ((O.ready_iff i H _).mpr (rh _ after).2)).1)
  exact ⟨S, sc, past, clock, fun u hu => (le_max_left _ _).trans (high u hu p).1,
    fun z hz r hr => (estimates z hz r hr).1, fun z hz => (estimates z hz p le_rfl).2⟩

#print axioms SideGeometry.proper
#print axioms sideGeometry

end Hilbert16.CleanRoom.Route
