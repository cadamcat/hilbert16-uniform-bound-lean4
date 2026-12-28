import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorGerms
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryRoomDriftCompare
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthCompare
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.PassiveCoherence
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.OrdinaryPacketPackages.Passive.Lift
import Hilbert16.OrdinaryPacketPackages.Passive.LiftData
import Hilbert16.OrdinaryPacketPackages.Passive.Push
import Hilbert16.OrdinaryPacketPackages.Passive.PushFacts
import Hilbert16.OrdinaryPacketPackages.Passive.Requests
import Hilbert16.OrdinaryPacketPackages.Passive.Rooms
import Hilbert16.OrdinaryPacketPackages.Passive.Words
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProjectionDeriv
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProjectionDrift
import Hilbert16.OrdinaryPacketPackages.Pending.PassivePushFacts
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveWordFacts
/-! # Working requests of a passive extension in a requested room

A requested room of the extended germ cut by the cylinder over an old room is an ordinary room.
A working request with such a room keeps every old control, so its tests project to tests of the
old request; an old evaluation along the projected test is an evaluation of the extended core along
the test, reading the lifted jets. The values of the tests lie in a large ball whose passive
coordinates stay within half its slack, so every family of the working request is, member by
member, a passive lift of its projection in the sense of the passive library.
Source: `04-calculus.tex:34–77,90–109,1089–1144`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PassiveLaw

open Set Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OrdinaryPacketPackages
open scoped Topology

variable {Tag : Type} {m n q k : ℕ} {F : FlagSignature m k} {b : Space n} {r : Space q}

/-! ### Rooms -/

theorem projection_ofReal_append (b : Space n) (r : Space q) :
    passiveOrdinaryProjection (𝕜 := ℂ) n q (fun j => ((Fin.append b r) j : ℂ)) = fun j => (b j : ℂ) := by
  ext j
  simp [passiveOrdinaryProjection, coordinateSelector_apply, Fin.append_left]

theorem passivePart_ofReal_append (b : Space n) (r : Space q) :
    passivePartC (fun j => ((Fin.append b r) j : ℂ)) = fun j => (r j : ℂ) := by
  ext j
  simp [passivePartC, Fin.append_right]

theorem dist_projection_le (x y : ComplexSpace (n + q)) :
    dist (passiveOrdinaryProjection (𝕜 := ℂ) n q y) (passiveOrdinaryProjection (𝕜 := ℂ) n q x) ≤ dist y x := by
  rw [dist_eq_norm, dist_eq_norm, ← ContinuousLinearMap.map_sub (passiveOrdinaryProjection (𝕜 := ℂ) n q) y x]
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro j
  simpa [passiveOrdinaryProjection, coordinateSelector_apply, Pi.sub_apply] using norm_le_pi_norm (y - x) (Fin.castAdd q j)

theorem dist_passivePart_le (x y : ComplexSpace (n + q)) : dist (passivePartC y) (passivePartC x) ≤ dist y x := by
  rw [dist_eq_norm, dist_eq_norm]
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro j
  simpa [passivePartC, Pi.sub_apply] using norm_le_pi_norm (y - x) (Fin.natAdd n j)

theorem cutRoom_facts (O : OrdinaryRoom (n + q) (Fin.append b r)) (W : OrdinaryRoom n b) :
    RoomFacts (Fin.append b r) (O.smaller ∩ passiveOrdinaryProjection (𝕜 := ℂ) n q ⁻¹' W.smaller)
      (O.larger ∩ passiveOrdinaryProjection (𝕜 := ℂ) n q ⁻¹' W.larger) (min O.slack W.slack) := by
  have hc := (passiveOrdinaryProjection (𝕜 := ℂ) n q).continuous
  let pR := ((passiveOrdinaryProjection (𝕜 := ℂ) n q).restrictScalars ℝ).toLinearMap
  have hclosure : closure (O.smaller ∩ passiveOrdinaryProjection (𝕜 := ℂ) n q ⁻¹' W.smaller) ⊆
      closure O.smaller ∩ passiveOrdinaryProjection (𝕜 := ℂ) n q ⁻¹' closure W.smaller :=
    (closure_inter_subset_inter_closure _ _).trans (inter_subset_inter_right _ (hc.closure_preimage_subset _))
  refine ⟨O.smaller_open.inter (W.smaller_open.preimage hc), O.larger_open.inter (W.larger_open.preimage hc),
    O.smaller_convex.inter (W.smaller_convex.linear_preimage pR),
    O.larger_convex.inter (W.larger_convex.linear_preimage pR), ⟨O.contains_germ, ?_⟩,
    O.compact_closure.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left), ?_,
    lt_min O.slack_positive W.slack_positive, ?_,
    O.larger_compact_closure.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left)⟩
  · show passiveOrdinaryProjection (𝕜 := ℂ) n q (fun j => ((Fin.append b r) j : ℂ)) ∈ W.smaller
    rw [projection_ofReal_append]
    exact W.contains_germ
  · intro x hx
    obtain ⟨h1, h2⟩ := hclosure hx
    exact ⟨O.closure_inside h1, W.closure_inside h2⟩
  · intro x hx y hy
    obtain ⟨h1, h2⟩ := hclosure hx
    refine ⟨O.slack_ball x h1 (ball_subset_ball (min_le_left _ _) hy), W.slack_ball _ h2 ?_⟩
    exact (dist_projection_le x y).trans_lt (lt_of_lt_of_le hy (min_le_right _ _))

/-- A room of the extended germ cut by the cylinder over an old room. -/
def cutRoom (O : OrdinaryRoom (n + q) (Fin.append b r)) (W : OrdinaryRoom n b) : OrdinaryRoom (n + q) (Fin.append b r) :=
  roomOfFacts _ _ _ (cutRoom_facts O W)

theorem cutRoom_larger (O : OrdinaryRoom (n + q) (Fin.append b r)) (W : OrdinaryRoom n b) :
    (cutRoom O W).larger = O.larger ∩ passiveOrdinaryProjection (𝕜 := ℂ) n q ⁻¹' W.larger :=
  rfl

theorem cutRoom_smaller (O : OrdinaryRoom (n + q) (Fin.append b r)) (W : OrdinaryRoom n b) :
    (cutRoom O W).smaller = O.smaller ∩ passiveOrdinaryProjection (𝕜 := ℂ) n q ⁻¹' W.smaller :=
  rfl

theorem tube_radius (O : OrdinaryRoom (n + q) (Fin.append b r)) :
    ∃ ρ : ℝ, 0 < ρ ∧ O.larger ⊆ ball (fun j => ((Fin.append b r) j : ℂ)) ρ := by
  obtain ⟨ρ, hρ⟩ := (Metric.isBounded_iff_subset_ball (fun j => ((Fin.append b r) j : ℂ))).mp
    (O.larger_compact_closure.isBounded.subset subset_closure)
  exact ⟨max ρ 1, lt_of_lt_of_le one_pos (le_max_right _ _), hρ.trans (ball_subset_ball (le_max_left _ _))⟩

theorem tubeRoom_facts (ρ : ℝ) (hρ : 0 < ρ) :
    RoomFacts (Fin.append b r) (ball (fun j => ((Fin.append b r) j : ℂ)) ρ)
      (ball (fun j => ((Fin.append b r) j : ℂ)) (ρ + 2 * (2 * ρ + 2))) (2 * ρ + 2) := by
  set g : ComplexSpace (n + q) := fun j => ((Fin.append b r) j : ℂ)
  refine ⟨isOpen_ball, isOpen_ball, convex_ball _ _, convex_ball _ _, mem_ball_self hρ,
    (isCompact_closedBall g ρ).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall,
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith)), by linarith, ?_,
    (isCompact_closedBall g _).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall⟩
  intro x hx y hy
  have hx' : dist x g ≤ ρ := mem_closedBall.mp (closure_ball_subset_closedBall hx)
  have hy' : dist y x < 2 * ρ + 2 := hy
  show dist y g < ρ + 2 * (2 * ρ + 2)
  linarith [dist_triangle y x g]

/-- A large ball about the extended germ whose passive coordinates on a given room stay within half its slack. -/
def tubeRoom (O : OrdinaryRoom (n + q) (Fin.append b r)) : OrdinaryRoom (n + q) (Fin.append b r) :=
  roomOfFacts _ _ _ (tubeRoom_facts (tube_radius O).choose (tube_radius O).choose_spec.1)

theorem tubeRoom_spec (O : OrdinaryRoom (n + q) (Fin.append b r)) {x : ComplexSpace (n + q)} (hx : x ∈ O.larger) :
    x ∈ (tubeRoom O).larger ∧ dist (passivePartC x) (fun j => (r j : ℂ)) < (tubeRoom O).slack / 2 := by
  have hρ := (tube_radius O).choose_spec
  set ρ := (tube_radius O).choose
  have hd : dist x (fun j => ((Fin.append b r) j : ℂ)) < ρ := hρ.2 hx
  refine ⟨?_, ?_⟩
  · show dist x _ < ρ + 2 * (2 * ρ + 2)
    linarith
  · show dist (passivePartC x) (fun j => (r j : ℂ)) < (2 * ρ + 2) / 2
    have h := dist_passivePart_le (fun j => ((Fin.append b r) j : ℂ)) x
    rw [passivePart_ofReal_append] at h
    linarith

/-! ### Working requests in a room and their tests -/

/-- The working request of a new request over an old one, in a given room. -/
abbrev roomRequest (r : Space q) (R : PacketRequest m (n + q) k (Fin.append b r)) (W : PacketRequest m n k b)
    (O : OrdinaryRoom (n + q) (Fin.append b r)) : PacketRequest m (n + q) k (Fin.append b r) :=
  (passiveWorkingRequest r R W).withRoom O

/-- The push of a new request asks only old words. -/
def WordsOver (R : PacketRequest m (n + q) k (Fin.append b r)) (W : PacketRequest m n k b) : Prop :=
  passivePushWords R.derivatives ⊆ W.derivatives

theorem wordsOver_of_refines {R : PacketRequest m (n + q) k (Fin.append b r)} {W : PacketRequest m n k b}
    (h : (passivePushRequest r R).Refines W) : WordsOver R W :=
  h.2.2.1

/-- The room lies over the old larger set. -/
def RoomOver (O : OrdinaryRoom (n + q) (Fin.append b r)) (W : PacketRequest m n k b) : Prop :=
  ∀ x ∈ O.larger, passiveOrdinaryProjection (𝕜 := ℂ) n q x ∈ W.ordinary.larger

theorem roomOver_cut (O : OrdinaryRoom (n + q) (Fin.append b r)) (W : PacketRequest m n k b) :
    RoomOver (cutRoom O W.ordinary) W :=
  fun _ hx => hx.2

section Push

variable {R : PacketRequest m (n + q) k (Fin.append b r)} {W : PacketRequest m n k b}
  {O : OrdinaryRoom (n + q) (Fin.append b r)}

/-- The projection of a test of a working request in a room over the old larger set. -/
def cutPushTest (hO : RoomOver O W) (T : PacketTest F (n + q) (Fin.append b r) (roomRequest r R W O)) :
    PacketTest F n b W where
  path := T.path
  ordinary := passivePushOrdinary (k := k) T.ordinary
  workingAnchor := T.workingAnchor
  working_anchor_after_tuning := T.working_anchor_after_tuning
  geometry := T.geometry
  geometry_order := T.geometry_order
  side_weight_guard := T.side_weight_guard
  join_epsilon_guard := T.join_epsilon_guard
  full_ordinary_range sign j z hz hcut :=
    ⟨(T.full_ordinary_range sign j z hz hcut).1, hO _ (T.full_ordinary_range sign j z hz hcut).2⟩
  backstep_room := T.backstep_room
  path_backstep := T.path_backstep
  geometry_backstep := T.geometry_backstep

theorem cutPushTest_input (hO : RoomOver O W) (T : PacketTest F (n + q) (Fin.append b r) (roomRequest r R W O))
    (z : ℂ) : passiveInputProjection (𝕜 := ℂ) n q k (T.input z) = (cutPushTest hO T).input z :=
  (passivePushFacts n q k).2.2.1 _ _

/-- The projection of a family of a working request in a room over the old larger set. -/
def cutPushFamily (hO : RoomOver O W) {ι : Type} (A : ControlledPacketTests F (Fin.append b r) (roomRequest r R W O) ι) :
    ControlledPacketTests F b W ι where
  test i := cutPushTest hO (A.test i)
  ordinary_forward_strip := A.ordinary_forward_strip
  ordinary_room_width := A.ordinary_room_width
  anchorFloor := A.anchorFloor
  anchor_floor := A.anchor_floor
  startFloor := A.startFloor
  start_floor := A.start_floor
  polylogBound := A.polylogBound
  polylog_bound := A.polylog_bound
  bufferBound := A.bufferBound
  buffer_bound := A.buffer_bound
  free_rules := A.free_rules
  cap_control := A.cap_control
  commonBound := A.commonBound
  commonBound_positive := A.commonBound_positive
  smallJets := A.smallJets
  threshold := A.threshold
  logarithm_comparisons := A.logarithm_comparisons
  speed_comparisons := A.speed_comparisons
  gap_comparisons := A.gap_comparisons
  speed_gap_comparisons := A.speed_gap_comparisons
  comparisons_diverge := A.comparisons_diverge
  ordinary_jet_bound i j a := A.ordinary_jet_bound i (Fin.castAdd q j) a
  positive_jet_small L i j a := A.positive_jet_small L i (Fin.castAdd q j) a
  backgroundControl := A.backgroundControl
  background_domain := A.background_domain
  background_value := A.background_value
  background_reference := A.background_reference
  background_bound := A.background_bound
  geometry_bound := A.geometry_bound
  geometry_error := A.geometry_error
  geometry_error_bound := A.geometry_error_bound
  individual_return U hU hb i :=
    A.individual_return _ ((passivePushFacts n q k).2.1 b r U hU hb).1
      ((passivePushFacts n q k).2.1 b r U hU hb).2 i
  ordinary_room_growth :=
    OrdinaryRoomGrowth.of_deriv_le A.ordinary_room_growth (fun i => cutPushTest hO (A.test i))
      A.threshold id A.bufferBound A.buffer_bound 1 0 zero_le_one le_rfl
      (fun _ _ _ _ hz _ => hz) (fun _ _ _ _ _ h => h)
      (fun i sign j z hz _ _ => by
        rw [one_mul, add_zero]
        exact passiveOrdinaryProjection_deriv_le (A.test i).ordinary z
          ((A.test i).room_ordinary_range hz).1)
      (fun _ _ _ _ _ _ => le_rfl) (fun _ => le_rfl)
  ordinary_room_drift :=
    OrdinaryRoomDrift.of_le A.ordinary_room_drift (fun i => cutPushTest hO (A.test i)) id 1
      zero_le_one (fun _ _ _ _ hz _ => hz)
      (fun i _ _ z _ _ => (passiveOrdinaryProjection_drift_le ((A.test i).ordinary.value z)
        ((A.test i).ordinary.real_reference z.re)).trans (one_mul _).symm.le)
      (fun _ => le_rfl)
  ordinary_derivative_taylor := A.ordinary_derivative_taylor.coordinates
    (fun _ _ _ => Set.Subset.rfl) le_rfl (by
      intro i j
      refine Or.inl ⟨j.castAdd q, ?_, ?_⟩
      · funext z
        simp [cutPushTest, passivePushOrdinary, passiveOrdinaryProjection, coordinateSelector_apply]
      · funext u
        simp [cutPushTest, passivePushOrdinary, passiveOrdinaryProjection, coordinateSelector_apply])

end Push

/-! ### Lifted and pushed evaluations -/

section Evaluations

variable {P : RealPacketField Tag F n b} {R : PacketRequest m (n + q) k (Fin.append b r)}
  {W : PacketRequest m n k b} {O : OrdinaryRoom (n + q) (Fin.append b r)} (hO : RoomOver O W)
  {T : PacketTest F (n + q) (Fin.append b r) (roomRequest r R W O)}

/-- An old evaluation along the projected test is an evaluation of the extended core along the test. -/
def liftEvaluation (E : PacketEvaluation P.core (cutPushTest hO T)) : PacketEvaluation (passiveCore P q r) T where
  domain := E.domain
  domain_open := E.domain_open
  raw sign α := passiveLiftLifted (cutPushTest_input hO T) (E.raw sign α)
  coverageThreshold := E.coverageThreshold
  coverage_ready := E.coverage_ready
  requested_band := E.requested_band
  lift := E.lift
  root_lifts := E.root_lifts
  raw_lift := E.raw_lift
  background sign j l := passiveLiftLifted (cutPushTest_input hO T) (E.background sign j l)
  logarithm sign j l := passiveLiftLifted (cutPushTest_input hO T) (E.logarithm sign j l)
  background_lift := E.background_lift
  logarithm_lift := E.logarithm_lift
  background_identity sign j l z hz :=
    ((passivePushFacts n q k).2.2.2.2.2.1 _ z).trans (E.background_identity sign j l z hz)
  logarithm_identity sign j l z hz :=
    ((passivePushFacts n q k).2.2.2.2.2.1 _ z).trans (E.logarithm_identity sign j l z hz)
  backgroundRawDomain := E.backgroundRawDomain
  backgroundRawDomain_open := E.backgroundRawDomain_open
  backgroundRaw l sign α := passiveLiftLifted (cutPushTest_input hO T) (E.backgroundRaw l sign α)
  backgroundRaw_lift := E.backgroundRaw_lift
  terminalLift := E.terminalLift
  raw_terminal_lift := E.raw_terminal_lift
  backgroundRaw_terminal_lift := E.backgroundRaw_terminal_lift
  background_zero_prefix := E.background_zero_prefix
  background_zero_value l sign j word z hz :=
    (passivePushFacts n q k).2.2.2.2.2.2.1 _ _ z (fun v => E.background_zero_value l sign j v z hz) word
  requested_domains := E.requested_domains
  cutoffDomain := E.cutoffDomain
  cutoff c := passiveLiftLifted (cutPushTest_input hO T) (E.cutoff c)

/-- The retained determinations of a seed of the extended core, carried to the old core along the projected test. -/
def cutPushFlagEvaluation (E : PacketFlagEvaluation (passiveCore P q r) T) :
    PacketFlagEvaluation P.core (cutPushTest hO T) where
  lift := E.lift
  root_lifts := E.root_lifts
  background sign j l := passivePushLifted (cutPushTest_input hO T) (E.background sign j l)
  logarithm sign j l := passivePushLifted (cutPushTest_input hO T) (E.logarithm sign j l)
  background_lift := E.background_lift
  logarithm_lift := E.logarithm_lift
  background_identity := E.background_identity
  logarithm_identity := E.logarithm_identity
  cutoffDomain := E.cutoffDomain
  cutoff c := passivePushLifted (cutPushTest_input hO T) (E.cutoff c)

end Evaluations

/-! ### Families as passive lifts of their projections -/

section Lift

variable {R : PacketRequest m (n + q) k (Fin.append b r)} {W : PacketRequest m n k b}
  {O : OrdinaryRoom (n + q) (Fin.append b r)}

theorem mem_tube_working (hO : RoomOver O W) {x : ComplexSpace (n + q)} (hx : x ∈ O.larger) :
    x ∈ (passiveWorkingRequest r (R.withRoom (tubeRoom O)) W).ordinary.larger :=
  ⟨(tubeRoom_spec O hx).1, hO x hx, (tubeRoom_spec O hx).2⟩

/-- A family of a working request in a room over the old larger set is, in the large tube room, the passive lift of
its projection. -/
def libraryLift (hO : RoomOver O W) (hW : WordsOver R W) {ι : Type}
    (A : ControlledPacketTests F (Fin.append b r) (roomRequest r R W O) ι) :
    PassiveFamilyLift r (cutPushFamily hO A) (R.withRoom (tubeRoom O)) where
  lift i :=
    { ordinary := (A.test i).ordinary
      anchor := (A.test i).workingAnchor
      anchor_eq := rfl
      range := fun _ _ _ hz =>
        ⟨((A.test i).room_ordinary_range hz).1, mem_tube_working hO ((A.test i).room_ordinary_range hz).2⟩
      start_le := (A.test i).backstep_room
      value_eq := fun _ => rfl }
  bound := A.commonBound
  bound_ge := le_rfl
  modulus := A.smallJets
  modulus_ge := fun _ _ => le_rfl
  jet_bound := A.ordinary_jet_bound
  jet_small := A.positive_jet_small
  returns := A.individual_return
  words_le v hv := hW (((passiveWordFacts n q k).2.1 R.derivatives v).2 hv)
  forward_strip i z hz := A.ordinary_forward_strip i z hz (by rw [← (A.test i).geometry_backstep]; exact hz.le)
  room_width := A.ordinary_room_width
  growth := A.ordinary_room_growth
  drift := A.ordinary_room_drift
  ordinaryTaylor := A.ordinary_derivative_taylor

end Lift

#print axioms cutRoom
#print axioms tubeRoom
#print axioms cutPushFamily
#print axioms liftEvaluation
#print axioms cutPushFlagEvaluation
#print axioms wordsOver_of_refines
#print axioms libraryLift

end Hilbert16.CleanRoom.PassiveLaw
