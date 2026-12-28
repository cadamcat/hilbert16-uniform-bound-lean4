import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ColumnJets
import Hilbert16.CleanRoom.Calculus.LevelThreshold
import Hilbert16.CleanRoom.Calculus.NativeContourAtCut
import Hilbert16.CleanRoom.Calculus.OwnPathEstimates
import Hilbert16.CleanRoom.Calculus.PreparedNativeContour
import Hilbert16.CleanRoom.Calculus.PreparedNativeContourThresholds
import Hilbert16.CleanRoom.Calculus.PreparedPersistentRateThreshold
import Hilbert16.CleanRoom.Calculus.SmallerSideRooms
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialPointReads
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.TunedTrialColumn
import Hilbert16.RequestRooms.AngularRooms
/-! # Tests of side power two on the paths of a controlled family

Beyond one common threshold every member whose side power exceeds an outer one has a second test: the same free
path, ordinary function, side weight and join angles, the Taylor extension of the same real background, and side
power two. Its rooms lie inside the rooms of the member.
Source: `02-flags.tex:338–364,581–697,729–774,793–835`; `03-separation.tex:91–147`;
`04-calculus.tex:46–77,675–687,795–812`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply Hilbert16.PackageProofs.PathEstimates
open scoped Topology

variable {Tag : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n₀ b₀} {R : PacketRequest m n k b} {ι : Type}

/-- A test of side power two on the path of a member, inside the rooms of the member.
Source: `02-flags.tex:581–634,729–774`; `03-separation.tex:114–147`; `04-calculus.tex:46–77,795–812`. -/
structure LoweredTest (A : ControlledPacketTests F b R ι) (i : ι) (p : AngularParameters m) (K : ℝ) (power : ℕ)
    (error : VanishingModulus) (s : ℝ) (T : PacketTest F n b R) : Prop where
  path : T.path = wholePath A i
  ordinary : T.ordinary = (A.test i).ordinary
  start : T.geometry.commonStart = s
  contained : ∀ sign j z, z ∈ (T.geometry.room sign j).domain →
    |z.im| ≤ 1 ∧ ∃ sign' j', z ∈ ((A.test i).geometry.room sign' j').domain
  angular : T.InAngularRoomsAt p
  side_power : T.geometry.sidePower = 2
  constant_ge : 1 ≤ T.geometry.constant
  constant_le : T.geometry.constant ≤ K
  power_le : T.geometry.polylogPower ≤ power
  buffer_eq : T.geometry.bufferPower = 8
  error_eq : T.geometry.error = error
  background : ∀ sign j z l, (T.geometry.determination sign j).background z l =
    realTaylor R.taylorOrder (fun t => ((A.test i).path.referenceBackground t l : ℂ)) z.re z.im

/-- One common threshold gives the tests of side power two over all members of larger side power, from any start at
which the threshold is paid from then on.
Source: `02-flags.tex:581–697,729–774,793–835`; `03-separation.tex:91–147`; `04-calculus.tex:46–77,795–812`. -/
theorem controlledFamily_loweredTests_atParameters (anchors : PacketRegimeWitness C)
    (A : ControlledPacketTests F b R ι)
    (order : 2 ≤ R.jetOrder) (taylor : 7 ≤ R.taylorOrder)
    (tuned : ∀ i, TunedFreeRules (A.test i).path) {p : AngularParameters m}
    (side : ∀ i, (A.test i).geometry.sideWeight ≤ p.side)
    (join : ∀ i j, (A.test i).geometry.epsilon j ≤ p.epsilon j)
    (cap : ∀ j, p.epsilon j ≤ R.maximumJoinEpsilon j) {outer : ℝ} (outer2 : 2 < outer) :
    ∃ (H : RateThreshold m) (K : ℝ) (power : ℕ) (error : VanishingModulus), CommonFar A H ∧
      ∀ i s, (A.test i).workingAnchor - R.backstep ≤ s → (∀ u, s < u → H.Ready (A.test i).path u) →
        outer < (A.test i).geometry.sidePower → ∃ T, LoweredTest A i p K power error s T := by
  classical
  by_cases member : ∃ i, outer < (A.test i).geometry.sidePower
  swap
  · exact ⟨⟨[]⟩, 0, 0, A.geometry_error, fun e h => absurd h List.not_mem_nil,
      fun i _ _ _ large => (member ⟨i, large⟩).elim⟩
  obtain ⟨i₀, _⟩ := member
  have M0 := A.commonBound_positive
  have weight2 : 2 ≤ p.side := (A.test i₀).geometry.sideWeight_large.trans (side i₀)
  have join0 (j : Fin m) : 0 < p.epsilon j := (A.test i₀).geometry.epsilon_positive j |>.trans_le (join i₀ j)
  obtain ⟨minimum, minPositive, minSmall, minJoin⟩ := nativeContour_joinFloor p.epsilon join0
  obtain ⟨H₁, clock, C₁, power, error₁, exceptional, common₁, C₁0, estimates⟩ :=
    controlledFamily_ownPathEstimates anchors A order (by omega) tuned (R.jetOrder + R.taylorOrder)
      (max_le le_rfl (by omega))
  obtain ⟨floor, contour⟩ := nativeContour_at_cut m C₁0.le weight2 minPositive minSmall le_rfl
    (show (2 : ℝ) ≤ 4 by norm_num) power p.epsilon minJoin
  obtain ⟨H₂, gap, common₂, numerical⟩ :=
    controlledFamily_preparedContourThresholds anchors A M0 C₁0.le power floor
  let error := nativeContourError error₁ (exceptional 8) gap
  obtain ⟨errorClock, errors⟩ : ∃ c : ℝ, ∀ u, c ≤ u → error₁.value u ≤ 1 / 100 ∧ error.value u ≤ 1 / 100 := by
    have h₁ := error₁.tends_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100))
    have h₂ := error.tends_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100))
    obtain ⟨c, h⟩ := eventually_atTop.mp (h₁.and h₂)
    exact ⟨c, fun u hu => ⟨(h u hu).1.le, (h u hu).2.le⟩⟩
  obtain ⟨H₃, common₃, clocks⟩ := exists_commonFar_clock A (max clock errorClock)
  obtain ⟨H₄, common₄, inside⟩ :=
    controlledFamily_smallerRooms_onRay A taylor (zero_le_two.trans weight2) outer2 p.epsilon
  refine ⟨⟨(H₁.comparisons ++ H₂.comparisons) ++ (H₃.comparisons ++ H₄.comparisons)⟩, C₁ + 104, power, error,
    (common₁.append common₂).append (common₃.append common₄), fun i s cut ready large => ?_⟩
  have all (u : ℝ) (hu : s < u) : (H₁.Ready (A.test i).path u ∧ H₂.Ready (A.test i).path u) ∧
      H₃.Ready (A.test i).path u ∧ H₄.Ready (A.test i).path u := by
    have h := (RateThreshold.ready_append ⟨H₁.comparisons ++ H₂.comparisons⟩ ⟨H₃.comparisons ++ H₄.comparisons⟩).mp
      (ready u hu)
    exact ⟨(RateThreshold.ready_append H₁ H₂).mp h.1, (RateThreshold.ready_append H₃ H₄).mp h.2⟩
  have cutAt (u : ℝ) (hu : s < u) : (A.test i).workingAnchor - R.backstep < u := cut.trans_lt hu
  have startS : (wholePath A i).start ≤ s := (A.test i).path_backstep.trans cut
  have clockAt (u : ℝ) (hu : s < u) : max clock errorClock ≤ u := clocks i u (cutAt u hu) (all u hu).2.1
  have clockS : clock ≤ s := by
    by_contra h
    have := (le_max_left clock errorClock).trans (clockAt ((s + clock) / 2) (by linarith))
    linarith
  obtain ⟨L, const, poly, err, exc⟩ := estimates i s cut clockS fun u hu => (all u hu).1.1
  have pay (u : ℝ) (hu : s < u) := numerical i (wholePath A i) u (cutAt u hu) (all u hu).1.2 (startS.trans_lt hu) rfl
    (wholePath_runsAt A le_rfl i (cutAt u hu)).value
  obtain ⟨G, start, determination, weight, sidePower, epsilon, constant, errorG, jets, polylog, buffer, widths, lowest⟩ :=
    contour L const.le poly.le startS
      (fun r j positive leading => ((A.test i).geometry.dependency_dominance r j positive leading).trans (side i))
      (fun u hu => err.symm ▸ (errors u ((le_max_right _ _).trans (clockAt u hu))).1)
      (fun u hu j => ((pay u hu).1 j).1) (fun u hu j l ordered => ((pay u hu).2 j l ordered).1)
      (fun _ _ => mem_univ _) gap (fun u hu j l ordered => ((pay u hu).2 j l ordered).2)
  have errorEq : G.error = error := by rw [errorG, err, exc]
  have later : (A.test i).geometry.commonStart ≤ G.commonStart := by
    rw [start, (A.test i).geometry_backstep]; exact cut
  have barrier (sign : Bool) (j : Fin m) (u : ℝ) (_ : (A.test i).geometry.commonStart < u) :
      let z := atHeight sign u (((A.test i).geometry.room sign j).side u)
      z ∈ (G.room sign j).domain →
        (G.determination sign j).barrier j (A.test i).geometry.sideWeight 2 z =
          (taylorDetermination A i).barrier j (A.test i).geometry.sideWeight 2 z := by
    dsimp only
    intro _
    rw [determination]
  have contained (sign : Bool) (j : Fin m) (z : ℂ) (hz : z ∈ (G.room sign j).domain) :
      |z.im| ≤ 1 ∧ ∃ sign' j', z ∈ ((A.test i).geometry.room sign' j').domain := by
    have past : s < z.re := by rw [← start, ← G.common_start sign j]; exact hz.1
    have tame : G.error.value z.re ≤ 1 / 100 := by
      rw [errorEq]; exact (errors z.re ((le_max_right _ _).trans (clockAt _ past))).2
    refine ⟨?_, inside i G (fun _ _ _ => rfl) (fun _ _ _ => rfl) barrier
      (by rw [weight]; exact side i) weight.le sidePower large
      (by rw [constant]; linarith) buffer
      (join i) later
      (fun σ l u hu => widths σ l u (start ▸ hu)) (fun σ l zero u hu => lowest σ l zero u (start ▸ hu))
      sign j z hz (all _ past).2.2 tame⟩
    have rate := ((pay z.re past).1 j).2
    refine (AngularGeometry.room_height_le G hz tame).trans ?_
    rw [div_le_one (by linarith)]
    linarith
  let T : PacketTest F n b R := {
    path := wholePath A i
    ordinary := (A.test i).ordinary
    workingAnchor := s + R.backstep
    working_anchor_after_tuning := by
      have := (A.test i).working_anchor_after_tuning
      change (A.test i).path.anchor ≤ _
      linarith
    geometry := G
    geometry_order := jets.ge
    side_weight_guard := by rw [weight]; exact (A.test i).side_weight_guard.trans (side i)
    join_epsilon_guard := fun j => by rw [epsilon]; exact cap j
    full_ordinary_range := fun sign j z hz _ => by
      obtain ⟨_, sign', j', old⟩ := contained sign j z hz
      exact (A.test i).room_ordinary_range old
    backstep_room := by rw [add_sub_cancel_right]; exact (A.test i).backstep_room.trans cut
    path_backstep := by rw [add_sub_cancel_right]; exact startS
    geometry_backstep := by rw [add_sub_cancel_right]; exact start }
  refine ⟨T, rfl, rfl, start, contained, ⟨fun j => congrFun epsilon j, weight, fun sign j u hu => ?_, ?_,
    fun sign j zero u hu => ?_⟩, sidePower, by rw [constant]; linarith,
    constant.le, polylog.le, buffer, errorEq, fun sign j z l => ?_⟩
  · exact widths sign j u (start ▸ (G.common_start sign j).symm.trans_lt hu)
  · change G.sidePower + 2 ≤ G.bufferPower
    rw [sidePower, buffer]
    norm_num
  · exact lowest sign j zero u (start ▸ (G.common_start sign j).symm.trans_lt hu)
  · change (G.determination sign j).background z l = _
    rw [determination]
    exact taylorDetermination_background A i z l

/-- The common parameters of the original rooms can be kept when lowering
the side power. -/
theorem controlledFamily_loweredTests (anchors : PacketRegimeWitness C) (A : ControlledPacketTests F b R ι)
    (order : 2 ≤ R.jetOrder) (taylor : 7 ≤ R.taylorOrder)
    (tuned : ∀ i, TunedFreeRules (A.test i).path) {p : AngularParameters m}
    (angular : ∀ i, (A.test i).InAngularRoomsAt p) {outer : ℝ} (outer2 : 2 < outer) :
    ∃ (H : RateThreshold m) (K : ℝ) (power : ℕ) (error : VanishingModulus), CommonFar A H ∧
      ∀ i s, (A.test i).workingAnchor - R.backstep ≤ s → (∀ u, s < u → H.Ready (A.test i).path u) →
        outer < (A.test i).geometry.sidePower → ∃ T, LoweredTest A i p K power error s T := by
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨⟨[]⟩, 0, 0, A.geometry_error, fun _ h => absurd h List.not_mem_nil,
      fun i => isEmptyElim i⟩
  | inr h =>
    obtain ⟨i₀⟩ := h
    exact controlledFamily_loweredTests_atParameters anchors A order taylor tuned (p := p)
      (fun i => (angular i).2.1.le) (fun i j => ((angular i).1 j).le)
      (fun j => ((angular i₀).1 j).symm.le.trans ((A.test i₀).join_epsilon_guard j)) outer2

#print axioms controlledFamily_loweredTests_atParameters
#print axioms controlledFamily_loweredTests

end Hilbert16.CleanRoom
