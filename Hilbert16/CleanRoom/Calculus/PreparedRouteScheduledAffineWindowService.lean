import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AffineListed
import Hilbert16.CleanRoom.AffineServed
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.PreparedChartWindowService
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.StripFamily
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowFrameMembers
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.PassiveServed
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
import Hilbert16.OrdinaryPacketPackages.Affine.Rooms
import Hilbert16.OrdinaryPacketPackages.Affine.Tests
import Hilbert16.RequestRooms.AngularRooms
/-! # Chart window service under an affine ordinary change -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.AffineListed

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OrdinaryPacketPackages
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.PassiveLaw Hilbert16.InversePackets.DatumEstimates
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b c : Space n} (L : Space n ≃L[ℝ] Space n)

theorem _root_.Hilbert16.CleanRoom.StripTests.SlowAbout.affineHalf {ι : Type} {O : StripTests n c ι}
    {anchor start : ι → ℝ} (h : O.SlowAbout anchor start) : (O.affineHalf (b := b) L).SlowAbout anchor start := by
  intro R a positive
  obtain ⟨small, bound⟩ := h R a positive
  refine ⟨scaleModulus small (inverseBound L.symm) (inverseBound_pos L.symm).le, fun i j u hu near => ?_⟩
  change ‖realJet a (fun v => (affineOrdinaryMap b c L (O.reference i v) j : ℂ)) u‖ ≤ _
  rw [realJet_stripAffine L O i j positive u]
  exact sum_coeff_le L.symm j (fun l => bound i l u hu near) (small.nonnegative u)

section Trials

variable {K : PacketCore Tag F n b} {near : Set (ComplexSpace n)} {order n₁ : ℕ} {b₁ : Space n₁}
  {R₁ : PacketRequest m n₁ k b₁} {ι : Type} {A : ControlledPacketTests F b₁ R₁ ι}

/-- Trials of the affine chart carried to trials of the old chart, on half their strip. -/
def _root_.Hilbert16.CleanRoom.WindowFrameTrials.affineHalf (X : WindowFrameTrials (affineCore b c L K) near order A) :
    WindowFrameTrials K (complexAffineOrdinary b c L '' near) order A where
  tests := X.tests.affineHalf L
  box := complexAffineOrdinary b c L '' X.box
  box_compact := X.box_compact.image (complexAffineOrdinary_continuous b c L)
  box_near := image_mono X.box_near
  range i := fun _ hz => mem_image_of_mem _ (X.range i (interpolationStrip_half X.tests.width_positive hz))
  sign := X.sign
  band := X.band
  point := X.point
  usable := X.usable
  upward := X.upward
  start := X.start
  start_before := X.start_before
  start_after := X.start_after
  tests_started := X.tests_started
  slow := X.slow.affineHalf L
  real_room i t ht := by
    have h := X.real_room i t ht
    change affinePacketInput k b c L (freePathInput (A.test i).path (X.tests.reference i) t) ∈ K.realDomain at h
    rw [freePathInput_affine] at h
    exact h
  background_jets i l a ha := by
    have h := X.background_jets i l a ha
    have e : ∀ t, affinePacketInput k b c L (freePathInput (A.test i).path (X.tests.reference i) t) =
        freePathInput (A.test i).path ((X.tests.affineHalf L).reference i) t :=
      fun t => freePathInput_affine L _ _ t
    change realJet a (fun t => (K.realBackgroundFunction (affinePacketInput k b c L
      (freePathInput (A.test i).path (X.tests.reference i) t)) l : ℂ)) (X.point i).re = _ at h
    simp only [e] at h
    exact h

theorem _root_.Hilbert16.CleanRoom.WindowFrameTrials.affineHalf_input
    (X : WindowFrameTrials (affineCore b c L K) near order A) (i : ι) :
    complexAffinePacketInput k b c L (X.input i) = (X.affineHalf L).input i := by
  change complexAffinePacketInput k b c L
    (Fin.append (X.tests.value i (X.point i)) fun l => Complex.exp ((A.test i).path.freeLog (X.point i) l)) = _
  exact complexAffinePacketInput_append b c L _ _

variable {X : WindowFrameTrials (affineCore b c L K) near order A}

/-- A trial which leads its start at the threshold with the rate and gap comparisons of the reference family added
leads it at the threshold, carried. -/
theorem windowLeadsBy_affineHalf {far : RateThreshold m} {step : ℝ} {i : ι}
    (h : X.LeadsBy ⟨far.comparisons ++ (rateGapThreshold A).comparisons⟩ step i) :
    (X.affineHalf L).LeadsBy far step i := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, ready_append_left h2, ready_append_left h3, h4.affineHalf L, fun t ht => ?_⟩
  have h := h5 t ht
  change affinePacketInput k b c L (freePathInput (A.test i).path (X.tests.reference i) t) ∈ K.realDomain at h
  rw [freePathInput_affine] at h
  exact h

theorem windowServedWith_affineHalf {far : RateThreshold m} {lead : ℝ} {i : ι}
    (h : X.ServedWith ⟨far.comparisons ++ (rateGapThreshold A).comparisons⟩ lead i) :
    (X.affineHalf L).ServedWith far lead i := by
  obtain ⟨ready, early | ⟨step, longer, leads⟩⟩ := h
  · exact ⟨ready_append_left ready, Or.inl ⟨early.1, ready_append_left early.2.1, early.2.2⟩⟩
  · exact ⟨ready_append_left ready, Or.inr ⟨step, longer, windowLeadsBy_affineHalf L leads⟩⟩

end Trials

section Members

variable {K : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ}
  {W : PacketRequest m n k c} {near : Set (ComplexSpace n)} {order n₁ : ℕ}
  {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι κ : Type} {A : ControlledPacketTests F b₁ R₁ ι}
  {X : WindowFrameTrials (affineCore b c L K) near order A} {index : κ → ι}

/-- The rooms of an old serving of the carried trials lie in the half strips. -/
theorem affine_window_room_half (S : WindowFrameServing K mark power (pushRequest b c L W) ((X.affineHalf L).reindex index))
    (a : κ) {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ ((S.actual.test a).geometry.room sign j).domain) :
    z ∈ interpolationStrip (X.tests.width / 2) := by
  have h := ((S.actual.test a).full_ordinary_range sign j z hz ((S.actual.test a).cut_lt_re_of_mem_room hz).le).1
  rw [S.ordinary a] at h
  exact h

theorem affine_window_room_range (S : WindowFrameServing K mark power (pushRequest b c L W) ((X.affineHalf L).reindex index))
    (hlarger : X.box ⊆ W.ordinary.larger) (a : κ) :
    ∀ sign j z, z ∈ ((S.actual.test a).geometry.room sign j).domain →
      z ∈ (X.tests.test W.jetOrder (index a)).domain ∧
        (X.tests.test W.jetOrder (index a)).value z ∈ W.ordinary.larger := by
  intro sign j z hz
  have hz' : z ∈ interpolationStrip X.tests.width :=
    interpolationStrip_half X.tests.width_positive (affine_window_room_half L S a hz)
  refine ⟨?_, ?_⟩
  · rw [X.tests.test_domain]
    exact hz'
  · rw [X.tests.test_value]
    exact hlarger (X.range (index a) hz')

theorem affine_window_room_start (S : WindowFrameServing K mark power (pushRequest b c L W) ((X.affineHalf L).reindex index))
    (a : κ) : (X.tests.test W.jetOrder (index a)).start ≤ (S.actual.test a).workingAnchor - W.backstep := by
  rw [X.tests.test_start]
  exact (X.tests_started (index a)).trans ((S.started a).trans_eq (S.actual.test a).geometry_backstep)

theorem affine_window_room_value (S : WindowFrameServing K mark power (pushRequest b c L W) ((X.affineHalf L).reindex index))
    (a : κ) (z : ℂ) :
    complexAffineOrdinary b c L ((X.tests.test W.jetOrder (index a)).value z) =
      (S.actual.test a).ordinary.value z :=
  (congrArg (fun T => OrdinaryTest.value T z) (S.ordinary a)).symm

theorem affine_window_room_reference
    (S : WindowFrameServing K mark power (pushRequest b c L W) ((X.affineHalf L).reindex index)) (a : κ) (u : ℝ) :
    affineOrdinaryMap b c L ((X.tests.test W.jetOrder (index a)).real_reference u) =
      (S.actual.test a).ordinary.real_reference u :=
  (congrArg (fun T => OrdinaryTest.real_reference T u) (S.ordinary a)).symm

/-- A member of a serving of the affine chart at a selected trial, from the member of an old serving of the carried
trials, keeping its path, geometry, backgrounds and constants with the new strip test. -/
def affineWindowMember (S : WindowFrameServing K mark power (pushRequest b c L W) ((X.affineHalf L).reindex index))
    (hlarger : X.box ⊆ W.ordinary.larger) {p : AngularParameters m}
    (hp : ∀ a, (S.actual.test a).InAngularRoomsAt p) (a : κ) :
    WindowFrameMember (affineCore b c L K) mark power W X (index a) p.side S.actual.commonBound S.actual.commonBound
      S.actual.polylogBound S.actual.geometry_error where
  test := affineMemberTest L (S.actual.test a) (X.tests.test W.jetOrder (index a)) (affine_window_room_range L S hlarger a)
    (affine_window_room_start L S a)
  evaluation := affineFlagEvaluation L (affine_window_room_value L S a) (S.seed a)
  background := S.actual.backgroundControl a
  ordinary := rfl
  free_log := S.free_log a
  anchor := S.anchor a
  rules := S.actual.free_rules a
  marks := S.marks a
  real := S.free_reference a
  started := S.started a
  before := S.before a
  values l := ⟨S.logarithm_eq a l, S.rate_eq a l⟩
  usable := S.usable a
  clear := S.clear a
  constant_le := S.actual.geometry_bound a
  power_le := S.actual.polylog_bound a
  buffer_le := S.buffers a
  error_le := S.actual.geometry_error_bound a
  side_power := S.side_power a
  epsilon_eq := S.joins a
  angular := ⟨fun j => congrFun (S.joins a) j, (hp a).2.1, (hp a).2.2.1, (hp a).2.2.2.1, (hp a).2.2.2.2⟩
  thin _ _ _ hz := affine_window_room_half L S a hz
  controls sign j l := ⟨S.actual.background_bound a sign j l, S.actual.background_reference a sign j l,
    fun z hz => ⟨S.actual.background_domain a sign j l ⟨hz, ((S.actual.test a).cut_lt_re_of_mem_room hz).le⟩,
      S.actual.background_value a sign j l hz⟩⟩
  references t ht := by
    have hs := affineMemberTest_source L (range := affine_window_room_range L S hlarger a)
      (start := affine_window_room_start L S a) (affine_window_room_reference L S a) t
    obtain ⟨h1, h2⟩ := S.references a t ht
    refine ⟨?_, ?_⟩
    · show affinePacketInput k b c L _ ∈ K.realDomain
      rw [hs]
      exact h1
    · show _ = K.realBackgroundFunction (affinePacketInput k b c L _)
      rw [hs]
      exact h2
  lift := S.lifts a
  real_lift sign t ht := by
    have hs := affineMemberTest_source L (range := affine_window_room_range L S hlarger a)
      (start := affine_window_room_start L S a) (affine_window_room_reference L S a) t
    show _ = K.realLift (affinePacketInput k b c L _)
    rw [hs]
    exact S.real_lift a sign t ht

/-- The own logarithm of the band of an affine trial grows at its input with the constant of the old serving times
the bound of the linear part. -/
theorem affine_window_grows (S : WindowFrameServing K mark power (pushRequest b c L W) ((X.affineHalf L).reindex index)) (a : κ)
    (ρ : RepresentativeAt ((affineCore b c L K).logarithm (X.sign (index a)) (X.band (index a)) (X.band (index a)))
      (mark (A.test (index a)).path.freeLog (X.sign (index a)) (X.band (index a))) (X.input (index a))) :
    GrowthAt F (((affineCore b c L K).logarithm (X.sign (index a)) (X.band (index a)) (X.band (index a))).value
      ρ.representative) (X.input (index a)) (X.band (index a)) (S.growth * affineInputBound L k)
      ((A.test (index a)).path.referenceLog (X.band (index a)) (X.point (index a)).re) := by
  have e : ((X.affineHalf L).reindex index).input a = complexAffinePacketInput k b c L (X.input (index a)) :=
    (X.affineHalf_input L (index a)).symm
  have g : GrowthAt F ((K.logarithm (X.sign (index a)) (X.band (index a)) (X.band (index a))).value
      ρ.representative) (((X.affineHalf L).reindex index).input a) (X.band (index a)) S.growth
      ((A.test (index a)).path.referenceLog (X.band (index a)) (X.point (index a)).re) :=
    S.grows a ⟨ρ.representative, by rw [e]; exact ρ.contains, ρ.same_lift⟩
  rw [e] at g
  have hf : 0 ≤ (A.test (index a)).path.referenceLog (X.band (index a)) (X.point (index a)).re :=
    (lt_trans zero_lt_one ((A.test (index a)).geometry.reference_positive (X.sign (index a)) (X.band (index a))
      (X.band (index a)) _ (X.usable (index a)).1.1)).le
  exact growthAt_affine L S.growth_pos.le hf g

end Members

section Rooms

variable {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ} {power : ℝ}

theorem windowServesRoomsAt_affine {K : PacketCore Tag F n b} {near : Set (ComplexSpace n)} {depth : RayDepth K}
    {jets : ℕ} {W : PacketRequest m n k c} {side lead : ℝ}
    (h : WindowServesRoomsAt K mark order power near depth jets (pushRequest b c L W) side lead) :
    WindowServesRoomsAt (affineCore b c L K) mark order power (complexAffineOrdinary b c L ⁻¹' near)
      (affineDepth L depth) jets W side lead := by
  intro n₁ b₁ R₁ ι A hside hjoin hjet htaylor hrooms hexplicit inner hinner hpower near' X hnear hlarger hanchor
  obtain ⟨far, hfar, D, hD, hserve⟩ := h A hside hjoin hjet htaylor hrooms hexplicit inner hinner hpower
    (X.affineHalf L) (by rintro _ ⟨y, hy, rfl⟩; exact hnear hy)
    (by
      rintro _ ⟨y, hy, rfl⟩
      change complexAffineOrdinary c b L.symm (complexAffineOrdinary b c L y) ∈ W.ordinary.larger
      rw [complexAffineOrdinary_left_inv]
      exact hlarger hy)
    hanchor
  refine ⟨⟨far.comparisons ++ (rateGapThreshold A).comparisons⟩, fun e he => ?_, D, hD, fun κ index hserved => ?_⟩
  · rcases List.mem_append.mp he with he | he
    · exact hfar e he
    · exact (rateGapThreshold_shape A he).1
  obtain ⟨S, hbounds, hstart, hlead⟩ := hserve κ index (fun a => windowServedWith_affineHalf L (far := far) (hserved a))
  obtain ⟨p, hside', hp⟩ := S.angular
  obtain ⟨Sv, hSv⟩ := WindowFrameServing.exists_ofMembers X index hside' S.actual.commonBound_positive
    (affineWindowMember L S hlarger hp) (fun a => ready_append_right (hserved a).1) (S.growth * affineInputBound L k)
    (mul_pos S.growth_pos (lt_of_lt_of_le zero_lt_one (one_le_affineInputBound L k)))
    (fun a ρ => affine_window_grows L S a ρ)
  have hsource (a : κ) (u : ℝ) : affinePacketInput k b c L
      (packetRealSourcePath (affineWindowMember L S hlarger hp a).test u) = packetRealSourcePath (S.actual.test a) u :=
    affineMemberTest_source L (range := affine_window_room_range L S hlarger a) (start := affine_window_room_start L S a)
      (affine_window_room_reference L S a) u
  refine ⟨Sv, ⟨fun a => ?_, fun a => ?_, fun a u hu => ?_, fun a sign j hj u hu => ?_⟩, fun a => ?_,
    fun step hs a hl => ?_⟩
  · rw [hSv a]
    exact hbounds.weight a
  · rw [hSv a]
    exact hbounds.buffer a
  · rw [hSv a] at hu ⊢
    show 0 < depth.value (S.actual.test a).path.freeLog u
      (affinePacketInput k b c L (packetRealSourcePath (affineWindowMember L S hlarger hp a).test u))
    rw [hsource a u]
    exact hbounds.positive a u hu
  · rw [hSv a] at hu ⊢
    show ((S.actual.test a).geometry.room sign j).lower u ≤ -(min (1 / (S.actual.test a).path.rate j u)
      (depth.value (S.actual.test a).path.freeLog u
        (affinePacketInput k b c L (packetRealSourcePath (affineWindowMember L S hlarger hp a).test u))) / D)
    rw [hsource a u]
    exact hbounds.first a sign j hj u hu
  · rw [hSv a]
    exact hstart a
  · rw [hSv a]
    exact hlead step hs a (windowLeadsBy_affineHalf L (far := far) hl)

theorem windowServesRoomsWith_affine {K : PacketCore Tag F n b} {near : Set (ComplexSpace n)} {depth : RayDepth K}
    {jets : ℕ} {W : PacketRequest m n k c}
    (h : WindowServesRoomsWith K mark order power near depth jets (pushRequest b c L W)) :
    WindowServesRoomsWith (affineCore b c L K) mark order power (complexAffineOrdinary b c L ⁻¹' near)
      (affineDepth L depth) jets W := by
  obtain ⟨lead, hlead, hall⟩ := h
  refine ⟨lead, hlead, fun W' same below => ?_⟩
  obtain ⟨side, hs⟩ := hall (pushRequest b c L W') (sameBeforeCeiling_push L same) below
  exact ⟨side, windowServesRoomsAt_affine L (W := W') hs⟩

end Rooms

theorem windowBackgroundsIn_affine {K : PacketCore Tag F n b} {near : Set (ComplexSpace n)} {J : ℕ}
    (h : WindowBackgroundsIn K near J) :
    WindowBackgroundsIn (affineCore b c L K) (complexAffineOrdinary b c L ⁻¹' near) J := by
  obtain ⟨jets, hall⟩ := h
  refine ⟨jets, ?_⟩
  intro n₁ b₁ R₁ ι A hj ht htuned O box hbox hsub hrange hslow
  obtain ⟨M, H, hM, hfar, hbound⟩ := hall A hj ht htuned (O.affineHalf L) (complexAffineOrdinary b c L '' box)
    (hbox.image (complexAffineOrdinary_continuous b c L)) (by rintro _ ⟨y, hy, rfl⟩; exact hsub hy)
    (fun i z hz => mem_image_of_mem _ (hrange i (interpolationStrip_half O.width_positive hz))) (hslow.affineHalf L)
  refine ⟨M, H, hM, hfar, fun i lower t hlt hcut hstart hray hready l a ha => ?_⟩
  have hb := hbound i lower t hlt hcut hstart hray hready l a ha
  have e : (fun s : ℝ => K.realBackgroundFunction
      (freePathInput (A.test i).path ((O.affineHalf (b := b) L).reference i) s) l) =
      fun s => (affineCore b c L K).realBackgroundFunction (freePathInput (A.test i).path (O.reference i) s) l := by
    funext s
    exact congrArg (fun x => K.realBackgroundFunction x l) (freePathInput_affine L _ _ s).symm
  rw [e] at hb
  exact hb

/-- The bounds on each finite window pass through the affine change.
The ray depth is read at the corresponding physical input.
Source: `04-calculus.tex:34–77,199–241,1089–1144`. -/
theorem chartWindowService_affine {K : PacketCore Tag F n b} {V : ServedChart K}
    (service : ChartWindowService V) : ChartWindowService (affineServedChart (c := c) L V) := by
  obtain ⟨backgrounds, ray, cap, positive, atBound⟩ := service
  refine ⟨fun J => ?_, affineDepth L ray, cap, positive, fun B => ?_⟩
  · obtain ⟨near, room, bound⟩ := backgrounds J
    exact ⟨_, realNeighbourhood_affine L room, windowBackgroundsIn_affine L bound⟩
  · obtain ⟨near, jets, room, read⟩ := atBound B
    refine ⟨_, jets, realNeighbourhood_affine L room, fun p low high Q jet taylor below => ?_⟩
    exact windowServesRoomsWith_affine L (W := Q) (read p low high (pushRequest b c L Q) jet taylor below)

#print axioms windowServesRoomsWith_affine
#print axioms windowBackgroundsIn_affine
#print axioms chartWindowService_affine

end Hilbert16.CleanRoom.AffineListed
