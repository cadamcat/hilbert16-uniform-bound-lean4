import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.TrackedTests
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawContextStartRecut
import Hilbert16.CleanRoom.Tools.JointLawRoomComparisonReadback
import Hilbert16.RequestRooms.AngularRooms
/-! # Tests with prescribed working anchors

A controlled test reads the working anchor and the backstep of its request through the start of its rooms only. So the
rooms of a test with a longer backstep are the rooms of a test with a shorter backstep and an earlier working anchor, as
long as this anchor does not lie before the anchor of the path. Tests with a longer backstep can thus be given prescribed
working anchors, with the prescribed backstep before them.
Source: `02-flags.tex:288–291`; `03-separation.tex:91–112`; `04-calculus.tex:36–57`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {R W : PacketRequest m n k b} {ι : Type}

/-- The same finite demands with another backstep. Source: `04-calculus.tex:36–57`. -/
def withBackstep (R : PacketRequest m n k b) (s : ℝ) (positive : 0 < s) : PacketRequest m n k b :=
  { R with
    backstep := s
    backstep_positive := positive }

/-- The rooms of a test read at another backstep. Source: `04-calculus.tex:36–57`. -/
def testAtBackstep (T : PacketTest F n b R) {s : ℝ} (positive : 0 < s) (after : T.path.anchor ≤ T.geometry.commonStart + s) :
    PacketTest F n b (withBackstep R s positive) where
  path := T.path
  ordinary := T.ordinary
  workingAnchor := T.geometry.commonStart + s
  working_anchor_after_tuning := after
  geometry := T.geometry
  geometry_order := T.geometry_order
  side_weight_guard := T.side_weight_guard
  join_epsilon_guard := T.join_epsilon_guard
  full_ordinary_range sign j z hz _ := T.room_ordinary_range hz
  backstep_room := by
    change _ ≤ T.geometry.commonStart + s - s
    rw [add_sub_cancel_right, T.geometry_backstep]
    exact T.backstep_room
  path_backstep := by
    change _ ≤ T.geometry.commonStart + s - s
    rw [add_sub_cancel_right, T.geometry_backstep]
    exact T.path_backstep
  geometry_backstep := (add_sub_cancel_right _ _).symm

theorem testAtBackstep_cut (T : PacketTest F n b R) {s : ℝ} (positive : 0 < s)
    (after : T.path.anchor ≤ T.geometry.commonStart + s) :
    (testAtBackstep T positive after).workingAnchor - (withBackstep R s positive).backstep = T.workingAnchor - R.backstep :=
  (add_sub_cancel_right _ _).trans T.geometry_backstep

/-- The retained determinations are read on the same rooms. -/
def flagAtBackstep {T : PacketTest F n b R} {s : ℝ} (positive : 0 < s) (after : T.path.anchor ≤ T.geometry.commonStart + s)
    (seed : PacketFlagEvaluation C T) : PacketFlagEvaluation C (testAtBackstep T positive after) :=
  { seed with }

/-- A controlled family read at another backstep. Source: `04-calculus.tex:36–57`. -/
def testsAtBackstep (A : ControlledPacketTests F b R ι) {s : ℝ} (positive : 0 < s)
    (after : ∀ i, (A.test i).path.anchor ≤ (A.test i).geometry.commonStart + s) :
    ControlledPacketTests F b (withBackstep R s positive) ι where
  test i := testAtBackstep (A.test i) positive (after i)
  ordinary_forward_strip i z past cut := A.ordinary_forward_strip i z past
    ((testAtBackstep_cut (A.test i) positive (after i)).symm.trans_le cut)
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
  cap_control d e c next lt lead run ε small := by
    obtain ⟨U, hU⟩ := A.cap_control d e c next lt lead run ε small
    exact ⟨U, fun i u far cut => hU i u far ((testAtBackstep_cut (A.test i) positive (after i)).symm.trans_le cut)⟩
  commonBound := A.commonBound
  commonBound_positive := A.commonBound_positive
  smallJets := A.smallJets
  threshold := A.threshold
  logarithm_comparisons := A.logarithm_comparisons
  speed_comparisons := A.speed_comparisons
  gap_comparisons := A.gap_comparisons
  speed_gap_comparisons := A.speed_gap_comparisons
  comparisons_diverge i e he := A.comparisons_diverge i e he
  ordinary_jet_bound i j a ha u hu cut := A.ordinary_jet_bound i j a ha u hu
    ((testAtBackstep_cut (A.test i) positive (after i)).symm.trans_le cut)
  positive_jet_small L i j a pos ha u hu cut := A.positive_jet_small L i j a pos ha u hu
    ((testAtBackstep_cut (A.test i) positive (after i)).symm.trans_le cut)
  backgroundControl i sign j l := A.backgroundControl i sign j l
  background_domain i sign j l z hz := A.background_domain i sign j l
    ⟨hz.1, (testAtBackstep_cut (A.test i) positive (after i)).symm.trans_le hz.2⟩
  background_value i sign j l := A.background_value i sign j l
  background_reference i sign j l u := A.background_reference i sign j l u
  background_bound i sign j l := A.background_bound i sign j l
  geometry_bound i := A.geometry_bound i
  geometry_error := A.geometry_error
  geometry_error_bound i u cut := A.geometry_error_bound i u
    ((testAtBackstep_cut (A.test i) positive (after i)).symm.trans_le cut)
  individual_return W hW hb i := A.individual_return W hW hb i
  ordinary_derivative_taylor := A.ordinary_derivative_taylor
  ordinary_room_growth := let ⟨K, hK⟩ := A.ordinary_room_growth
    ⟨K, fun i sign j z hz cut => hK i sign j z hz ((testAtBackstep_cut (A.test i) positive (after i)).symm.trans_le cut)⟩
  ordinary_room_drift := let ⟨K, hK⟩ := A.ordinary_room_drift
    ⟨K, fun i sign j z hz cut => hK i sign j z hz ((testAtBackstep_cut (A.test i) positive (after i)).symm.trans_le cut)⟩

variable {V : ServedChart C} {near : Set (ComplexSpace n)} {O : StripTests n b ι} {box : Set (ComplexSpace n)}

/-- Tracked tests at a longer backstep have rooms with prescribed working anchors at the wanted backstep.
Source: `02-flags.tex:288–291`; `03-separation.tex:91–112`; `04-calculus.tex:36–57`. -/
theorem Tracked.exists_atAnchors {s : ℝ} {positive : 0 < s}
    {A : ControlledPacketTests F b (withBackstep W s positive) ι} (T : Tracked V near A O box) (angular : A.InAngularRooms)
    (taylor : Nonempty (OrdinaryTaylorControl A W.taylorOrder)) (E : ∀ i, PacketFlagEvaluation C (A.test i)) (a : ι → ℝ)
    (after : ∀ i, (A.test i).path.anchor ≤ a i) (cut : ∀ i, (A.test i).geometry.commonStart ≤ a i - W.backstep) :
    ∃ (B : ControlledPacketTests F b W ι) (seed : ∀ i, PacketFlagEvaluation C (B.test i)),
      Tracked V near B O box ∧ B.InAngularRooms ∧ Nonempty (OrdinaryTaylorControl B W.taylorOrder) ∧
        B.threshold = A.threshold ∧ ∀ i, (B.test i).path = (A.test i).path ∧ (B.test i).workingAnchor = a i ∧
          (B.test i).geometry.epsilon = (A.test i).geometry.epsilon ∧
          (B.test i).geometry.sidePower = (A.test i).geometry.sidePower ∧ (seed i).lift = (E i).lift := by
  let a' (i : ι) : ℝ := a i - W.backstep + s
  have later (i : ι) : (A.test i).workingAnchor ≤ a' i := by
    have h := (A.test i).geometry_backstep
    change _ = _ - s at h
    have := cut i
    dsimp only [a']
    linarith
  obtain ⟨D, seed, inside, ⟨H⟩, read, same⟩ := contextTests_reanchor_at_order A angular E taylor a' later
  let D₀ := D.family
  have start (i : ι) : (D₀.test i).geometry.commonStart = a i - W.backstep := by
    rw [(D.tests i).start]
    change a i - W.backstep + s - s = _
    ring
  have moved : Tracked V near D₀ O box := T.of_later (fun i => (D.tests i).path)
    (fun i => (D.tests i).ordinary.trans (T.ordinary i)) fun i => by
      rw [(D.tests i).anchor]
      exact sub_le_sub_right (later i) _
  have reach (i : ι) : (D₀.test i).path.anchor ≤ (D₀.test i).geometry.commonStart + W.backstep := by
    rw [start i, (D.tests i).path, sub_add_cancel]
    exact after i
  let B : ControlledPacketTests F b W ι := testsAtBackstep D₀ W.backstep_positive reach
  have back (i : ι) : (B.test i).workingAnchor - W.backstep = (D₀.test i).workingAnchor - s :=
    testAtBackstep_cut (D₀.test i) W.backstep_positive (reach i)
  refine ⟨B, fun i => flagAtBackstep W.backstep_positive (reach i) (seed i), ?_, ?_, ?_, read.threshold, fun i => ?_⟩
  · refine ⟨⟨moved.whole, fun i t past => ?_, moved.compact, moved.inside, moved.range, moved.slow, moved.ordinary,
      fun i => ?_⟩, fun i => ?_⟩
    · rw [back i] at past
      exact moved.references i t past
    · rw [back i]
      exact moved.started i
    · rw [back i]
      exact moved.explicit i
  · obtain ⟨p, large, rooms⟩ := inside
    exact ⟨p, large, rooms⟩
  · refine ⟨⟨H.constant, H.constant_positive, H.smallJets, ?_, ?_, ?_⟩⟩
    · intro i j r low u hu late
      rw [back i] at late
      exact H.real_jet_bound i j r low u hu late
    · intro L i j r pos low u hu late close
      rw [back i] at late
      exact H.positive_jet_small L i j r pos low u hu late close
    · intro i sign j l u v hz late
      rw [back i] at late
      exact H.comparison i sign j l u v hz late
  · refine ⟨(D.tests i).path, ?_, (D.tests i).epsilon, (D.tests i).sidePower, (same i).1⟩
    change (D₀.test i).geometry.commonStart + W.backstep = a i
    rw [start i, sub_add_cancel]

#print axioms testsAtBackstep
#print axioms Tracked.exists_atAnchors

end Hilbert16.CleanRoom.JointGrowth
