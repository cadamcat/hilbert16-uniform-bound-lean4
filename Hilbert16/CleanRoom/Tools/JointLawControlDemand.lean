import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.SelectedEntryPrefixes
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.Tools.JointLawActualOrdinaryTaylor
import Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomChange
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
/-! # Tests which pay the numerical controls of a request

A controlled test reads only the numerical controls of its request: the side weight, the angles, the orders, the
backstep and the larger ordinary box. It reads none of the labels, domain uses and transitions. The context of a
new scalar therefore continues its history at a request which only raises its controls, with its own finite
demands and its own ordinary room. Source: `03-separation.tex:91–112,142–147,191–205`;
`04-calculus.tex:34–77,95–122`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {U V W : PacketRequest m n k b} {ι : Type}

/-- The tests of `W` pay the numerical controls of `U`. Source: `04-calculus.tex:34–77`. -/
structure ControlFit (U W : PacketRequest m n k b) : Prop where
  side : U.minimumSideWeight ≤ W.minimumSideWeight
  angle : ∀ j, W.maximumJoinEpsilon j ≤ U.maximumJoinEpsilon j
  jet : U.jetOrder ≤ W.jetOrder
  taylor : U.taylorOrder ≤ W.taylorOrder
  backstep : U.backstep ≤ W.backstep

theorem ControlFit.of_refines (fit : U.Refines W) : ControlFit U W :=
  ⟨fit.2.2.2.2.1, fit.2.2.2.2.2.1, fit.2.2.2.2.2.2.2.2.1, fit.2.2.2.2.2.2.2.2.2.1, fit.2.2.2.2.2.2.2.2.2.2.1⟩

theorem ControlFit.trans (first : ControlFit U V) (second : ControlFit V W) : ControlFit U W :=
  ⟨first.side.trans second.side, fun j => (second.angle j).trans (first.angle j), first.jet.trans second.jet,
    first.taylor.trans second.taylor, first.backstep.trans second.backstep⟩

/-- The finite demands and the ordinary room of `U` at the numerical controls of `W`.
Source: `04-calculus.tex:34–77`. -/
def requestAtControls (U W : PacketRequest m n k b) : PacketRequest m n k b :=
  { U with
    minimumSideWeight := W.minimumSideWeight
    minimumSideWeight_positive := W.minimumSideWeight_positive
    maximumJoinEpsilon := W.maximumJoinEpsilon
    maximumJoinEpsilon_positive := W.maximumJoinEpsilon_positive
    jetOrder := W.jetOrder
    taylorOrder := W.taylorOrder
    backstep := W.backstep
    backstep_positive := W.backstep_positive }

theorem ControlFit.refines (fit : ControlFit U W) : U.Refines (requestAtControls U W) :=
  ⟨Set.Subset.rfl, Set.Subset.rfl, Set.Subset.rfl, fun _ h => h, fit.side, fit.angle, fun _ h => h, Set.Subset.rfl,
    fit.jet, fit.taylor, fit.backstep, Set.Subset.rfl, Set.Subset.rfl, fun _ h => h⟩

/-- A test of `W` whose values lie in the room of `U`, read at the finite demands of `U`.
Source: `04-calculus.tex:34–77,95–122`. -/
def testAtControls (U : PacketRequest m n k b) (T : PacketTest F n b W)
    (range : ∀ sign j z, z ∈ (T.geometry.room sign j).domain → T.ordinary.value z ∈ U.ordinary.larger) :
    PacketTest F n b (requestAtControls U W) where
  path := T.path
  ordinary := T.ordinary
  workingAnchor := T.workingAnchor
  working_anchor_after_tuning := T.working_anchor_after_tuning
  geometry := T.geometry
  geometry_order := T.geometry_order
  side_weight_guard := T.side_weight_guard
  join_epsilon_guard := T.join_epsilon_guard
  full_ordinary_range sign j z hz past := ⟨(T.full_ordinary_range sign j z hz past).1, range sign j z hz⟩
  backstep_room := T.backstep_room
  path_backstep := T.path_backstep
  geometry_backstep := T.geometry_backstep

/-- A controlled family of `W` whose values lie in the room of `U`, read at the finite demands of `U`.
Source: `04-calculus.tex:34–77,95–122`. -/
def testsAtControls (U : PacketRequest m n k b) (A : ControlledPacketTests F b W ι)
    (range : PacketFamilyOrdinaryRange A U.ordinary) : ControlledPacketTests F b (requestAtControls U W) ι where
  test i := testAtControls U (A.test i) (range i)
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
  comparisons_diverge i e he := A.comparisons_diverge i e he
  ordinary_jet_bound i j a ha u hu := A.ordinary_jet_bound i j a ha u hu
  positive_jet_small := A.positive_jet_small
  backgroundControl i sign j l := A.backgroundControl i sign j l
  background_domain i sign j l := A.background_domain i sign j l
  background_value i sign j l := A.background_value i sign j l
  background_reference i sign j l u := A.background_reference i sign j l u
  background_bound i sign j l := A.background_bound i sign j l
  geometry_bound i := A.geometry_bound i
  geometry_error := A.geometry_error
  geometry_error_bound i u := A.geometry_error_bound i u
  individual_return W hW hb i := A.individual_return W hW hb i
  ordinary_derivative_taylor := A.ordinary_derivative_taylor
  ordinary_room_growth := let ⟨K, hK⟩ := A.ordinary_room_growth; ⟨K, fun i => hK i⟩
  ordinary_room_drift := let ⟨K, hK⟩ := A.ordinary_room_drift; ⟨K, fun i => hK i⟩

/-- The retained determinations are read on the same inputs and rooms. -/
def flagAtControls (U : PacketRequest m n k b) {T : PacketTest F n b W}
    (range : ∀ sign j z, z ∈ (T.geometry.room sign j).domain → T.ordinary.value z ∈ U.ordinary.larger)
    (seed : PacketFlagEvaluation C T) : PacketFlagEvaluation C (testAtControls U T range) :=
  { seed with }

theorem testsAtControls_angular {A : ControlledPacketTests F b W ι} (range : PacketFamilyOrdinaryRange A U.ordinary)
    (angular : A.InAngularRooms) : (testsAtControls U A range).InAngularRooms :=
  angular.elim fun p h => ⟨p, h.1, h.2⟩

/-- The controls of `W` raised to those of `R`, at the finite demands of `W`, with chosen new angles and a chosen
ordinary room. Source: `03-separation.tex:91–112,142–147,191–205`; `04-calculus.tex:34–77,494–537`. -/
def controlDemand (W R : PacketRequest m n k b) (O : OrdinaryRoom n b) (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j) :
    PacketRequest m n k b :=
  { W with
    retainedJoins := R.retainedJoins
    minimumSideWeight := max W.minimumSideWeight R.minimumSideWeight
    minimumSideWeight_positive := lt_max_of_lt_left W.minimumSideWeight_positive
    maximumJoinEpsilon := fun j => min (min (W.maximumJoinEpsilon j) (R.maximumJoinEpsilon j)) (cap j)
    maximumJoinEpsilon_positive := fun j =>
      lt_min (lt_min (W.maximumJoinEpsilon_positive j) (R.maximumJoinEpsilon_positive j)) (positive j)
    jetOrder := max W.jetOrder (max R.jetOrder R.taylorOrder)
    taylorOrder := max W.taylorOrder R.taylorOrder
    backstep := max W.backstep R.backstep
    backstep_positive := lt_max_of_lt_left W.backstep_positive
    ordinary := O }

theorem controlDemand_fit (W R : PacketRequest m n k b) (O : OrdinaryRoom n b) (cap : Fin m → ℝ)
    (positive : ∀ j, 0 < cap j) : ControlFit R (controlDemand W R O cap positive) :=
  ⟨le_max_right _ _, fun _ => (min_le_left _ _).trans (min_le_right _ _), (le_max_left _ _).trans (le_max_right _ _),
    le_max_right _ _, le_max_right _ _⟩

/-- The raised controls keep the finite demands, joins and angles which are already selected.
Source: `03-separation.tex:106–112,191–205,1107–1115`; `04-calculus.tex:34–77,494–537`. -/
theorem controlDemand_later (native : ControlFit U W) (joins : W.retainedJoins = U.retainedJoins)
    (R : PacketRequest m n k b) (later : LaterRequestExtension U R) (O : OrdinaryRoom n b)
    (small : O.smaller ⊆ W.ordinary.smaller) (large : O.larger ⊆ W.ordinary.larger)
    (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j) (held : ∀ j ∈ U.retainedJoins, W.maximumJoinEpsilon j ≤ cap j) :
    LaterRequestExtension W (controlDemand W R O cap positive) := by
  refine ⟨⟨Set.Subset.rfl, joins ▸ later.1.2.1, Set.Subset.rfl, fun _ h => h, le_max_left _ _,
    fun _ => (min_le_left _ _).trans (min_le_left _ _), fun _ h => h, Set.Subset.rfl, le_max_left _ _, le_max_left _ _,
    le_max_left _ _, small, large, fun _ h => h⟩, ?_, fun _ h => h, le_rfl, le_rfl, fun _ h fresh => (fresh h).elim,
    fun _ h _ => h⟩
  intro j inside
  have old : j ∈ U.retainedJoins := joins ▸ inside
  exact le_min (le_min le_rfl ((native.angle j).trans (later.2.1 j old))) (held j old)

/-- Without new demands the present ordinary room fits. Source: `03-separation.tex:91–98`; `04-calculus.tex:46–77`. -/
theorem controlDemand_room (C : PacketCore Tag F n b) (W R : PacketRequest m n k b) (O : OrdinaryRoom n b)
    (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j) :
    OrdinaryRoomFits C (W.withRoom O) (controlDemand W R O cap positive) := by
  refine ⟨fun sign α _ fresh => ?_, fun U here absent => (absent here).elim, fun U fresh => ?_⟩
  · obtain ⟨here, absent⟩ | ⟨u, here, absent, _⟩ | ⟨t, here, absent, _⟩ := fresh
    all_goals exact (absent here).elim
  · obtain ⟨t, here, absent, _⟩ | ⟨x, here, absent, _⟩ | ⟨u, here, absent, _⟩ := fresh
    all_goals exact (absent here).elim

/-- The raised controls keep every held demand, since they add no item.
Source: `03-separation.tex:132–147,191–205`; `04-calculus.tex:34–77`. -/
theorem controlDemand_held (W R : PacketRequest m n k b) (O : OrdinaryRoom n b) (cap : Fin m → ℝ)
    (positive : ∀ j, 0 < cap j) : HeldDemandsKept W (controlDemand W R O cap positive) :=
  HeldDemandsKept.of_items_subset Finset.Subset.rfl Finset.Subset.rfl (fun _ h => h) (fun _ h => h) Finset.Subset.rfl

/-- The raised controls add no background label. Source: `03-separation.tex:91–98`; `04-calculus.tex:46–57,141–158`. -/
theorem controlDemand_background (C : PacketCore Tag F n b) (W R : PacketRequest m n k b) (O : OrdinaryRoom n b)
    (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j) :
    BackgroundRoomFits C (W.withRoom O) (controlDemand W R O cap positive) := by
  intro l sign α _ fresh
  obtain ⟨t, here, absent, _⟩ | ⟨u, here, absent, _⟩ | ⟨t, here, absent, _⟩ | ⟨t, _, ⟨_, u, here, absent, _⟩, _⟩ := fresh
  all_goals exact (absent here).elim

/-- The raised controls pay the Taylor order of the output in real jets. -/
theorem controlDemand_paysTaylor (W R : PacketRequest m n k b) (O : OrdinaryRoom n b) (cap : Fin m → ℝ)
    (positive : ∀ j, 0 < cap j) : R.taylorOrder ≤ (controlDemand W R O cap positive).jetOrder :=
  (le_max_right _ _).trans (le_max_right _ _)

#print axioms ControlFit.refines
#print axioms testsAtControls
#print axioms controlDemand_later
#print axioms controlDemand_room
#print axioms controlDemand_held
#print axioms controlDemand_background

end Hilbert16.CleanRoom.JointGrowth
