import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ResponseRateWindow
/-! # The same selected tests in a fitted ordinary room -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- Ordinary values on every individual room are in the prescribed
larger box. The underlying domains and finite geometry are prescribed
by the actual tests.
Source: 03-separation.tex:91–112; 04-calculus.tex:40–77. -/
def PacketFamilyOrdinaryRange (A : ControlledPacketTests F b R ι) (O : OrdinaryRoom n b) : Prop :=
  ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain →
    (A.test i).ordinary.value z ∈ O.larger

/-- The ambient box and the finite set of retained history joins.
Source: 03-separation.tex:91–112,142–147,191–204; 04-calculus.tex:40–77. -/
def requestOnOrdinaryRoomWithJoins (R : PacketRequest m n k b) (O : OrdinaryRoom n b)
    (joins : Finset (Fin m)) : PacketRequest m n k b :=
  { R.withRoom O with retainedJoins := joins }

/-- The ceiling controls read the actual angle on each tested path.
Source: 03-separation.tex:106–109,142–147,191–205; 04-calculus.tex:40–77. -/
def PacketFamilyJoinCeilings (A : ControlledPacketTests F b R ι) (ceilings : PacketRequest m n k b) : Prop :=
  ∀ i j, (A.test i).geometry.epsilon j ≤ ceilings.maximumJoinEpsilon j

/-- Put both finite control lists on the same ordinary box. This
retains every paid control, including the named ordinary requirements.
Source: 03-separation.tex:91–112; 04-calculus.tex:40–77. -/
theorem _root_.Hilbert16.Blueprint.PacketRequest.Refines.onOrdinaryRoom
    {S : PacketRequest m n k b} (paid : R.Refines S) (O : OrdinaryRoom n b) :
    (R.withRoom O).Refines (S.withRoom O) := by
  obtain ⟨labels, joins, words, uses, side, angles, transitions, normalizations,
    jet, taylor, backstep, _, _, domains⟩ := paid
  exact ⟨labels, joins, words, uses, side, angles, transitions, normalizations,
    jet, taylor, backstep, Set.Subset.rfl, Set.Subset.rfl, domains⟩

/-- Read the same geometric tests in a containing box with the
specified retained inventory and requested ceilings.
Source: 03-separation.tex:91–112,142–147,191–204; 04-calculus.tex:40–77. -/
def requestOnOrdinaryRoomWithGeometry (R : PacketRequest m n k b) (O : OrdinaryRoom n b)
    (joins : Finset (Fin m)) (ceilings : PacketRequest m n k b) : PacketRequest m n k b :=
  { requestOnOrdinaryRoomWithJoins R O joins with
    maximumJoinEpsilon := ceilings.maximumJoinEpsilon
    maximumJoinEpsilon_positive := ceilings.maximumJoinEpsilon_positive }

/-- Fit the original test into the ambient request by paying the box
and ceiling guards at its actual ordinary values and actual angles.
Source: 03-separation.tex:91–112,142–147; 04-calculus.tex:40–77. -/
def packetTestOnOrdinaryRoomWithGeometry (T : PacketTest F n b R) (O : OrdinaryRoom n b)
    (joins : Finset (Fin m)) (ceilings : PacketRequest m n k b)
    (range : ∀ sign j z, z ∈ (T.geometry.room sign j).domain → T.ordinary.value z ∈ O.larger)
    (angle : ∀ j, T.geometry.epsilon j ≤ ceilings.maximumJoinEpsilon j) :
    PacketTest F n b (requestOnOrdinaryRoomWithGeometry R O joins ceilings) :=
  { T with
    join_epsilon_guard := angle
    full_ordinary_range := fun sign j z inside _ =>
      ⟨(T.room_ordinary_range inside).1, range sign j z inside⟩ }

/-- Reading different request guards leaves the tested family, finite
Taylor controls and numerical comparisons unchanged.
Source: 03-separation.tex:91–112,142–147; 04-calculus.tex:40–77. -/
def packetFamilyOnOrdinaryRoomWithGeometry (A : ControlledPacketTests F b R ι) (O : OrdinaryRoom n b)
    (joins : Finset (Fin m)) (ceilings : PacketRequest m n k b)
    (range : PacketFamilyOrdinaryRange A O) (angle : PacketFamilyJoinCeilings A ceilings) :
    ControlledPacketTests F b (requestOnOrdinaryRoomWithGeometry R O joins ceilings) ι :=
  { A with test := fun i => packetTestOnOrdinaryRoomWithGeometry (A.test i) O joins ceilings (range i) (angle i) }

abbrev packetFamilyOnOrdinaryRoomWithJoins (A : ControlledPacketTests F b R ι) (O : OrdinaryRoom n b)
    (joins : Finset (Fin m)) (range : PacketFamilyOrdinaryRange A O) :=
  packetFamilyOnOrdinaryRoomWithGeometry A O joins R range (fun i => (A.test i).join_epsilon_guard)

/-- The response keeps the actual angle at every level.
Source: 03-separation.tex:106–109,142–147,191–205; 04-calculus.tex:40–77. -/
theorem PacketFamilyJoinCeilings.on_response
    {A : ControlledPacketTests F b R ι} {ceilings : PacketRequest m n k b}
    {seed : ∀ i, PacketFlagEvaluation C (A.test i)} (angle : PacketFamilyJoinCeilings A ceilings)
    (response : FlagPacketResponse A seed) : PacketFamilyJoinCeilings response.family ceilings := by
  intro i j
  exact (response.epsilon_le i j).trans (angle i j)

/-- Prescribed range membership survives the actual narrowing in a flag
response, since the independent ordinary values do not change.
Source: 03-separation.tex:91–112,142–147; 04-calculus.tex:40–77,95–122. -/
theorem PacketFamilyOrdinaryRange.on_response
    {A : ControlledPacketTests F b R ι} {O : OrdinaryRoom n b}
    {seed : ∀ i, PacketFlagEvaluation C (A.test i)} (range : PacketFamilyOrdinaryRange A O)
    (response : FlagPacketResponse A seed) : PacketFamilyOrdinaryRange response.family O := by
  intro i sign j z here
  rw [← (response.same_inputs i).2.2.2.2.2]
  exact range i sign j z (response.domain_subset i sign j here)

/-- A family with a smaller fitted ordinary box also fits the original
larger box.
Source: 03-separation.tex:91–112; 04-calculus.tex:40–77. -/
theorem PacketFamilyOrdinaryRange.of_box_subset (A : ControlledPacketTests F b R ι)
    (O : OrdinaryRoom n b) (inside : R.ordinary.larger ⊆ O.larger) :
    PacketFamilyOrdinaryRange A O :=
  fun i _ _ _ here => inside ((A.test i).room_ordinary_range here).2

/-- The actual seed is read on the same independent inputs in the fitted
box.
Source: 03-separation.tex:106–112; 04-calculus.tex:95–122. -/
def flagOnOrdinaryRoomWithGeometry (A : ControlledPacketTests F b R ι) (O : OrdinaryRoom n b)
    (joins : Finset (Fin m)) (ceilings : PacketRequest m n k b) (range : PacketFamilyOrdinaryRange A O)
    (angle : PacketFamilyJoinCeilings A ceilings) (i : ι) (seed : PacketFlagEvaluation C (A.test i)) :
    PacketFlagEvaluation C ((packetFamilyOnOrdinaryRoomWithGeometry A O joins ceilings range angle).test i) :=
  { seed with }

/-- Every actual evaluated atom keeps its full jet, lift and analytic
domain in the fitted box.
Source: 03-separation.tex:106–112,149–172; 04-calculus.tex:95–122. -/
def evaluationOnOrdinaryRoomWithGeometry (A : ControlledPacketTests F b R ι) (O : OrdinaryRoom n b)
    (joins : Finset (Fin m)) (ceilings : PacketRequest m n k b) (range : PacketFamilyOrdinaryRange A O)
    (angle : PacketFamilyJoinCeilings A ceilings) (i : ι) (E : PacketEvaluation C (A.test i)) :
    PacketEvaluation C ((packetFamilyOnOrdinaryRoomWithGeometry A O joins ceilings range angle).test i) :=
  { E with }

abbrev flagOnOrdinaryRoomWithJoins (A : ControlledPacketTests F b R ι) (O : OrdinaryRoom n b)
    (joins : Finset (Fin m)) (range : PacketFamilyOrdinaryRange A O) (i : ι) (seed : PacketFlagEvaluation C (A.test i)) :=
  flagOnOrdinaryRoomWithGeometry A O joins R range (fun i => (A.test i).join_epsilon_guard) i seed

abbrev evaluationOnOrdinaryRoomWithJoins (A : ControlledPacketTests F b R ι) (O : OrdinaryRoom n b)
    (joins : Finset (Fin m)) (range : PacketFamilyOrdinaryRange A O) (i : ι) (E : PacketEvaluation C (A.test i)) :=
  evaluationOnOrdinaryRoomWithGeometry A O joins R range (fun i => (A.test i).join_epsilon_guard) i E

abbrev packetFamilyOnOrdinaryRoom (A : ControlledPacketTests F b R ι) (O : OrdinaryRoom n b)
    (range : PacketFamilyOrdinaryRange A O) :=
  packetFamilyOnOrdinaryRoomWithJoins A O R.retainedJoins range

abbrev flagOnOrdinaryRoom (A : ControlledPacketTests F b R ι) (O : OrdinaryRoom n b)
    (range : PacketFamilyOrdinaryRange A O) (i : ι) (seed : PacketFlagEvaluation C (A.test i)) :=
  flagOnOrdinaryRoomWithJoins A O R.retainedJoins range i seed

abbrev evaluationOnOrdinaryRoom (A : ControlledPacketTests F b R ι) (O : OrdinaryRoom n b)
    (range : PacketFamilyOrdinaryRange A O) (i : ι) (eval : PacketEvaluation C (A.test i)) :=
  evaluationOnOrdinaryRoomWithJoins A O R.retainedJoins range i eval

#print axioms PacketRequest.Refines.onOrdinaryRoom
#print axioms packetFamilyOnOrdinaryRoomWithGeometry
#print axioms PacketFamilyJoinCeilings.on_response
#print axioms packetFamilyOnOrdinaryRoomWithJoins
#print axioms flagOnOrdinaryRoomWithJoins
#print axioms evaluationOnOrdinaryRoomWithJoins
#print axioms packetFamilyOnOrdinaryRoom
#print axioms PacketFamilyOrdinaryRange.on_response
#print axioms flagOnOrdinaryRoom
#print axioms evaluationOnOrdinaryRoom

end Hilbert16.CleanRoom.JointGrowth
