import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetainedSourceRoomPreparation
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
/-! # The old list on a rejoined family of trials

A trial keeps its ordinary strip, its free path and its determinations.
Changing its good contours within those rooms preserves the controlled
family and the evaluations of its frame. The old list can then answer
at those same lifted inputs.
Source: `03-separation.tex:91–118,149–172`; `04-calculus.tex:46–77,95–127`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

/-- The selected trial uses the same input paths, with the given forward start
and rejoined angles. -/
def rejoinedTrialTest (T : PacketTest F n b R) (G : AngularGeometry T.path)
    (anchor : ℝ) (later : T.workingAnchor ≤ anchor) (start : G.commonStart = anchor - R.backstep)
    (order : T.geometry.jetOrder ≤ G.jetOrder)
    (weight : G.sideWeight = T.geometry.sideWeight) (angle : ∀ j, G.epsilon j ≤ R.maximumJoinEpsilon j)
    (inside : ∀ sign j, (G.room sign j).domain ⊆ (T.geometry.room sign j).domain) : PacketTest F n b R :=
  { T with
    workingAnchor := anchor
    working_anchor_after_tuning := T.working_anchor_after_tuning.trans later
    geometry := G
    geometry_order := T.geometry_order.trans order
    side_weight_guard := weight.symm ▸ T.side_weight_guard
    join_epsilon_guard := angle
    full_ordinary_range := fun sign j z hz past =>
      T.full_ordinary_range sign j z (inside sign j hz) ((sub_le_sub_right later R.backstep).trans past)
    backstep_room := T.backstep_room.trans (sub_le_sub_right later R.backstep)
    path_backstep := T.path_backstep.trans (sub_le_sub_right later R.backstep)
    geometry_backstep := start }

/-- The family receipts that change under rejoining. The determinations and
the buffers are kept, while one larger constant and one vanishing modulus
bound the new geometry. -/
structure RejoinedTrialData (A : ControlledPacketTests F b R ι) where
  geometry : ∀ i, AngularGeometry (A.test i).path
  anchor : ι → ℝ
  later : ∀ i, (A.test i).workingAnchor ≤ anchor i
  start : ∀ i, (geometry i).commonStart = anchor i - R.backstep
  order : ∀ i, (A.test i).geometry.jetOrder ≤ (geometry i).jetOrder
  weight : ∀ i, (geometry i).sideWeight = (A.test i).geometry.sideWeight
  angles : ∀ i j, (geometry i).epsilon j ≤ R.maximumJoinEpsilon j
  inside : ∀ i sign j, ((geometry i).room sign j).domain ⊆ ((A.test i).geometry.room sign j).domain
  determination : ∀ i, (geometry i).determination = (A.test i).geometry.determination
  power : ∀ i, (geometry i).sidePower = (A.test i).geometry.sidePower
  polylog : ∀ i, (geometry i).polylogPower ≤ A.polylogBound
  buffer : ∀ i, (geometry i).bufferPower = (A.test i).geometry.bufferPower
  constant : ℝ
  constant_le : ∀ i, (geometry i).constant ≤ constant
  modulus : VanishingModulus
  errors : ∀ i u, (A.test i).workingAnchor - R.backstep ≤ u → (geometry i).error.value u ≤ modulus.value u

namespace RejoinedTrialData

variable {A : ControlledPacketTests F b R ι} (D : RejoinedTrialData A)

private theorem oldCut (i : ι) : (A.test i).workingAnchor - R.backstep ≤ D.anchor i - R.backstep :=
  sub_le_sub_right (D.later i) R.backstep

private theorem oldStart (i : ι) : (A.test i).geometry.commonStart ≤ (D.geometry i).commonStart := by
  rw [D.start, (A.test i).geometry_backstep]
  exact D.oldCut i

/-- Rejoin a controlled family of trials without changing any input path,
ordinary test or request. -/
def family : ControlledPacketTests F b R ι :=
  { A with
    test := fun i => rejoinedTrialTest (A.test i) (D.geometry i) (D.anchor i) (D.later i) (D.start i)
      (D.order i) (D.weight i) (D.angles i) (D.inside i)
    ordinary_forward_strip := fun i z h past =>
      A.ordinary_forward_strip i z ((D.oldStart i).trans_lt h) ((D.oldCut i).trans past)
    commonBound := max A.commonBound D.constant
    commonBound_positive := A.commonBound_positive.trans_le (le_max_left _ _)
    start_floor := fun i sign j h => by
      change _ ≤ ((D.geometry i).room sign j).start
      rw [(D.geometry i).common_start]
      exact (A.start_floor i sign j h).trans (((A.test i).geometry.common_start sign j).le.trans (D.oldStart i))
    cap_control := by
      intro a b c step before leading free δ δ0
      obtain ⟨U, h⟩ := A.cap_control a b c step before leading free δ δ0
      exact ⟨U, fun i u ready past => h i u ready ((D.oldCut i).trans past)⟩
    polylog_bound := D.polylog
    buffer_bound := fun i => (D.buffer i).le.trans (A.buffer_bound i)
    ordinary_room_width := fun i sign j z hz => A.ordinary_room_width i sign j z (D.inside i sign j hz)
    ordinary_jet_bound := fun i j a ha u hu hf =>
      (A.ordinary_jet_bound i j a ha u hu ((D.oldCut i).trans hf)).trans (le_max_left _ _)
    positive_jet_small := fun L i j a ha order u hu hf =>
      A.positive_jet_small L i j a ha order u hu ((D.oldCut i).trans hf)
    background_domain := fun i sign j l z hz =>
      A.background_domain i sign j l (a := z) ⟨D.inside i sign j hz.1, (D.oldCut i).trans hz.2⟩
    background_value := fun i sign j l z hz => by
      change (A.backgroundControl i sign j l).value z = ((D.geometry i).determination sign j).background z l
      rw [D.determination]
      exact A.background_value i sign j l (x := z) (D.inside i sign j hz)
    background_bound := fun i sign j l => (A.background_bound i sign j l).trans (le_max_left _ _)
    geometry_bound := fun i => (D.constant_le i).trans (le_max_right _ _)
    geometry_error := D.modulus
    geometry_error_bound := fun i u past => D.errors i u ((D.oldCut i).trans past)
    ordinary_room_growth := by
      obtain ⟨K, h⟩ := A.ordinary_room_growth
      refine ⟨K, fun i sign j z hz cut ready => ?_⟩
      simpa only [rejoinedTrialTest, D.determination] using h i sign j z (D.inside i sign j hz) ((D.oldCut i).trans cut) ready
    ordinary_room_drift := by
      obtain ⟨C, h⟩ := A.ordinary_room_drift
      exact ⟨C, fun i sign j z hz past => h i sign j z (D.inside i sign j hz) ((D.oldCut i).trans past)⟩
    ordinary_derivative_taylor := A.ordinary_derivative_taylor.restrict id
      (fun _ => rfl) (fun _ => rfl) D.inside le_rfl }

/-- The new family retains every mark of its frame evaluation. -/
def seed {C : PacketCore Tag F n b} (E : ∀ i, PacketFlagEvaluation C (A.test i)) (i : ι) :
    PacketFlagEvaluation C (D.family.test i) :=
  PacketFlagEvaluation.onRetainedSubrooms (E i) rfl (D.inside i)
    (fun sign j l z => by
      change ((A.test i).geometry.determination sign j).background z l = ((D.geometry i).determination sign j).background z l
      rw [D.determination])
    (fun sign j l z => by
      change ((A.test i).geometry.determination sign j).logarithm l z = ((D.geometry i).determination sign j).logarithm l z
      rw [D.determination])

/-- The selected trial tests stay over the same chart. Their Taylor
estimates restrict to the new domains. -/
theorem carries {C : PacketCore Tag F n b} (carrier : FamilyCarrier C) (h : carrier.Carries A) :
    carrier.Carries D.family := by
  refine ⟨fun i => (h.tuned i).mono (D.oldCut i), fun i => ?_, (fun i t ht => h.references i t ((D.oldCut i).trans_lt ht)), h.taylor.map fun T => ?_⟩
  · change (D.geometry i).sidePower ≤ carrier.sidePower
    rw [D.power]
    exact h.side_power i
  · exact { T with
      real_jet_bound := fun i j a order u hu hf => T.real_jet_bound i j a order u hu ((D.oldCut i).trans hf)
      positive_jet_small := fun L i j a positive order u hu hf =>
        T.positive_jet_small L i j a positive order u hu ((D.oldCut i).trans hf)
      comparison := fun i sign j l u v hz hf =>
        T.comparison i sign j l u v (D.inside i sign j hz) ((D.oldCut i).trans hf) }

/-- The frame seeds for all members of an old working request are read on
the same rejoined trials. -/
def seedAt {C : PacketCore Tag F n b} (Q : PacketRequest m n k b)
    (E : ∀ i, PacketFlagEvaluation C ((A.withItems Q).test i)) (i : ι) :
    PacketFlagEvaluation C ((D.family.withItems Q).test i) :=
  PacketFlagEvaluation.onRetainedSubrooms (E i) rfl (D.inside i)
    (fun sign j l z => by
      change ((A.test i).geometry.determination sign j).background z l = ((D.geometry i).determination sign j).background z l
      rw [D.determination])
    (fun sign j l z => by
      change ((A.test i).geometry.determination sign j).logarithm l z = ((D.geometry i).determination sign j).logarithm l z
      rw [D.determination])

end RejoinedTrialData

#print axioms RejoinedTrialData.family
#print axioms RejoinedTrialData.seed
#print axioms RejoinedTrialData.carries
#print axioms RejoinedTrialData.seedAt

end Hilbert16.CleanRoom
