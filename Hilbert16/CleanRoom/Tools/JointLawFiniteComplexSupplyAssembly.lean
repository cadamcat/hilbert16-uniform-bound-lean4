import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.Tools.JointLawFiniteComplexInputPreparation
import Hilbert16.CleanRoom.Tools.JointLawRetainOrdinary
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.RequestRooms.AngularRooms
/-! # Assemble a complex continuation at its chosen ready inputs -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates
open Hilbert16.InversePackets.DatumEstimates.ControlledResponse

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {data : PacketData C}
  {native : PacketRequest m n k b → PacketRequest m n k b → Prop}

variable (P : FiniteComplexInputPreparation data native)
  (rooms : SupplyRooms C data) (evaluations : DatumEvaluationRooms C data)

/-- An admitted numerical reply on the ready family's actual tests
keeps the working request's cuts and the prescribed output growth.
Source: 03-separation.tex:91–112,132–147;
04-calculus.tex:46–77,95–127,223–241. -/
def FiniteComplexInputPreparation.ControlledReplies : Prop :=
  ∀ R Q, P.ready R Q → ∀ (ι : Type) (A : ControlledPacketTests F b (data.plan Q).working ι)
    (seed : ∀ i, PacketFlagEvaluation C (A.test i)),
    A.Covers (data.plan Q).comparisons → rooms.familyRoom Q ι A →
    OrdinaryTaylorControl A (data.plan Q).working.taylorOrder →
    ∃ O : FlagPacketResponse A seed,
      evaluations.accepts Q ι O.family O.evaluation ∧
      rooms.familyRoom Q ι O.family ∧
      Nonempty (OrdinaryTaylorControl O.family (data.plan Q).working.taylorOrder) ∧
      (∀ i, (O.family.test i).ordinary = (A.test i).ordinary) ∧
      (∀ i, (A.test i).workingAnchor ≤ (O.family.test i).workingAnchor) ∧
      PlannedCuts (data.plan Q) O ∧
      (∀ L, L.GrowthExtension Q → PacketLabelGrowth O.family O.evaluation L
        (data.uniform_forward_anchors.growthBound L)) ∧ O.KeepsJoins

/-- The selected complex replies use the actual admitted input. Their
controls and comparison names are fixed before the sample points.
Source: 03-separation.tex:91–112,1211–1218;
04-calculus.tex:223–241,695–713,751–817. -/
def FiniteComplexInputPreparation.SampleLifts : Prop :=
  ∀ R Q, P.ready R Q → ∀ (ι : Type) (A : ControlledPacketTests F b (data.plan Q).working ι)
    (E : ∀ i, PacketEvaluation C (A.test i)),
    evaluations.accepts Q ι A E → A.Covers (data.plan Q).comparisons →
    rooms.familyRoom Q ι A → OrdinaryTaylorControl A (data.plan Q).working.taylorOrder →
    ∀ atoms : List (PacketAtom C), data.coherenceOrder ≤ (data.plan R).working.jetOrder →
      ∀ μ : VanishingModulus, ∃ K : ComplexPathLiftControl, ∃ H : RateThreshold m,
        (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
        ∀ points : ι → ℂ,
          (∀ i, (A.test i).workingAnchor ≤ (points i).re) →
          (∀ i j a, 0 < a → a ≤ (data.plan Q).working.taylorOrder →
            ‖realJet a (fun u => ((A.test i).ordinary.real_reference u j : ℂ))
              (points i).re‖ ≤ μ.value (points i).re) →
          (∀ i, H.Ready (A.test i).path (points i).re) →
          (∀ i, points i ∈ (A.test i).ordinary.domain ∧ points i ∈ (A.test i).path.domain) →
          (∀ i a, a ∈ atoms → points i ∈ a.domain (E i)) →
          (∀ i a, a ∈ atoms → a.OccursAt (A.test i) (points i)) →
          (∀ i, (points i).im ≠ 0) →
          (∀ i, ∃ sign j, points i ∈ ((A.test i).geometry.room sign j).domain) →
          (∀ i, (fun j => ((A.test i).ordinary.real_reference (points i).re j : ℂ)) ∈
            (data.plan R).working.ordinary.smaller) →
          ∃ L : ComplexPacketLiftFamily A E atoms points K,
            L.request = R ∧ rooms.familyRoom L.request ι L.family ∧
            evaluations.accepts L.request ι L.family L.evaluation ∧ LiftedPrefix L ∧
            (∀ i (j : Fin n), (∀ z, (A.test i).ordinary.value z j = 0) →
              (∀ z, (L.family.test i).ordinary.value z j = 0) ∧
                (∀ u, (L.family.test i).ordinary.real_reference u j = 0)) ∧
            ∀ i (d : ℕ) (M : Fin d → Fin n → ℝ),
              (∀ z, OrdinaryConstraint b M ((A.test i).ordinary.value z)) →
              (∀ z, OrdinaryConstraint b M ((L.family.test i).ordinary.value z)) ∧
                ∀ u, OrdinaryConstraint b M (fun j => ((L.family.test i).ordinary.real_reference u j : ℂ))

/-- The selected finite input preparation supplies all request-level
fields, and the two selected reply constructions supply the actual
controlled responses and complex lifts at those inputs.
Source: 03-separation.tex:91–112,132–147,1211–1218;
04-calculus.tex:46–77,223–241,695–817. -/
def FiniteComplexInputPreparation.toRoomComplexPathSupply
    (responses : P.ControlledReplies rooms evaluations) (samples : P.SampleLifts rooms evaluations) :
    RoomComplexPathSupply C data where
  rooms := rooms
  evaluations := evaluations
  ready := P.ready
  ready_exists := P.ready_exists
  ready_enlarge := fun _ _ _ ready refines joins buffers safe collar =>
    P.ready_enlarge ready ⟨refines, buffers, safe, collar⟩ joins
  refines := fun _ _ ready => (P.ready_spec ready).1
  retained_joins := fun _ _ ready => (P.ready_spec ready).2.1
  buffer_requests := fun _ _ ready => (P.ready_spec ready).2.2.1
  safe_interval := fun _ _ ready => (P.ready_spec ready).2.2.2.1
  collar_window := fun _ _ ready => (P.ready_spec ready).2.2.2.2.1
  order := fun _ _ ready => (P.ready_spec ready).2.2.2.2.2.1
  planned := fun _ _ ready => (P.ready_spec ready).2.2.2.2.2.2.1
  controlled_response := responses
  lifts := samples

#print axioms FiniteComplexInputPreparation.toRoomComplexPathSupply

end Hilbert16.CleanRoom.JointGrowth
