import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PreparedAdmission
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.Tools.JointLawClockFreeComparisonReadback
import Hilbert16.CleanRoom.Tools.JointLawGrowthReaders
import Hilbert16.CleanRoom.Tools.JointLawNativeSampleInput
import Hilbert16.CleanRoom.Tools.JointLawSampleOccurrence
import Hilbert16.CleanRoom.Tools.JointLawSampleOnExistingHistory
import Hilbert16.CleanRoom.Tools.JointLawSupplyWithExistingHistories
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.FullRoomWeakening
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.RequestRooms.AngularRooms
/-! # Complex continuations at the marks of the free paths

The interpolation of an admitted family is made in the fixed angular rooms of one finite request. The new tests are
evaluated at the marks of their free paths.
Source: `03-separation.tex:78–112,1211–1218`; `04-calculus.tex:46–52,223–241,663–713,751–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {data : PacketData C}

variable {V : RoomComplexPathSupply C data} {N q W : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b W ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
  {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}

/-- The lifts of an admitted evaluation of the context at points in the rooms of a family on the same inputs.
Source: `03-separation.tex:91–112,142–172,1211–1218`; `04-calculus.tex:223–241,663–673,695–713,751–817`. -/
theorem NativeSampleInput.marked_lifts (S : NativeSampleInput V q A seed)
    (marked : MarkedSamples mark V.rooms V.evaluations V.ready) (ready : V.ready N q)
    (enough : (data.plan q).working.taylorOrder ≤ W.taylorOrder) (atoms : List (PacketAtom C))
    (order : data.coherenceOrder ≤ (data.plan N).working.jetOrder) (μ : VanishingModulus) :
    ∃ (K : ComplexPathLiftControl) (H : RateThreshold m),
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ points : ι → ℂ, (∀ i, (A.test i).workingAnchor ≤ (points i).re) →
        (∀ i j a, 0 < a → a ≤ W.taylorOrder →
          ‖realJet a (fun u => ((A.test i).ordinary.real_reference u j : ℂ)) (points i).re‖ ≤
            μ.value (points i).re) →
        (∀ i, H.Ready (A.test i).path (points i).re) →
        (∀ i a, a ∈ atoms → points i ∈ a.domain (S.evaluation i)) →
        (∀ i a, a ∈ atoms → a.OccursAt (A.test i) (points i)) → (∀ i, (points i).im ≠ 0) →
        (∀ i, ∃ sign j, points i ∈ ((A.test i).geometry.room sign j).domain) →
        (∀ i, (fun j => ((A.test i).ordinary.real_reference (points i).re j : ℂ)) ∈
          (data.plan N).working.ordinary.smaller) →
        MarkedLift mark V.rooms V.evaluations N S.native S.evaluation atoms points K := by
  obtain ⟨K, H, names, lift⟩ := marked N q ready ι S.native S.evaluation S.accepted S.covers S.room S.taylor.some
    atoms order μ
  refine ⟨K, H, fun e held => ?_, fun points anchors jets far domains occurs nonreal incident range => ?_⟩
  · obtain ⟨t, here, same⟩ := names e held
    obtain ⟨d, paid, read⟩ := S.comparisons t here
    exact ⟨d, paid, same.trans read⟩
  have numerical : CommonFar A H := by
    intro e held
    obtain ⟨t, paid, equal⟩ := names e held
    exact equal.symm ▸ S.rates t paid
  have moved (i : ι) : ∃ sign j, points i ∈ ((S.native.test i).geometry.room sign j).domain := by
    obtain ⟨sign, j, here⟩ := incident i
    exact ⟨sign, j, S.inside i sign j here⟩
  exact lift points {
    anchor := fun i => (S.anchor i).trans (anchors i)
    jets := fun i j a positive le => by rw [S.reference i]; exact jets i j a positive (le.trans enough)
    ready := fun i => (H.ready_iff_of_clockFree numerical.clockFree (S.referenceLog i).symm (points i).re).mp (far i)
    domain := fun i => by
      obtain ⟨sign, j, here⟩ := moved i
      exact ⟨((S.native.test i).room_ordinary_range here).1, (S.native.test i).geometry.path_domain sign j here⟩
    inside := domains
    occurs := fun i a held => PacketAtom.OccursAt.of_incident_bands (occurs i a held)
      (fun sign j here => S.inside i sign j here)
    nonreal := nonreal
    incident := moved
    ordinary := fun i => by rw [S.reference i]; exact range i }

/-- The conclusion of a lift for packet data whose later use needs neither the marks nor the paths of the lifts: the
lifted family at the output request, in its rooms and accepted again, with the identities of the ordinary values.
Source: `03-separation.tex:91–112,1211–1218`; `04-calculus.tex:223–241,695–713,751–817`. -/
def AcceptedLift (rooms : SupplyRooms C data) (accepts : DatumEvaluationRooms C data) (R : PacketRequest m n k b)
    {Q : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b (data.plan Q).working ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (atoms : List (PacketAtom C)) (points : ι → ℂ)
    (K : ComplexPathLiftControl) : Prop :=
  ∃ L : ComplexPacketLiftFamily A E atoms points K,
    L.request = R ∧ rooms.familyRoom L.request ι L.family ∧ accepts.accepts L.request ι L.family L.evaluation ∧
    LiftedPrefix L ∧
    (∀ i (j : Fin n), (∀ z, (A.test i).ordinary.value z j = 0) →
      (∀ z, (L.family.test i).ordinary.value z j = 0) ∧ ∀ u, (L.family.test i).ordinary.real_reference u j = 0) ∧
    ∀ i (d : ℕ) (M : Fin d → Fin n → ℝ), (∀ z, OrdinaryConstraint b M ((A.test i).ordinary.value z)) →
      (∀ z, OrdinaryConstraint b M ((L.family.test i).ordinary.value z)) ∧
      ∀ u, OrdinaryConstraint b M (fun j => ((L.family.test i).ordinary.real_reference u j : ℂ))

/-- A family with its continued histories is lifted by itself, at the weaker working request of the output.
Source: `03-separation.tex:91–112,142–172,1211–1287`; `04-calculus.tex:34–77,223–241,695–713,751–817`. -/
theorem ExistingSampleHistories.accepted_lifts {R Q : PacketRequest m n k b}
    {A : ControlledPacketTests F b (data.plan Q).working ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (existing : ExistingSampleHistories Q A E) (rooms : SupplyRooms C data) (accepts : DatumEvaluationRooms C data)
    (paid : PaysFiniteRequest (data.plan R).working (data.plan Q).working)
    (admission : data.Admits R (fullRoomWeakenFamily A paid.refines A.commonBound le_rfl))
    (joins : (data.plan Q).working.retainedJoins = (data.plan R).working.retainedJoins)
    (covers : A.Covers (data.plan R).comparisons)
    (order : data.coherenceOrder ≤ (data.plan R).working.jetOrder) (atoms : List (PacketAtom C)) :
    ∃ K : ComplexPathLiftControl, ∀ points : ι → ℂ, (∀ i, (A.test i).workingAnchor ≤ (points i).re) →
      (∀ i, A.threshold.Ready (A.test i).path (points i).re) → (∀ i a, a ∈ atoms → points i ∈ a.domain (E i)) →
      AcceptedLift rooms (evaluationRoomsWithExistingHistories accepts) R A E atoms points K := by
  obtain ⟨_, _, realZero, realAffine, supply, history, growth, states⟩ := existing
  obtain ⟨K, samples⟩ := sampleLifts_onExistingHistories A E paid joins covers order supply history growth
    (fun i => (states i).1) (fun i => (states i).2.1) (fun i => (states i).2.2) atoms
  refine ⟨K, fun points anchors far domains => ?_⟩
  obtain ⟨L, req, kept, tests, eval, values, references⟩ := samples points anchors far domains
  have admitted : data.Admits L.request L.family := by
    cases req
    rw [eq_of_heq tests]
    exact admission
  have zero (i : ι) (j : Fin n) (old : ∀ z, (A.test i).ordinary.value z j = 0) :
      (∀ z, (L.family.test i).ordinary.value z j = 0) ∧ ∀ u, (L.family.test i).ordinary.real_reference u j = 0 := by
    rw [values i, references i]
    exact ⟨old, realZero i j old⟩
  have affine (i : ι) (d : ℕ) (M : Fin d → Fin n → ℝ)
      (old : ∀ z, OrdinaryConstraint b M ((A.test i).ordinary.value z)) :
      (∀ z, OrdinaryConstraint b M ((L.family.test i).ordinary.value z)) ∧
        ∀ u, OrdinaryConstraint b M (fun j => ((L.family.test i).ordinary.real_reference u j : ℂ)) := by
    rw [values i, references i]
    exact ⟨old, realAffine i d M old⟩
  have again : ExistingSampleHistories L.request L.family L.evaluation := by
    refine ⟨admitted.1, admitted.2.1, ?_, ?_, L.supply, L.history, kept.growth, fun i =>
      ⟨L.history_request i, L.history_test i, L.history_lifts i⟩⟩
    · intro i j hz
      have original (z : ℂ) := hz z
      rw [values i] at original
      exact (zero i j original).2
    · intro i d M ha
      have original (z : ℂ) := ha z
      rw [values i] at original
      exact (affine i d M original).2
  exact ⟨L, req, rooms.selected_angular L.request ι L.family admitted (fun i => (L.evaluation i).flag), Or.inr again, kept, zero, affine⟩

#print axioms NativeSampleInput.marked_lifts
#print axioms ExistingSampleHistories.accepted_lifts

end Hilbert16.CleanRoom.JointGrowth
