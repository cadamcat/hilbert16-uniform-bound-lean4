import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Tools.JointLawClockFreeComparisonReadback
import Hilbert16.CleanRoom.Tools.JointLawRetunedFreeRules
import Hilbert16.CleanRoom.Tools.JointLawRetunedSampleTest
import Hilbert16.CleanRoom.Tools.JointLawSampleOccurrence
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # Native evaluations at the sampled anchors -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : RoomComplexPathSupply C D}
  {q W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι}
  {seed : ∀ i, PacketFlagEvaluation C (A.test i)}

/-- An admitted native reply uses its own shorter working backstep.
Its temporary tuning and exact native evaluation are available
for interpolation. The visible input still prescribes the seed ray.
Source: 03-separation.tex:91–112,142–172,187–205,1211–1218;
04-calculus.tex:34–77,95–127,223–241,695–713. -/
structure ReservedNativeSampleCutReply (V : RoomComplexPathSupply C D) (q : PacketRequest m n k b)
    (A : ControlledPacketTests F b W ι) (seed : ∀ i, PacketFlagEvaluation C (A.test i)) where
  family : ControlledPacketTests F b (D.plan q).working ι
  evaluation : ∀ i, PacketEvaluation C (family.test i)
  bounds : DifferentiatedPacketBounds family evaluation
  accepted : V.evaluations.accepts q ι family evaluation
  room : V.rooms.familyRoom q ι family
  taylor : Nonempty (OrdinaryTaylorControl family (D.plan q).working.taylorOrder)
  covers : family.Covers (D.plan q).comparisons
  guard : RateThreshold m
  numerical : CommonFar A guard
  rates : CommonFar family family.threshold
  comparisons : ∀ e ∈ family.threshold.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1
  free : ∀ i, (family.test i).path.freeLog = (A.test i).path.freeLog
  referenceLog : ∀ i, (family.test i).path.referenceLog = (A.test i).path.referenceLog
  referenceBackground : ∀ i, (family.test i).path.referenceBackground = (A.test i).path.referenceBackground
  temporary : ∀ i, ∃ after : (A.test i).path.start < (family.test i).path.anchor,
    (family.test i).path.anchor ≤ (A.test i).path.anchor ∧
    (A.test i).path.anchor - (family.test i).path.anchor ≤ W.backstep - (D.plan q).working.backstep ∧
    (family.test i).path.uncappedAnchor = ((A.test i).path.retune (family.test i).path.anchor after).uncappedAnchor
  ordinary : ∀ i, (family.test i).ordinary.value = (A.test i).ordinary.value
  reference : ∀ i, (family.test i).ordinary.real_reference = (A.test i).ordinary.real_reference
  start : ∀ i, (A.test i).geometry.commonStart ≤ (family.test i).geometry.commonStart
  inside : ∀ i sign j, ((family.test i).geometry.room sign j).domain ⊆ ((A.test i).geometry.room sign j).domain
  angles : ∀ i, (family.test i).geometry.epsilon = (A.test i).geometry.epsilon
  sideWeight : ∀ i, (family.test i).geometry.sideWeight = (A.test i).geometry.sideWeight
  sidePower : ∀ i, (family.test i).geometry.sidePower = (A.test i).geometry.sidePower
  defining : ∀ i sign j z, z ∈ ((family.test i).geometry.room sign j).domain →
    (family.test i).geometry.sideDefining sign j z = (A.test i).geometry.sideDefining sign j z
  marks : ∀ i sign j, (evaluation i).lift sign j = (seed i).lift sign j
  contours : ∀ i sign j u, (family.test i).geometry.commonStart < u →
    ((family.test i).geometry.room sign j).good u = ((A.test i).geometry.room sign j).good u ∧
    ((family.test i).geometry.room sign j).side u = ((A.test i).geometry.room sign j).side u
  ray : ∀ i u, (A.test i).workingAnchor - W.backstep < u → guard.Ready (A.test i).path u →
    ∀ sign, (u : ℂ) ∈ ((family.test i).geometry.room sign C.firstBand).domain

structure NativeSampleAtAnchor (V : RoomComplexPathSupply C D) (q : PacketRequest m n k b)
    (A : ControlledPacketTests F b W ι) (seed : ∀ i, PacketFlagEvaluation C (A.test i)) where
  native : ControlledPacketTests F b (D.plan q).working ι
  evaluation : ∀ i, PacketEvaluation C (native.test i)
  accepted : V.evaluations.accepts q ι native evaluation
  room : V.rooms.familyRoom q ι native
  taylor : Nonempty (OrdinaryTaylorControl native (D.plan q).working.taylorOrder)
  covers : native.Covers (D.plan q).comparisons
  rates : CommonFar native native.threshold
  comparisons : ∀ e ∈ native.threshold.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1
  free : ∀ i, (native.test i).path.freeLog = (A.test i).path.freeLog
  referenceLog : ∀ i, (native.test i).path.referenceLog = (A.test i).path.referenceLog
  ordinary : ∀ i, (native.test i).ordinary.value = (A.test i).ordinary.value
  reference : ∀ i, (native.test i).ordinary.real_reference = (A.test i).ordinary.real_reference
  anchor : ∀ i, (native.test i).workingAnchor ≤ (A.test i).workingAnchor
  inside : ∀ i sign j z, (A.test i).workingAnchor ≤ z.re →
    z ∈ ((A.test i).geometry.room sign j).domain → z ∈ ((native.test i).geometry.room sign j).domain
  marks : ∀ i sign j, (seed i).lift sign j = (evaluation i).lift sign j


variable {N : PacketRequest m n k b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}

theorem NativeSampleAtAnchor.marked_lifts (S : NativeSampleAtAnchor V q A seed)
    (marked : MarkedSamples mark V.rooms V.evaluations V.ready) (ready : V.ready N q)
    (enough : (D.plan q).working.taylorOrder ≤ W.taylorOrder) (atoms : List (PacketAtom C))
    (order : D.coherenceOrder ≤ (D.plan N).working.jetOrder) (μ : VanishingModulus) :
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
          (D.plan N).working.ordinary.smaller) →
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
    exact ⟨sign, j, S.inside i sign j (points i) (anchors i) here⟩
  exact lift points {
    anchor := fun i => (S.anchor i).trans (anchors i)
    jets := fun i j a positive le => by rw [S.reference i]; exact jets i j a positive (le.trans enough)
    ready := fun i => (H.ready_iff_of_clockFree numerical.clockFree (S.referenceLog i).symm (points i).re).mp (far i)
    domain := fun i => by
      obtain ⟨sign, j, here⟩ := moved i
      exact ⟨((S.native.test i).room_ordinary_range here).1, (S.native.test i).geometry.path_domain sign j here⟩
    inside := domains
    occurs := fun i a held => PacketAtom.OccursAt.of_incident_bands (occurs i a held)
      (fun sign j here => S.inside i sign j (points i) (anchors i) here)
    nonreal := nonreal
    incident := moved
    ordinary := fun i => by rw [S.reference i]; exact range i }

/-- The selected native offer reads all flags on the same family with the
same retained marks. -/
def NativeSampleAtAnchor.onSameMarks {flags flags' : ∀ i, PacketFlagEvaluation C (A.test i)}
    (offer : NativeSampleAtAnchor V q A flags) (marks : ∀ i, (flags' i).lift = (flags i).lift) :
    NativeSampleAtAnchor V q A flags' :=
  { offer with marks := fun i sign j => (congrFun (congrFun (marks i) sign) j).trans (offer.marks i sign j) }


#print axioms NativeSampleAtAnchor.marked_lifts
#print axioms NativeSampleAtAnchor.onSameMarks

end Hilbert16.CleanRoom.JointGrowth
