import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedPacketEstimates
import Hilbert16.Blueprint.FlagCalculus.PreparedAdmission
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Affine.Anchors
import Hilbert16.OrdinaryPacketPackages.Affine.Availability
import Hilbert16.OrdinaryPacketPackages.Affine.CarriedFamilies
import Hilbert16.OrdinaryPacketPackages.Affine.Coherence
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.DatumSource
import Hilbert16.OrdinaryPacketPackages.Affine.Evaluation
import Hilbert16.OrdinaryPacketPackages.Affine.LabelGrowth
import Hilbert16.OrdinaryPacketPackages.Affine.Plans
import Hilbert16.OrdinaryPacketPackages.Affine.Push
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
import Hilbert16.OrdinaryPacketPackages.Affine.Responses
import Hilbert16.OrdinaryPacketPackages.Affine.Rooms
import Hilbert16.OrdinaryPacketPackages.Affine.Targets
import Hilbert16.OrdinaryPacketPackages.Affine.Tests
import Hilbert16.OrdinaryPacketPackages.Pending.AffineAnchorProfile
import Hilbert16.OrdinaryPacketPackages.Pending.AffineForwardFamilies
import Hilbert16.OrdinaryPacketPackages.Pending.AffineGrowthShape
import Hilbert16.OrdinaryPacketPackages.Pending.AffineRebase
import Hilbert16.RequestRooms.AngularRooms
/-!
# Packet data of the transported core

The plans, availability, anchor productions, independent tests and regime of the
old data are carried to the transported core.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} (b c : Space n)
  (L : Space n ≃L[ℝ] Space n)

/-- The common angular controls of carried anchor tests are the old ones. -/
def pullAnchorGeometry (P : AffineDatumSource Tag F n b) {W : PacketRequest m n k b}
    {expressions : List (RateExpression m)}
    {T : PacketTargets (affineCore b c L P.core) (pullRequest b c L W)}
    {I : IndependentAnchorTests (affineTargets c L P (pull_smaller_affine b c L) T) expressions}
    (G : UniformAnchorGeometry I) : UniformAnchorGeometry (pullAnchorTests b c L P I) where
  start := G.start
  path_bound := G.path_bound
  polylogPower := G.polylogPower
  polylog_bound := G.polylog_bound
  bufferPower := G.bufferPower
  buffer_bound := G.buffer_bound
  sideWeight := G.sideWeight
  side_weight_bound := G.side_weight_bound
  epsilon := G.epsilon
  epsilon_positive := G.epsilon_positive
  epsilon_fixed := G.epsilon_fixed

/-- Growth on the states reached by later requests.
Source: `03-separation.tex:93–103,1211–1287`; `04-calculus.tex:288–304`. -/
theorem affine_next_growth (P : AffineDatumSource Tag F n b)
    (h : (pullDatumAvailability b c L P P.data.availability).History) (R' : PacketRequest m n k c)
    (hr : LaterRequestExtension ((pullDatumAvailability b c L P P.data.availability).state h).request R')
    (words : HeldDemandsKept ((pullDatumAvailability b c L P P.data.availability).state h).request R')
    (Lr : PacketRequest m n k c) (hLr : Lr.GrowthExtension R') :
    PacketLabelGrowth
      ((pullDatumAvailability b c L P P.data.availability).state
        ((pullDatumAvailability b c L P P.data.availability).next h R' hr words)).family
      ((pullDatumAvailability b c L P P.data.availability).state
        ((pullDatumAvailability b c L P P.data.availability).next h R' hr words)).evaluation
      Lr (affineGrowthBound b c L P Lr) :=
  pullLabelGrowth b c L (P.data.uniform_forward_anchors.next_growth h _
    (laterExtension_joinRequest b c L hr) (joinRequest_heldDemandsKept b c L words) _
    (push_growthExtension_join b c L _ hLr))

/-- The uniform anchor production carried to the transported core. -/
def pullDatumUniformForward (P : AffineDatumSource Tag F n b) :
    UniformForwardAnchorProduction (affineCore b c L P.core) (pullPlans b c L P.data.plan)
      (pullDatumAvailability b c L P P.data.availability) where
  targets R := by
    obtain ⟨T⟩ := P.data.uniform_forward_anchors.targets (pushRequest b c L R)
    exact ⟨pushTargets b c L T⟩
  growthBound := affineGrowthBound b c L P
  growthBound_sameShape := affineGrowthBound_sameShape b c L P
  rateConstant := P.data.uniform_forward_anchors.rateConstant
  rateConstant_positive := P.data.uniform_forward_anchors.rateConstant_positive
  certified := P.data.uniform_forward_anchors.TransportCertificate
    (V' := pullDatumAvailability b c L P P.data.availability) id
    P.data.uniform_forward_anchors.rateConstant (affineGrowthBound b c L P)
  certified_background := by
    intro R S certified
    obtain ⟨⟨O, S₀, image, old⟩, _⟩ := certified
    have same : pullRequest b c L O = R := by
      rw [← S.request 0, ← S₀.request 0, ← image.1 0]
      rfl
    subst same
    exact affine_pulled_backgroundRoomFits b c L P.core (R := PacketRequest.empty O.ordinary) (R' := O)
      rfl rfl rfl rfl (fun x hx =>
        (mem_closure_preimage_homeo (complexAffineHomeomorph b c L) O.ordinary.larger x).mp hx)
      (P.data.uniform_forward_anchors.certified_background O S₀ old)
  certified_background_later := by
    intro R S certified Q later held fit
    obtain ⟨⟨O, S₀, image, old⟩, _⟩ := certified
    have same : pullRequest b c L O = R := by
      rw [← S.request 0, ← S₀.request 0, ← image.1 0]
      rfl
    subst same
    refine affine_pulled_backgroundRoomFits b c L P.core
      (R := O.withRoom (joinRequest b c L O Q).ordinary) (R' := joinRequest b c L O Q)
      rfl rfl rfl rfl (fun x hx => ?_)
      (P.data.uniform_forward_anchors.certified_background_later O S₀ old (joinRequest b c L O Q)
        (laterExtension_joinRequest b c L later) (joinRequest_heldDemandsKept b c L held)
        (affine_base_ordinaryRoomFits b c L P fit))
    apply (mem_closure_preimage_homeo (complexAffineHomeomorph c b L.symm) Q.ordinary.larger _).mpr
    change complexAffineOrdinary c b L.symm (complexAffineOrdinary b c L x) ∈ closure Q.ordinary.larger
    rwa [complexAffineOrdinary_left_inv]
  certified_growth := fun _ _ h => h.2
  forward_families := pull_forwardFamilies b c L P
  produce R T := by
    obtain ⟨I, ⟨DB⟩, ⟨G⟩, hthr, hrate, hgrowth, history, hh⟩ :=
      P.data.uniform_forward_anchors.produce (pushRequest b c L R)
        (affineTargets c L P (pull_smaller_affine b c L) T)
    exact ⟨pullAnchorTests b c L P I, ⟨pullBounds b c L DB⟩, ⟨pullAnchorGeometry b c L P G⟩,
      hthr, hrate,
      fun Lr hLr => pullLabelGrowth b c L (hgrowth _ (pushRequest_growthExtension b c L hLr)),
      history, fun q => ⟨congrArg (pullRequest b c L) (hh q).1,
        heq_pullPacketTest b c L (hh q).1 (hh q).2.1, (hh q).2.2.1,
        fun Lr hLr => pullLabelGrowth b c L
          ((hh q).2.2.2 _ (pushRequest_growthExtension b c L hLr))⟩⟩
  next_growth := affine_next_growth b c L P
  subspace_produce p M R T hT := by
    obtain ⟨I, ⟨profile⟩, hsub, ⟨DB⟩, ⟨G⟩, hthr, hrate, hgrowth, history, hh⟩ :=
      P.data.uniform_forward_anchors.subspace_produce p (oldConstraint L M) (pushRequest b c L R)
        (affineTargets c L P (pull_smaller_affine b c L) T) fun q => by
          change OrdinaryConstraint b (oldConstraint L M)
            (fun j => (affinePacketInput k b c L (T.point q) (Fin.castAdd k j) : ℂ))
          rw [show (fun j => (affinePacketInput k b c L (T.point q) (Fin.castAdd k j) : ℂ)) =
              fun j => (affineOrdinaryMap b c L (fun j => T.point q (Fin.castAdd k j)) j : ℂ) from
            funext fun j => congrArg (fun x : Space n => (x j : ℂ))
              (affinePacketInput_ordinary_block (b := b) (c := c) (L := L) (T.point q))]
          exact target_constraint b c L M _ (hT q)
    exact ⟨pullAnchorTests b c L P I, affineAnchorProfile_transport b c L P I profile,
      fun q z => (constraint_affine_iff b c L M _).mpr (hsub q z),
      ⟨pullBounds b c L DB⟩, ⟨pullAnchorGeometry b c L P G⟩, hthr, hrate,
      fun Lr hLr => pullLabelGrowth b c L (hgrowth _ (pushRequest_growthExtension b c L hLr)),
      history, fun q => ⟨congrArg (pullRequest b c L) (hh q).1,
        heq_pullPacketTest b c L (hh q).1 (hh q).2.1, (hh q).2.2.1,
        fun Lr hLr => pullLabelGrowth b c L
          ((hh q).2.2.2 _ (pushRequest_growthExtension b c L hLr))⟩⟩

theorem pull_larger_affine {W : PacketRequest m n k b} (t : Space n)
    (ht : (fun j => (t j : ℂ)) ∈ (pullRequest b c L W).ordinary.larger) :
    (fun j => (affineOrdinaryMap b c L t j : ℂ)) ∈ W.ordinary.larger := by
  change complexAffineOrdinary b c L (fun j => (t j : ℂ)) ∈ W.ordinary.larger at ht
  rwa [complexAffineOrdinary_real] at ht

/-- The same affine change of ordinary variables transports the working
family and its earlier reference. Source: `04-calculus.tex:36–58,185–241`. -/
theorem pushFamilyAdmission {C : PacketCore Tag F n b} {carrier : FamilyCarrier C}
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F c (pullRequest b c L W) ι} {reserve : ℝ}
    (admission : FamilyAdmittedAt (carrier.pull b c L) A reserve) :
    FamilyAdmittedAt carrier (pushControlled b c L A) reserve := by
  obtain ⟨angular, carried, nonnegative, ⟨early⟩⟩ := admission
  refine ⟨angular.elim (fun p h => ⟨p, h.1, fun i => h.2 i⟩), carried.push, nonnegative, ⟨?_⟩⟩
  let reference : ControlledPacketTests F b (W.familyAdmission reserve nonnegative) ι :=
    pushControlled b c L early.reference
  refine ⟨reference, ?_, ?_⟩
  · obtain ⟨angular, carried⟩ := early.admitted
    exact ⟨angular.elim (fun p h => ⟨p, h.1, fun i => h.2 i⟩), carried.push⟩
  · intro i
    exact congrArg (pushPacketTest b c L (W := W)) (early.reads i)

#print axioms pushFamilyAdmission

/-- The packet data of the transported core. -/
def pullDatum (P : AffineDatumSource Tag F n b) : PacketData (affineCore b c L P.core) where
  regime := pushRegime b c L P.data.regime
  plan := pullPlans b c L P.data.plan
  familyRooms := fun R ι A => P.data.familyRooms (pushRequest b c L R) ι (pushControlled b c L A)
  coherenceOrder := P.data.coherenceOrder
  coherence := pullCoherence b c L P.data.coherence
  availability := pullDatumAvailability b c L P P.data.availability
  uniform_forward_anchors := pullDatumUniformForward b c L P
  ordinary_room R t ht :=
    P.data.ordinary_room (pushRequest b c L R) _ (pull_larger_affine b c L t ht)
  independent_tests R T :=
    ⟨pullAnchorTests b c L P (Classical.choice (P.data.independent_tests (pushRequest b c L R)
      (affineTargets c L P (pull_smaller_affine b c L) T)))⟩
  planned_response R ι A hcov hr E :=
    pullResponse b c L (P.data.planned_response (pushRequest b c L R) ι (pushControlled b c L A)
      hcov hr (fun i => pushFlagEvaluation b c L (E i)))
  planned_transition R ι A hcov hr E t ht :=
    congrArg (affineTruncation b c L) (P.data.planned_transition (pushRequest b c L R) ι
      (pushControlled b c L A) hcov hr (fun i => pushFlagEvaluation b c L (E i)) t ht)
  planned_background R ι A hcov hr E l sign j t ht matchAt :=
    congrArg (affineTruncation b c L) (P.data.planned_background (pushRequest b c L R) ι
      (pushControlled b c L A) hcov hr (fun i => pushFlagEvaluation b c L (E i)) l sign j t ht matchAt)
  planned_growth R ι A hcov hr E Lr hLr :=
    pullLabelGrowth b c L (P.data.planned_growth (pushRequest b c L R) ι (pushControlled b c L A)
      hcov hr (fun i => pushFlagEvaluation b c L (E i)) (pushRequest b c L Lr)
      (pushRequest_growthExtension b c L hLr))
  carrier := P.data.carrier.pull b c L
  familyReserve R := P.data.familyReserve (pushRequest b c L R)
  familyReserve_nonnegative R := P.data.familyReserve_nonnegative (pushRequest b c L R)
  familyRooms_angular R ι A admission E :=
    P.data.familyRooms_angular (pushRequest b c L R) ι (pushControlled b c L A)
      (pushFamilyAdmission b c L admission) (fun i => pushFlagEvaluation b c L (E i))

/-- Planned estimates of the old data carried to the transported data: the planned response fields
of `pullDatum` with the given estimates in place of the old data's planned responses (the old
estimates hold on every old family, so on the pushed ones).
Source: 04-calculus.tex:46–77,228–231. -/
def pullPlannedEstimates (P : AffineDatumSource Tag F n b) (E₀ : PlannedPacketEstimates P.data) :
    PlannedPacketEstimates (pullDatum b c L P) where
  response R ι A hcov E :=
    pullResponse b c L (E₀.response (pushRequest b c L R) ι (pushControlled b c L A)
      hcov (fun i => pushFlagEvaluation b c L (E i)))
  transition R ι A hcov E t ht :=
    congrArg (affineTruncation b c L) (E₀.transition (pushRequest b c L R) ι
      (pushControlled b c L A) hcov (fun i => pushFlagEvaluation b c L (E i)) t ht)
  background R ι A hcov E l sign j t ht matchAt :=
    congrArg (affineTruncation b c L) (E₀.background (pushRequest b c L R) ι
      (pushControlled b c L A) hcov (fun i => pushFlagEvaluation b c L (E i)) l sign j t ht matchAt)

/-- Uniform forward production of a transported real packet field. -/
def pullUniformForward (P : RealPacketField Tag F n b) :=
  pullDatumUniformForward b c L (AffineDatumSource.ofReal P)

/-- The selected datum of a transported real packet field. -/
def pullData (P : RealPacketField Tag F n b) : PacketData (affineCore b c L P.core) :=
  pullDatum b c L (AffineDatumSource.ofReal P)


end Hilbert16.OrdinaryPacketPackages
