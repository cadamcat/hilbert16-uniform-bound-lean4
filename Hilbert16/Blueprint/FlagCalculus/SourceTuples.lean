import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.OfRestrictionSmaller
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.OverlayBackgroundFit
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationRoomFitClause
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedJoinData
import Hilbert16.Blueprint.FlagCalculus.PreparedRoomFit
import Hilbert16.Blueprint.FlagCalculus.SourceTuplesBase
import Hilbert16.Blueprint.FlagCalculus.SourceTuplesOverlay
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketNonvacuity
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryAnchorProfileTransport
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.CertifiedBackground
/-! # Tuples with jointly prepared original evaluations: base-bounds overlays and coherence -/

noncomputable section

namespace Hilbert16.Blueprint

open scoped Topology in
theorem RepresentativeAt.same_germ_SourceTuples {Tag : Type} {d : ℕ}
    {f : LiftedFunction Tag d} {lift : Tag} {x : ComplexSpace d}
    (r r' : RepresentativeAt f lift x) :
    f.value r.representative =ᶠ[𝓝 x] f.value r'.representative :=
  Filter.eventuallyEq_of_mem
    (((f.domain_open r.representative).inter (f.domain_open r'.representative)).mem_nhds
      ⟨r.contains, r'.contains⟩)
    (f.overlap r.representative r'.representative (r.same_lift.trans r'.same_lift.symm))

/-- Any packet core whose `primitiveLift` map is injective satisfies
`PacketCoherence` at every jet order `order` and for every request plan `plan`. -/
theorem PacketCoherence.ofPrimitiveLiftInjective
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : PacketCore Tag F n b) (order : ℕ)
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R)
    (hinj : Function.Injective C.primitiveLift) :
    PacketCoherence C order plan := by
  refine ⟨fun R R' ι ι' Atests Atests' E E' _ _ => ?_,
    fun R R' ι ι' Atests Atests' E E' _ _ => ?_⟩
  refine ⟨⟨[]⟩, ⟨[]⟩, (fun _ h => by cases h), (fun _ h => by cases h),
    fun i i' z a _ _ _ _ hjet hlift _ _ _ _ r r' => ?_⟩
  have htag : (a.evaluation (E i)).lift = (a.evaluation (E' i')).lift := hinj hlift
  have hinput : (Atests.test i).input z = (Atests'.test i').input z := by
    simp only [PacketTest.input, hjet.1, hjet.2.1]
  revert r'
  rw [← htag, ← hinput]
  intro r'
  exact RepresentativeAt.same_germ_SourceTuples r r'
  -- The flag atoms: the same argument.
  refine ⟨⟨[]⟩, ⟨[]⟩, (fun _ h => by cases h), (fun _ h => by cases h),
    fun i i' z a _ _ _ _ hjet hlift _ _ _ _ r r' => ?_⟩
  have htag : (a.evaluation (E i)).lift = (a.evaluation (E' i')).lift := hinj hlift
  have hinput : (Atests.test i).input z = (Atests'.test i').input z := by
    simp only [PacketTest.input, hjet.1, hjet.2.1]
  revert r'
  rw [← htag, ← hinput]
  intro r'
  exact RepresentativeAt.same_germ_SourceTuples r r'

#print axioms SourcePacketTuple.copies
#print axioms SourcePacketTuple.copies_nonvacuity
#print axioms IndependentAnchorTests.ofPreparedEvaluationMap
#print axioms IndependentAnchorTests.ofOverlayEvaluationMap
#print axioms PacketTest.weaken_heq
#print axioms OverlayHistory.step
#print axioms OverlayHistory.step_requested
#print axioms OverlayHistory.step_compatible
#print axioms OverlayHistory.step_joins
#print axioms OverlayHistory.step_same_path
#print axioms OverlayHistory.step_anchor
#print axioms OverlayHistory.step_base_lifts
#print axioms OverlayHistory.step_base_joins
#print axioms PacketAvailability.ofOverlay
#print axioms PacketAvailability.ofPreparedEvaluationMap
#print axioms PacketLateralCentralFormula.rootDomainUse_forces_atom_representativeAt
#print axioms PacketCentralFormula.rootDomainUse_forces_atom_representativeAt
#print axioms commonControlSourceRequest
#print axioms commonControlSourceRequest_controlsSame
#print axioms commonControlSourceRequest_refines_base
#print axioms commonControlSourceRequest_refines_member
#print axioms PlannedPacketRequest.ofOverlay
#print axioms PlannedPacketRequest.ofOverlay_ordinary_room
#print axioms PlannedPacketRequest.ofOverlay_independent_tests
#print axioms PlannedPacketRequest.ofOverlay_availability
#print axioms UniformAnchorGeometry.ofPreparedEvaluationMap
#print axioms UniformAnchorGeometry.ofOverlayEvaluationMap
#print axioms PlannedPacketRequest.ofOverlay_availability_of_baseBounds
#print axioms RepresentativeAt.same_germ_SourceTuples
#print axioms PacketCoherence.ofPrimitiveLiftInjective

end Hilbert16.Blueprint
