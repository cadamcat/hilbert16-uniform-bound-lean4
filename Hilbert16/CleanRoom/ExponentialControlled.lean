import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.DisplayedMonomialCore
import Hilbert16.CleanRoom.ExponentialDatum
import Hilbert16.CleanRoom.ExponentialFactors
import Hilbert16.CleanRoom.ExponentialReadiness
import Hilbert16.CleanRoom.ExponentialResponse
import Hilbert16.CleanRoom.ExponentialRooms
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlan
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.Pending.DisplayedFactorDemandSourceGrowth
import Hilbert16.ExponentialMonomial.Pending.DisplayedFactorLabelGrowth
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneForwardAimed
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.RestrictedDifferentiatedBounds
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.RestrictionBounds
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.SourceIntersection
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.SourceResponseBounds
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # The finite exponential evaluation on a complete controlled family -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation.Exponential

open Set Hilbert16.Blueprint Hilbert16.LocalElimination Hilbert16.PacketCalculus
open Hilbert16.ExponentialMonomial Hilbert16.InversePackets.DatumEstimates

open private sameCut_family from
  Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneForwardAimed

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore T F n b) (source : SourceDatum C) (γ : Space m)

/-- The parent and every selected term of a monomial transition
have already had their factor domains paid at the input.
Source: `03-separation.tex:132–147`, `04-calculus.tex:95–109,315–354`. -/
theorem transition_covered (R : PacketRequest m n k b)
    {t : PacketTest F n b (plan C source γ R).working}
    (E : PacketEvaluation (currentCore C γ) t)
    (u : TransitionRequest m) (hu : u ∈ (plan C source γ R).working.transitions)
    (s : Bool) (a : PacketLabel m)
    (occurs : PacketAtom.raw s a ∈ (Hilbert16.Blueprint.PacketFormula.transition
      (C := currentCore C γ) u.sign u.band u.prefixValues
      ((plan C source γ R).truncation u hu).terms.toList).atoms) :
    ∀ z ∈ (t.geometry.room u.sign u.band).fringe,
      t.MainDemandAt (plan C source γ R).working s a z := by
  rcases (derivativeResponse_raw_transition u.sign s u.band u.prefixValues a _).mp occurs with
    ⟨rfl,rfl⟩ | ⟨l,mem,rfl,rfl⟩
  · have parent := parent_mem_outputLabels F C γ (coeff C) R hu
    exact fun _ hz => Or.inl ⟨_, _, rfl, parent, BandRoom.fringe_subset_belowSide _ hz⟩
  · have child := (plan C source γ R).child_use u hu l (Finset.mem_toList.mp mem)
    exact fun _ hz => Or.inr ⟨_, child, rfl, rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩), hz⟩

/-- The selected source responds at the prepared working request.
Restriction preserves the exact label bounds and truncations, and
the input test keeps all its numerical controls.
Source: `03-separation.tex:91–112,132–147`, `04-calculus.tex:46–77,288–354`. -/
theorem controlled (R Q : PacketRequest m n k b) (h : ready C source γ R Q)
    (ι : Type) (A : ControlledPacketTests F b (plan C source γ Q).working ι)
    (seed : ∀ q, PacketFlagEvaluation (currentCore C γ) (A.test q))
    (covers : A.Covers (plan C source γ Q).comparisons)
    (selected : (rooms C source γ).familyRoom Q ι A)
    (taylor : OrdinaryTaylorControl A (plan C source γ Q).working.taylorOrder) :
    ∃ B : FlagPacketResponse A seed,
      (admission C source γ).accepts Q ι B.family B.evaluation ∧
      (rooms C source γ).familyRoom Q ι B.family ∧
      Nonempty (OrdinaryTaylorControl B.family (plan C source γ Q).working.taylorOrder) ∧
      (∀ j, (B.family.test j).ordinary = (A.test j).ordinary) ∧
      (∀ j, (A.test j).workingAnchor ≤ (B.family.test j).workingAnchor) ∧
      PlannedCuts (plan C source γ Q) B ∧
      (∀ L, L.GrowthExtension Q → PacketLabelGrowth B.family B.evaluation L
        ((datumOn C γ source.data).uniform_forward_anchors.growthBound L)) ∧ B.KeepsJoins := by
  let V := source.path
  obtain ⟨O,accepted,inRoom,jets,ordinary,anchors,cuts,growth,keepsO⟩ :=
    V.controlled_response _ _ (source_ready C source γ h) ι
      (baseFamily C source γ Q A) (baseSeed C source γ Q A seed) covers selected taylor
  have enough := displayedSourceRequest_growthExtension_base F C γ (coeff C) (rep C) source.data Q
  let old := displayedResponse C source γ Q A seed O (growth _ enough)
  have cut := displayedResponse_cuts C source γ Q A seed O (growth _ enough) cuts
  let restricted := fun q => onFactors γ (O.evaluation q) (paid C source γ Q)
  let bound := derivativeSourceIntersection_bounds (PacketRequest.refines_refl _) rfl
    old.family restricted old.evaluation (fun _ _ _ _ => Subset.rfl) old.bounds
    O.bounds.threshold O.bounds.threshold_expressions
    (fun q z time => onFactors_coverAt γ (O.evaluation q) (paid C source γ Q)
      (O.bounds.coverage q z time)) (by
      intro u hu q s a mem
      rw [cut.1 u hu] at mem
      exact transition_covered C source γ Q (restricted q) u hu s a mem)
  let out : FlagPacketResponse A seed := {old with
    evaluation := fun q => evaluate γ (O.evaluation q) (paid C source γ Q)
    bounds := bound
    seed_coverage := fun q z time =>
      derivativeSourceIntersection_coverAt (PacketRequest.refines_refl _) (restricted q)
        (old.evaluation q)
        (onFactors_coverAt γ (O.evaluation q) (paid C source γ Q) (O.seed_coverage q z time))
        (old.seed_coverage q z time)
    cutoff_overlap := old.cutoff_overlap
    lifts := old.lifts }
  have kept : (rooms C source γ).familyRoom Q ι out.family := by
    change source.path.rooms.familyRoom (demandOn C γ source.data Q) ι
      (O.family.weaken (PacketRequest.refines_refl _) rfl)
    rw [sameCut_family]
    exact inRoom
  have taylorOut : Nonempty (OrdinaryTaylorControl out.family (plan C source γ Q).working.taylorOrder) := by
    change Nonempty (OrdinaryTaylorControl (O.family.weaken (PacketRequest.refines_refl _) rfl)
      (sourcePlan C source γ Q).working.taylorOrder)
    rw [sameCut_family]
    exact jets
  have keepsOut : out.KeepsJoins :=
    ⟨fun q k => keepsO.1 q k, fun q s k u hu hv => keepsO.2 q s k u
      (by rw [(O.family.test q).geometry.common_start]; exact
        ((O.family.test q).commonStart_le_weakenCut
          (displayedPlan_refines_base F C γ (coeff C) (rep C) source.data Q)).trans_lt hu) hv⟩
  refine ⟨out,⟨O.family,O.evaluation,accepted,rfl,HEq.rfl⟩,kept,taylorOut,ordinary,anchors,
    ⟨cut.1,cut.2⟩,?_,keepsOut⟩
  intro L le
  have original := growth (displayedFactorDemand C γ L)
    ((displayedFactorDemand_growthExtension_source F C γ (coeff C) (rep C) L).trans
      ((displayedSourceRequest_growthExtension F C γ (coeff C) (rep C) le).trans enough))
  have retained := displayedLabelGrowth_ofFactorDemand F C γ (coeff C) (rep C) (paid C source γ Q)
    ι O.family O.evaluation _ L
    (le.refines.1.trans (Finset.subset_union_left.trans Finset.subset_union_left)) original
  exact derivativeSourceIntersection_growth (PacketRequest.refines_refl _) rfl
    old.family restricted old.evaluation L _ retained

#print axioms transition_covered
#print axioms controlled

end Hilbert16.CleanRoom.Calculation.Exponential
