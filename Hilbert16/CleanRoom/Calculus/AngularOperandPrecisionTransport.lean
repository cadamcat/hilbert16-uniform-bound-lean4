import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.LabelGrowthShape
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularListPrecision
import Hilbert16.CleanRoom.Calculus.AngularRestrictionPrecision
import Hilbert16.CleanRoom.Calculus.ResponseNumerical
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.Tools.JointLawListMembers
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawOperandMap
import Hilbert16.CleanRoom.Tools.JointLawSmallerItems
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
/-! # Transfer selected source precision through a single operand -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.FramePolynomial

variable {Tag : Type} {m n k u v : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b} {ι : Type}

variable {W : ListRequest m n k u b} {A : ControlledPacketTests F b W.controls ι} {L : Fin u → FrameAtom C}
  {B : OwnEstimates W A L}

/-- Assemble the scalar member on exactly the operand output bounds. -/
theorem ListMember.of_operand_with_exact_bounds {Z : FrameAtom C} {e : Fin u} {U : PacketRequest m n k b}
    {E' : ∀ i, PacketEvaluation Z.core ((A.withItems U).test i)} {B' : DifferentiatedPacketBounds (A.withItems U) E'}
    (out : OperandOutput (P := L e) (B.bounds e) B') (rates : CommonFar A A.threshold) {g : PacketRequest m n k b → ℝ}
    (growth : ∀ Q, Q.Refines (W.controls.withItems U) → PacketLabelGrowth (A.withItems U) E' Q (g Q)) :
    ∃ (cut : RateThreshold m) (M : ListMember B cut Z U g), CommonFar A cut ∧
      (∀ d ∈ cut.comparisons, ∃ t ∈ A.threshold.comparisons, d.1 = t.1) ∧ M.evaluation = E' ∧
      M.bounds.sourcePrecision = B'.sourcePrecision ∧ M.bounds.joinPrecision = B'.joinPrecision ∧
      (∀ prop : ∀ E'' : ∀ i, PacketEvaluation Z.core ((A.withItems U).test i),
          DifferentiatedPacketBounds (A.withItems U) E'' → Prop,
        prop E' B' → prop M.evaluation M.bounds) ∧
      ∀ {S} {E'' : ∀ i, PacketEvaluation Z.core ((A.withItems S).test i)}
        {B'' : DifferentiatedPacketBounds (A.withItems S) E''}, ReadsEstimates M.bounds B'' → ReadsEstimates B' B'' := by
  refine ⟨B'.threshold, {
    evaluation := E'
    bounds := B'
    growth := growth
    ready := fun _ _ h => h
    own_losses := numericalSourceLosses_of_rate_family E' B' rates
    source_origin := fun src => ?_
    factor_transport := ?_
    source_room := fun src j hj => ?_
    column := fun i v h => out.safe i v (h e) }, fun d hd => ?_, B'.threshold_expressions,
    rfl, rfl, rfl, (fun _ h => h), fun reads => reads⟩
  · rcases joined : src.term.mechanism.joinIndex with _ | j
    · obtain ⟨s, none, member, sign, band, active, cost⟩ := out.sources src joined
      exact ⟨e, s, member, sign, band, none.symm, fun z hz _ => ⟨active hz, fun _ => cost z hz⟩⟩
    · obtain ⟨s, some, member, sign, band, active, _⟩ := out.joins src j joined
      exact ⟨e, s, member, sign, band, some.symm, fun z hz _ => ⟨active hz, fun h => (Option.some_ne_none j h).elim⟩⟩
  · obtain ⟨κ, offset, hκ, hoffset, cutoffs, joins⟩ := out.cross
    exact ⟨κ, offset, hκ, hoffset,
      fun η c η' c' hη hc hη' hc' i sign j z cost _ hz _ scales h =>
        cutoffs η c η' c' hη hc hη' hc' i sign j z cost hz scales (h e),
      fun η c hη hc w i sign j z _ h => joins η c hη hc w i sign j z (h e)⟩
  · obtain ⟨s, some, member, _, _, _, reserve⟩ := out.joins src j hj
    have h := B.join_room e s j some
    generalize (B.bounds e).joinReserve * (s.term.precision * s.term.costLower) = room at h reserve
    rw [member] at h
    exact h.trans reserve
  · obtain ⟨t, ht, same⟩ := B'.threshold_expressions d hd
    exact same ▸ rates t ht

theorem ListMember.of_operand_with_precision {Z : FrameAtom C} {e : Fin u} {U : PacketRequest m n k b}
    {E' : ∀ i, PacketEvaluation Z.core ((A.withItems U).test i)} {B' : DifferentiatedPacketBounds (A.withItems U) E'}
    (out : OperandOutput (P := L e) (B.bounds e) B') (rates : CommonFar A A.threshold) {g : PacketRequest m n k b → ℝ}
    (growth : ∀ Q, Q.Refines (W.controls.withItems U) → PacketLabelGrowth (A.withItems U) E' Q (g Q)) :
    ∃ (cut : RateThreshold m) (M : ListMember B cut Z U g), CommonFar A cut ∧
      (∀ d ∈ cut.comparisons, ∃ t ∈ A.threshold.comparisons, d.1 = t.1) ∧ M.evaluation = E' ∧
      M.bounds.sourcePrecision = B'.sourcePrecision ∧ M.bounds.joinPrecision = B'.joinPrecision ∧
      ∀ {S} {E'' : ∀ i, PacketEvaluation Z.core ((A.withItems S).test i)}
        {B'' : DifferentiatedPacketBounds (A.withItems S) E''}, ReadsEstimates M.bounds B'' → ReadsEstimates B' B'' := by
  obtain ⟨cut, M, far, names, evaluation, source, join, _, reads⟩ :=
    ListMember.of_operand_with_exact_bounds out rates growth
  exact ⟨cut, M, far, names, evaluation, source, join, reads⟩

namespace OperandMap

variable {P Z : FrameAtom C} (f : OperandMap P Z) {G : PacketRequest m n k b → ℝ}

/-- An operand map transports a relation between its input and output precision numbers,
with the source and output requests fixed before the family. -/
def EstimatesWithPrecision (transport : PacketRequest m n k b → PacketRequest m n k b → ℝ → ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ {ι : Type} (R O : PacketRequest m n k b) (paid : (f.map.prepare R).Refines O)
    (A : ControlledPacketTests F b O ι) (E : ∀ i, PacketEvaluation P.core (A.test i)) (K : ℝ)
    (B : DifferentiatedPacketBounds A E), PacketLabelGrowth A E (f.map.prepare R) K →
    f.map.sideNeed R K ≤ R.minimumSideWeight →
    ∃ (E' : ∀ i, PacketEvaluation Z.core
        ((A.weaken (PacketRequest.overlay_refines_right ((f.map.refines R).trans paid)) rfl).test i))
      (B' : DifferentiatedPacketBounds
        (A.weaken (PacketRequest.overlay_refines_right ((f.map.refines R).trans paid)) rfl) E'),
      transport R O B.sourcePrecision B.joinPrecision B'.sourcePrecision B'.joinPrecision ∧
      OperandOutput B B' ∧
      (∀ i c, (E' i).cutoffDomain c ⊆ (E i).cutoffDomain (f.cutoffs c) ∧ ∀ word z, z ∈ (E' i).cutoffDomain c →
        ((E' i).cutoff c).jet word z = ((E i).cutoff (f.cutoffs c)).jet word z) ∧
      ∀ Q K', Q.GrowthExtension R → PacketLabelGrowth A E (f.map.prepare Q) K' →
        PacketLabelGrowth (A.weaken (PacketRequest.overlay_refines_right ((f.map.refines R).trans paid)) rfl) E' Q
          (f.map.growthTransport Q K')

set_option maxHeartbeats 800000 in
/-- A scalar which is computed from a member of an estimated list, at its own demands.
Source: `03-separation.tex:91–112,132–205`; `04-calculus.tex:46–77,95–158,288–402,407–452`. -/
theorem member_exists_with_precision
    {transport : PacketRequest m n k b → PacketRequest m n k b → ℝ → ℝ → ℝ → ℝ → Prop}
    (estimates : f.EstimatesWithPrecision transport) {B : OwnEstimates W A L} {e : Fin u} (same : L e = P)
    (shape : ∀ Q Q', Q.SameGrowthShape Q' → G Q = G Q') (rates : CommonFar A A.threshold)
    (grows : ∀ Q, Q.Refines (W.member e) → PacketLabelGrowth (A.withItems (W.items e)) (B.evaluation e) Q (G Q))
    (S : PacketRequest m n k b) (paid : (f.need G S).Refines (W.member e)) :
    ∃ (cut : RateThreshold m) (M : ListMember B cut Z S (f.growth G)), CommonFar A cut ∧
      (∀ d ∈ cut.comparisons, ∃ t ∈ A.threshold.comparisons, d.1 = t.1) ∧
      transport (raisedDemand f.map G S) (W.member e) (B.bounds e).sourcePrecision
        (B.bounds e).joinPrecision M.bounds.sourcePrecision M.bounds.joinPrecision ∧
      (∀ i, (M.evaluation i).lift = (B.evaluation e i).lift) ∧
      (∀ i c, (M.evaluation i).cutoffDomain c ⊆
          (evaluationCastCore (congrArg FrameAtom.core same) (B.evaluation e i)).cutoffDomain (f.cutoffs c) ∧
        ∀ word z, z ∈ (M.evaluation i).cutoffDomain c → ((M.evaluation i).cutoff c).jet word z =
          ((evaluationCastCore (congrArg FrameAtom.core same) (B.evaluation e i)).cutoff (f.cutoffs c)).jet word z) ∧
      (∀ t ht, (M.bounds.transition t ht).truncation =
        sourcePrefixTruncation Z.core.tree t.sign t.band t.prefixValues t.budget) ∧
      ∀ l sign j t ht ht' matchAt, (M.bounds.background_transition l sign j t ht matchAt).truncation =
        moveCut (sameAtlas (L e) Z) ((B.bounds e).background_transition l sign j t ht' matchAt).truncation := by
  subst same
  let R := raisedDemand f.map G S
  let O := W.member e
  have whole : R.Refines O := (f.map.refines R).trans paid
  have raised : f.map.prepare R = (f.map.prepare S).raiseSideWeight (f.map.sideNeed S (G (f.map.prepare S))) :=
    f.need_eq G S
  have constant : G (f.map.prepare R) = G (f.map.prepare S) := shape _ _ (by rw [raised]; exact ⟨rfl, rfl, rfl, rfl⟩)
  have side : f.map.sideNeed R (G (f.map.prepare R)) ≤ R.minimumSideWeight := by
    rw [constant]
    exact (f.map.sideNeed_raiseSideWeight S _ _).le.trans (le_max_right _ _)
  let U := R.overlay O
  let Good (T : ControlledPacketTests F b (W.controls.withItems U) ι) : Prop :=
    ∃ (E' : ∀ i, PacketEvaluation Z.core (T.test i)) (B' : DifferentiatedPacketBounds T E'),
      transport R O (B.bounds e).sourcePrecision (B.bounds e).joinPrecision
        B'.sourcePrecision B'.joinPrecision ∧
      OperandOutput (P := L e) (B.bounds e) B' ∧
      (∀ i c, (E' i).cutoffDomain c ⊆ (B.evaluation e i).cutoffDomain (f.cutoffs c) ∧
        ∀ word z, z ∈ (E' i).cutoffDomain c →
          ((E' i).cutoff c).jet word z = ((B.evaluation e i).cutoff (f.cutoffs c)).jet word z) ∧
      ∀ Q, Q.Refines (W.controls.withItems U) → PacketLabelGrowth T E' Q (f.growth G Q)
  have fits : (W.controls.withItems U).Refines (W.controls.withItems (W.items e)) :=
    PacketRequest.overlay_refines_right (S := R) (Q := O) whole
  have good : Good ((A.withItems (W.items e)).weaken fits rfl) := by
    obtain ⟨E', B', precision, out, cutoffs, labels⟩ :=
      estimates R O paid (A.withItems (W.items e)) (B.evaluation e) _ (B.bounds e) (grows _ paid) side
    refine ⟨E', B', precision, out, cutoffs, fun Q small => ?_⟩
    have inside : (Q.overlay R).Refines R :=
      ⟨small.1, Finset.Subset.refl _, small.2.2.1, small.2.2.2.1, le_rfl, fun _ => le_rfl, small.2.2.2.2.2.2.1,
        Finset.Subset.refl _, le_rfl, le_rfl, le_rfl, subset_rfl, subset_rfl, fun _ h => h⟩
    have extension : (Q.overlay R).GrowthExtension R := ⟨inside, rfl, small.2.2.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have grown := labels (Q.overlay R) _ extension
      (grows _ ((f.map.prepare_growthExtension _ _ extension).refines.trans paid))
    have equal : f.growth G (Q.overlay R) = f.growth G Q := f.growth_sameShape shape _ _ ⟨rfl, rfl, rfl, rfl⟩
    rw [← equal]
    exact PacketLabelGrowth.of_sameShape (L := Q) (L' := Q.overlay R) ⟨rfl, rfl, rfl, rfl⟩ grown
  have placed : Good (A.withItems U) := cast (congrArg Good (withItems_weaken A fits)) good
  obtain ⟨E', B', precision, out, cutoffs, labels⟩ := placed
  have demands : (W.controls.withItems S).Refines (W.controls.withItems U) := by
    have inner := (refines_iff.mp whole).2
    exact DemandsIn.refines ⟨subset_rfl, subset_rfl, fun _ h => h, fun _ h => h, inner.normalizations, inner.named⟩
  obtain ⟨cut, M, far, names, _, sourceMember, joinMember, reading⟩ := ListMember.of_operand_with_precision out rates labels
  obtain ⟨M', reads, sourceRestricted, joinRestricted⟩ := M.restrict_with_precision demands
  have read := reading reads
  have last := out.read read fun _ h => h
  have kept : transport R O (B.bounds e).sourcePrecision (B.bounds e).joinPrecision
      M'.bounds.sourcePrecision M'.bounds.joinPrecision := by
    rw [sourceRestricted, joinRestricted, sourceMember, joinMember]
    exact precision
  refine ⟨cut, M', far, names, kept, last.lift, fun i c => ?_, last.transition, last.background⟩
  obtain ⟨inside, jets⟩ := cutoffs i c
  have domain := (read.cutoffDomain i c).subset
  exact ⟨domain.trans inside, fun word z hz => (read.cutoff i c word z).trans (jets word z (domain hz))⟩

#print axioms member_exists_with_precision

end OperandMap

end Hilbert16.CleanRoom.JointGrowth
