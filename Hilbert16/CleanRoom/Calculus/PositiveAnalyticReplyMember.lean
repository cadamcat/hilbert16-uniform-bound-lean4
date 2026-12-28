import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.CompletedRawTaylorTree
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.AngularRestrictionPrecision
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticBounds
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticColumnGrowth
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEvaluate
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticFactorTransport
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticFrameFields
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticListJoint
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticListMember
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticListRule
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOutputColumns
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOutputSources
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReplyGrowth
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReplyInputs
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReplyPremises
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticRetag
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticSourceOrigin
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWindow
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.Tools.JointLawListMembers
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawPolynomialSeed
import Hilbert16.CleanRoom.Tools.JointLawPolynomialSeededReply
import Hilbert16.CleanRoom.Tools.JointLawSmallerItems
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.CoreTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
import Hilbert16.OrdinaryPacketPackages.Affine.Words
/-! # The output as a member of the list in a reply

In a reply the output has differentiated bounds on the members' family weakened to the output's demand with the uses
of the source plans (`PositiveAnalytic.exists_output_differentiatedBounds_of_frame`). Restricted to the output's own
demand these bounds live on the list's family at that demand, and there they read the output's bounds. Every field of
a member of the list comes from the list: label growth through the members' demand at every smaller request
(`PositiveAnalytic.sourceRequest_refines_memberRequest`), the sources, columns and column growth from those of the list,
and the own losses from the loss event. The transport of the factors reads the ready cut of the reply
(`PositiveAnalytic.exists_listMember_of_output`).
Source: `03-separation.tex:149–205`; `04-calculus.tex:59–72,101–127,407–452`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.AnalyticOperations
open Hilbert16.CleanRoom.JointGrowth Hilbert16.FramePolynomial

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}

/-- The source request of a request lies in the demand of the frame and the members at it. -/
theorem sourceRequest_refines_memberRequest (A : PacketTuple C s) (tree : PacketTree m n b) (Q : PacketRequest m n k b) :
    (sourceRequest A Q).Refines (memberRequest A tree Q) := by
  refine ⟨subset_rfl, subset_rfl, derivatives_subset_wordsUpTo Q, fun u hu => ?_, le_rfl, fun _ => le_rfl,
    fun _ h => List.mem_append_left _ h, subset_rfl, le_rfl, le_rfl, le_rfl, subset_rfl, subset_rfl, fun _ h => h⟩
  change u ∈ Q.domainUses ++ sourceDomainUses A Q.domainUses at hu
  change u ∈ ((Q.domainUses ++ Q.transitions.flatMap (analyticTransitionUses C tree)) ++
      sourceDomainUses A (Q.domainUses ++ Q.transitions.flatMap (analyticTransitionUses C tree))) ++
    Q.transitions.flatMap (memberChildUses A)
  refine List.mem_append_left _ ?_
  rcases List.mem_append.mp hu with hu | hu
  · exact List.mem_append_left _ (List.mem_append_left _ hu)
  · refine List.mem_append_right _ ?_
    unfold sourceDomainUses at hu ⊢
    obtain ⟨w, hw, huw⟩ := List.mem_flatMap.mp hu
    exact List.mem_flatMap.mpr ⟨w, List.mem_append_left _ hw, huw⟩

/-! ### Casts of cores -/

section Casts

variable {ι : Type}

/-- Cutoff agreement with a seed passes through a cast of the core to the cast of the seed. -/
theorem cutoffSeedAgreement_cast_iff {K K' : PacketCore Tag F n b} (h : K = K') {U V : PacketRequest m n k b}
    {T : PacketTest F n b U} {S' : PacketTest F n b V} (E : PacketEvaluation K T) (seed : PacketFlagEvaluation K' S') :
    CutoffSeedAgreement (evaluationCastCore h E) seed ↔ CutoffSeedAgreement E (flagCastCore h.symm seed) := by
  subst h
  exact Iff.rfl

/-- Cutoff agreement with a seed cast twice is agreement with the seed cast once. -/
theorem cutoffSeedAgreement_flagCastCore_trans {K₁ K₂ K₃ : PacketCore Tag F n b} (h₁ : K₁ = K₂) (h₂ : K₂ = K₃)
    {U V : PacketRequest m n k b} {T : PacketTest F n b U} {S' : PacketTest F n b V} {E : PacketEvaluation K₃ T}
    (seed : PacketFlagEvaluation K₁ S') (h : CutoffSeedAgreement E (flagCastCore h₂ (flagCastCore h₁ seed))) :
    CutoffSeedAgreement E (flagCastCore (h₁.trans h₂) seed) := by
  subst h₁
  subst h₂
  exact h

/-- Cutoff agreement with a seed passes to estimates which read the cutoffs. -/
theorem cutoffSeedAgreement_of_reads {K : PacketCore Tag F n b} {R R' : PacketRequest m n k b}
    {T : ControlledPacketTests F b R ι} {T' : ControlledPacketTests F b R' ι} {E : ∀ i, PacketEvaluation K (T.test i)}
    {Bd : DifferentiatedPacketBounds T E} {E' : ∀ i, PacketEvaluation K (T'.test i)}
    {Bd' : DifferentiatedPacketBounds T' E'} (reads : ReadsEstimates Bd Bd') (i : ι) {V : PacketRequest m n k b}
    {S' : PacketTest F n b V} {seed : PacketFlagEvaluation K S'} (h : CutoffSeedAgreement (E i) seed) :
    CutoffSeedAgreement (E' i) seed := by
  intro c word z hz hs
  rw [reads.cutoff i c word z]
  exact h c word z (by rw [← reads.cutoffDomain i c]; exact hz) hs

/-- The background cuts of bounds cast to another core are the moved cuts. -/
theorem boundsCastCore_background_truncation {K K' : PacketCore Tag F n b} (h : K = K') {R : PacketRequest m n k b}
    {T : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation K (T.test i)} (Bd : DifferentiatedPacketBounds T E)
    (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m) (ht : t ∈ R.transitions) (hm : t.Matches sign j 0) :
    ((boundsCastCore h Bd).background_transition l sign j t ht hm).truncation =
      moveCut (congrArg PacketCore.backgroundAtlas h) (Bd.background_transition l sign j t ht hm).truncation := by
  subst h
  rfl

end Casts

section Member

variable {u : ℕ} {W : ListRequest m n k u b} {ι : Type} {Af : ControlledPacketTests F b W.controls ι}
  {L : Fin u → FrameAtom C} (BL : OwnEstimates W Af L) (place : Option (Fin s) → Fin u)
  (H : RegularOperation A B) (rm : Room A H.domain) (free : rm.free = C.freeDomain) (S : PacketRequest m n k b)
  {start : ∀ e i, PacketEvaluation (L (slotIndex place e)).core ((memberFamily H Af S).test i)}
  {Good : ∀ (R : PacketRequest m n k b) (T : PacketTest F n b R) (e : Fin (s + 1)),
    PacketEvaluation (L (slotIndex place e)).core T → Prop}
  (J : FrameEstimates (memberFamily H Af S) (s + 1) (fun e => L (slotIndex place e)) start Good)
  (h₀ : (L (slotIndex place 0)).core = C) (hm : ∀ e, (L (slotIndex place e.succ)).core = A.core e)
  (cutoffs : ∀ e (src : PacketSourceIndex (J.bounds e).toUniformPacketBounds), src.term.mechanism.joinIndex = none)
  (reads : ∀ e, ReadsEstimates (BL.bounds (slotIndex place e)) (J.bounds e))
  (marks : ∀ e, TerminalMarksFree (A.core e).toPacketAtlas)
  (backgrounds : ∀ e l, TerminalMarksFree ((A.core e).backgroundAtlas l))
  (window : ι → RateThreshold m)
  (ready : ∀ i, ∀ᶠ u in atTop,
    (window i).Ready (((memberFamily H Af S).weaken (childDemand_refines H W.controls S) rfl).test i).path u)
  (covers : ∀ i sign α z,
    (((memberFamily H Af S).weaken (childDemand_refines H W.controls S) rfl).test i).InWindow (window i) z.re →
    (((memberFamily H Af S).weaken (childDemand_refines H W.controls S) rfl).test i).MainDemandAt
      (childDemand H W.controls S) sign α z →
    z ∈ outputDomain H (((memberFamily H Af S).weaken (childDemand_refines H W.controls S) rfl).test i)
      ((frameEvaluation J h₀ i).weaken (childDemand_refines H W.controls S))
      (fun e => (retagMembers (fun i => (frameEvaluation J h₀ i).terminalLift) marks backgrounds
        (memberEvaluation J hm) i e).weaken (childDemand_refines H W.controls S)) sign α)
  {Hw : RateThreshold m}
  (Wz : ZeroPrefixWindow H (memberFamily H Af S)
    (retagMembers (fun i => (frameEvaluation J h₀ i).terminalLift) marks backgrounds (memberEvaluation J hm)) Hw
    ((childDemand H W.controls S).derivatives.sup List.length))
  (hlift : ∀ i e sign j, (retagMembers (fun i => (frameEvaluation J h₀ i).terminalLift) marks backgrounds
    (memberEvaluation J hm) i e).lift sign j = (frameEvaluation J h₀ i).lift sign j)
  {D : DifferentiatedPacketBounds ((memberFamily H Af S).weaken (childDemand_refines H W.controls S) rfl)
    (outputEvaluation H rm (childDemand_refines H W.controls S) rfl (memberFamily H Af S) (frameEvaluation J h₀)
      (retagMembers (fun i => (frameEvaluation J h₀ i).terminalLift) marks backgrounds (memberEvaluation J hm))
      window ready covers)}
  (hD : OutputBoundsSpec H rm (childDemand_refines H W.controls S) rfl (memberFamily H Af S) (frameEvaluation J h₀)
    (retagMembers (fun i => (frameEvaluation J h₀ i).terminalLift) marks backgrounds (memberEvaluation J hm))
    window ready covers (retagJoint (fun i => (frameEvaluation J h₀ i).terminalLift) marks backgrounds
      (analyticJointEstimates_of_frameEstimates J h₀ hm cutoffs)) (Hw := Hw) D)

include reads Wz hlift hD in
/-- **The output as a member of the list.** In a reply, the output's bounds restricted to the output's demand make the
output a member of the list at its demand, past one common threshold in the rates and gaps of the family and readied
by the output's bounds, with label growth `g` above the output's growth from the list at every smaller request, given
that the members' demand lies in the demand of every listed frame and member. Its bounds read the output's bounds. -/
theorem exists_listMember_of_output (common : CommonFar Af Af.threshold)
    (paid : ∀ o, (memberRequest A (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H) S).Refines (W.member (place o)))
    (G' : Fin u → PacketRequest m n k b → ℝ)
    (growth : ∀ x Q, Q.Refines (W.member x) →
      PacketLabelGrowth (Af.withItems (W.items x)) (BL.evaluation x) Q (G' x Q))
    (g : PacketRequest m n k b → ℝ)
    (hg : ∀ Q, Q.Refines (W.controls.withItems S) →
      (1 + wordBound A Q) * (∑ e : Fin (s + 1),
        |G' (slotIndex place e) (memberRequest A (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H) Q)| + 1) ≤ g Q) :
    ∃ (cut : RateThreshold m) (M : ListMember BL cut (analyticAtom H rm free) S g), CommonFar Af cut ∧
      (∀ d ∈ cut.comparisons, ∃ t ∈ Af.threshold.comparisons, d.1 = t.1) ∧ ReadsEstimates D M.bounds ∧
      M.bounds.sourcePrecision = D.sourcePrecision := by
  classical
  have paidI : ∀ e, (memberRequest A (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H) S).Refines (W.member (slotIndex place e)) := by
    intro e
    refine Fin.cases ?_ (fun e => ?_) e
    · exact paid none
    · exact paid (some e)
  have small : (W.controls.withItems S).Refines (childDemand H W.controls S) :=
    withItems_refines_withItems W.controls (refines_childUses C (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H) S)
  have whole : (W.controls.withItems S).Refines (memberDemand H W.controls S) :=
    withItems_refines_withItems W.controls (refines_memberRequest A (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H) S)
  have hR := restrictsTo_inner_with_precision (K := core H rm) (memberFamily H Af S) (childDemand_refines H W.controls S) rfl whole
    small rfl rfl rfl rfl
  rw [withItems_weaken Af whole] at hR
  obtain ⟨E', D', rd, source, _⟩ := hR _ D
  have commonS : CommonFar (Af.withItems S) (Af.withItems S).threshold := common
  refine ⟨D.threshold,
    { evaluation := E'
      bounds := D'
      growth := fun Q hQ => rd.growth Q _ (packetLabelGrowth_mono (hg Q hQ)
        (output_labelGrowth_of_list BL (slotIndex place) J h₀ hm cutoffs reads
          (fun i => (frameEvaluation J h₀ i).terminalLift) marks backgrounds H rm (childDemand_refines H W.controls S)
          rfl rfl window ready covers Wz hlift hD G' growth (hQ.trans small)
          (sourceRequest_refines_memberRequest A _ Q) (fun _ hw => OrdinaryPacketPackages.mem_wordsUpTo.mpr hw)
          (fun e => memberRequest_refines_of A _ hQ (paidI e)) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (fun e => (le_abs_self _).trans (Finset.single_le_sum
            (f := fun e' => |G' (slotIndex place e') (memberRequest A (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H) Q)|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ e)))))
      ready := fun i v hv => by
        rw [rd.threshold]
        exact hv
      own_losses := numericalSourceLossesOn_of_bounds commonS D'
      source_origin := fun src => ?_
      factor_transport := ?_
      source_room := fun src j hj => ?_
      column := fun i v hv => rd.column i v (output_column_of_list BL (slotIndex place) J h₀ hm cutoffs reads
        (fun i => (frameEvaluation J h₀ i).terminalLift) marks backgrounds H rm (childDemand_refines H W.controls S)
        rfl window ready covers hD i v hv) }, fun e he => ?_, fun e he => ?_, rd, source⟩
  · obtain ⟨mid, member, sign, band, join, cost, _, active⟩ := rd.source src
    obtain ⟨x, old, member', sign', band', join', active'⟩ := outputSource_from_list BL (slotIndex place) J h₀ hm
      cutoffs reads (fun i => (frameEvaluation J h₀ i).terminalLift) marks backgrounds H rm
      (childDemand_refines H W.controls S) rfl window ready covers hD mid
    exact ⟨x, old, member'.trans member, sign'.trans sign, band'.trans band, join.trans join', fun z hz _ =>
      ⟨(active' z (active z hz)).1, fun _ => (congrFun cost z).trans (active' z (active z hz)).2⟩⟩
  · obtain ⟨κ, offset, hκ, hoff, cuts, joins⟩ := output_factor_transport_of_list BL (slotIndex place) J h₀ hm
      cutoffs reads (fun i => (frameEvaluation J h₀ i).terminalLift) marks backgrounds H rm
      (childDemand_refines H W.controls S) rfl rfl (childDemand_source_refines H W.controls S)
      window ready covers Wz (childDemand_words H W.controls S) hlift (fun _ _ _ => rfl) hD
    have hκ₀ : 0 ≤ κ := zero_le_one.trans hκ
    refine ⟨κ, offset, hκ₀, hoff, ?_, ?_⟩
    · intro η c η' c' hη hc hη' hc' i sign j z cost hcost hz hready _ h
      exact rd.factors _ _ _ _ _ _ _ (cuts η c _ _ hη hc
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hη') hκ₀)
        (add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hc') hκ₀) le_rfl)
        i sign j z cost hcost hz hready h)
    · intro η c hη hc w i sign j z hready h
      exact rd.join_factors _ _ _ _ _ _ _ (joins η c _ _ hη hc le_rfl le_rfl w i sign j z
        hready h)
  · obtain ⟨old, -, -, -, join, -, -, -⟩ := rd.source src
    exact absurd ((join.symm.trans hj).symm.trans (output_sources_cutoff BL (slotIndex place) J h₀ hm cutoffs reads
      (fun i => (frameEvaluation J h₀ i).terminalLift) marks backgrounds H rm (childDemand_refines H W.controls S)
      rfl window ready covers hD old)) (Option.some_ne_none j)
  · obtain ⟨t, ht, het⟩ := D.threshold_expressions e he
    rw [het]
    exact common t ht
  · exact D.threshold_expressions e he

include reads in
/-- The output's lift is the lift of the list's frame. -/
theorem output_lift (i : ι) :
    (outputEvaluation H rm (childDemand_refines H W.controls S) rfl (memberFamily H Af S) (frameEvaluation J h₀)
      (retagMembers (fun i => (frameEvaluation J h₀ i).terminalLift) marks backgrounds (memberEvaluation J hm))
      window ready covers i).lift = (BL.evaluation (place none) i).lift :=
  (evaluationCastCore_lift h₀ (J.evaluation 0 i)).trans ((reads 0).lift i)

variable {v : ℕ} {Y : Fin v → FrameAtom C} (c₀ : Fin v) (input : Fin s → Fin v) (isContext : (Y c₀).core = C)
  (isInput : ∀ e, (Y (input e)).core = A.core e) (same : ∀ o, L (place o) = Y (o.elim c₀ input))
  (Es : ∀ i, PacketFlagEvaluation (core H rm) ((Af.withItems S).test i))
  (hseed : ∀ o i, CutoffSeedAgreement (evaluationCastCore (congrArg FrameAtom.core (same o)) (BL.evaluation (place o) i))
    (operandSeed H rm c₀ input isContext isInput (Es i) o))

include reads hseed in
/-- The frame's cutoffs agree with the frame's seed read from the seed of the output. -/
theorem frame_seedAgreement (i : ι) : CutoffSeedAgreement (frameEvaluation J h₀ i) (frameSeed H rm (Es i)) := by
  have h0 : CutoffSeedAgreement (evaluationCastCore (congrArg FrameAtom.core (same none)) (BL.evaluation (place none) i))
      (flagCastCore isContext.symm (frameSeed H rm (Es i))) := hseed none i
  have h1 := (cutoffSeedAgreement_cast_iff (congrArg FrameAtom.core (same none)) _ _).mp h0
  have h2 := cutoffSeedAgreement_flagCastCore_trans _ _ _ h1
  exact (cutoffSeedAgreement_cast_iff h₀ (J.evaluation 0 i) (frameSeed H rm (Es i))).mpr
    (cutoffSeedAgreement_of_reads (reads 0) i h2)

include reads hseed in
/-- A member's cutoffs agree with the member's seed read from the seed of the output. -/
theorem member_seedAgreement (i : ι) (e : Fin s) :
    CutoffSeedAgreement (memberEvaluation J hm i e) (memberSeed H rm e (Es i)) := by
  have h0 : CutoffSeedAgreement
      (evaluationCastCore (congrArg FrameAtom.core (same (some e))) (BL.evaluation (place (some e)) i))
      (flagCastCore (isInput e).symm (memberSeed H rm e (Es i))) := hseed (some e) i
  have h1 := (cutoffSeedAgreement_cast_iff (congrArg FrameAtom.core (same (some e))) _ _).mp h0
  have h2 := cutoffSeedAgreement_flagCastCore_trans _ _ _ h1
  exact (cutoffSeedAgreement_cast_iff (hm e) (J.evaluation e.succ i) (memberSeed H rm e (Es i))).mpr
    (cutoffSeedAgreement_of_reads (reads e.succ) i h2)

include reads hseed in
/-- **The output's cutoffs agree with its seed**: those of the frame with the frame's seed, those of a member with the
member's seed, and both seeds are read from the seed of the output. -/
theorem output_seedAgreement (i : ι) :
    CutoffSeedAgreement (outputEvaluation H rm (childDemand_refines H W.controls S) rfl (memberFamily H Af S)
      (frameEvaluation J h₀)
      (retagMembers (fun i => (frameEvaluation J h₀ i).terminalLift) marks backgrounds (memberEvaluation J hm))
      window ready covers i) (Es i) := by
  intro c word z hz hs
  rcases c with c | ⟨e, c'⟩
  · exact frame_seedAgreement BL place H rm S J h₀ reads c₀ input isContext isInput same Es hseed i c word z hz hs
  · have spec := (memberSeed_spec H rm e (Es i)).2 c'
    rw [← spec.2 word z]
    exact member_seedAgreement BL place H rm S J hm reads c₀ input isContext isInput same Es hseed i e c' word z hz
      (by rw [spec.1]; exact hs)

include reads Wz hlift hD hseed in
/-- **The output as a member of the list, with the clauses of a reply.** As `exists_listMember_of_output`, and the
member has the lift of the output's seed, agrees with its cutoffs, cuts its transitions canonically and its background
transitions as the list's frame. -/
theorem exists_listMember_reply_withFloor (common : CommonFar Af Af.threshold)
    (paid : ∀ o, (memberRequest A (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H) S).Refines (W.member (place o)))
    (G' : Fin u → PacketRequest m n k b → ℝ)
    (growth : ∀ x Q, Q.Refines (W.member x) →
      PacketLabelGrowth (Af.withItems (W.items x)) (BL.evaluation x) Q (G' x Q))
    (g : PacketRequest m n k b → ℝ)
    (hg : ∀ Q, Q.Refines (W.controls.withItems S) →
      (1 + wordBound A Q) * (∑ e : Fin (s + 1),
        |G' (slotIndex place e) (memberRequest A (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H) Q)| + 1) ≤ g Q)
    (hlifts : ∀ i, (BL.evaluation (place none) i).lift = (Es i).lift) :
    ∃ (cut : RateThreshold m) (M : ListMember BL cut (analyticAtom H rm free) S g),
      (∀ r : ℝ, 0 < r → r ≤ 1 → (∀ e, r ≤ (J.bounds e).sourcePrecision) → r / 2 ≤ M.bounds.sourcePrecision) ∧
      CommonFar Af cut ∧
      (∀ d ∈ cut.comparisons, ∃ t ∈ Af.threshold.comparisons, d.1 = t.1) ∧
      (∀ i, (M.evaluation i).lift = (Es i).lift) ∧ (∀ i, CutoffSeedAgreement (M.evaluation i) (Es i)) ∧
      (∀ t ht, (M.bounds.transition t ht).truncation =
        sourcePrefixTruncation (analyticAtom H rm free).core.tree t.sign t.band t.prefixValues t.budget) ∧
      ∀ l sign j t ht ht' matchAt, (M.bounds.background_transition l sign j t ht matchAt).truncation =
        moveCut (sameAtlas (L (place none)) (analyticAtom H rm free))
          ((BL.bounds (place none)).background_transition l sign j t ht' matchAt).truncation := by
  obtain ⟨cut, M, hcommon, hcomp, rd, source⟩ := exists_listMember_of_output BL place H rm free S J h₀ hm cutoffs reads marks
    backgrounds window ready covers Wz hlift hD common paid G' growth g hg
  refine ⟨cut, M, ?_, hcommon, hcomp, fun i => ?_, fun i => ?_, fun t ht => ?_, fun l sign j t ht ht' hmt => ?_⟩
  · intro r pos one paid
    rw [source]
    apply hD.source_floor r pos one
    · exact (paid 0).trans_eq (boundsCastCore_source_data h₀ (J.bounds 0)).1.symm
    · intro e
      change r ≤ (boundsCastCore (hm e) (J.bounds e.succ)).sourcePrecision
      rw [(boundsCastCore_source_data (hm e) (J.bounds e.succ)).1]
      exact paid e.succ
  · exact (rd.lift i).trans ((output_lift BL place H rm S J h₀ hm reads marks backgrounds window ready covers i).trans
      (hlifts i))
  · exact cutoffSeedAgreement_of_reads rd i
      (output_seedAgreement BL place H rm S J h₀ hm reads marks backgrounds window ready covers c₀ input isContext
        isInput same Es hseed i)
  · exact (rd.transition t ht ht).trans (hD.transitions t ht)
  · exact (rd.background l sign j t ht ht hmt).trans ((hD.backgrounds l sign j t ht hmt).trans
      ((boundsCastCore_background_truncation h₀ (J.bounds 0) l sign j t _ hmt).trans
        (congrArg (moveCut (congrArg PacketCore.backgroundAtlas h₀)) ((reads 0).background l sign j t ht' _ hmt))))

include reads Wz hlift hD hseed in
theorem exists_listMember_reply (common : CommonFar Af Af.threshold)
    (paid : ∀ o, (memberRequest A (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H) S).Refines (W.member (place o)))
    (G' : Fin u → PacketRequest m n k b → ℝ)
    (growth : ∀ x Q, Q.Refines (W.member x) →
      PacketLabelGrowth (Af.withItems (W.items x)) (BL.evaluation x) Q (G' x Q))
    (g : PacketRequest m n k b → ℝ)
    (hg : ∀ Q, Q.Refines (W.controls.withItems S) →
      (1 + wordBound A Q) * (∑ e : Fin (s + 1),
        |G' (slotIndex place e) (memberRequest A (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H) Q)| + 1) ≤ g Q)
    (hlifts : ∀ i, (BL.evaluation (place none) i).lift = (Es i).lift) :
    ∃ (cut : RateThreshold m) (M : ListMember BL cut (analyticAtom H rm free) S g), CommonFar Af cut ∧
      (∀ d ∈ cut.comparisons, ∃ t ∈ Af.threshold.comparisons, d.1 = t.1) ∧
      (∀ i, (M.evaluation i).lift = (Es i).lift) ∧ (∀ i, CutoffSeedAgreement (M.evaluation i) (Es i)) ∧
      (∀ t ht, (M.bounds.transition t ht).truncation =
        sourcePrefixTruncation (analyticAtom H rm free).core.tree t.sign t.band t.prefixValues t.budget) ∧
      ∀ l sign j t ht ht' matchAt, (M.bounds.background_transition l sign j t ht matchAt).truncation =
        moveCut (sameAtlas (L (place none)) (analyticAtom H rm free))
          ((BL.bounds (place none)).background_transition l sign j t ht' matchAt).truncation := by
  obtain ⟨cut, M, _, reply⟩ := exists_listMember_reply_withFloor BL place H rm free S J h₀ hm cutoffs reads
    marks backgrounds window ready covers Wz hlift hD c₀ input isContext isInput same Es hseed common paid G' growth g hg hlifts
  exact ⟨cut, M, reply⟩

#print axioms exists_listMember_reply_withFloor

end Member

end Hilbert16.CleanRoom.PositiveAnalytic

#print axioms Hilbert16.CleanRoom.PositiveAnalytic.sourceRequest_refines_memberRequest
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.exists_listMember_of_output
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.cutoffSeedAgreement_cast_iff
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.cutoffSeedAgreement_flagCastCore_trans
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.cutoffSeedAgreement_of_reads
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.boundsCastCore_background_truncation
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.output_lift
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.frame_seedAgreement
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.member_seedAgreement
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.output_seedAgreement
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.exists_listMember_reply
