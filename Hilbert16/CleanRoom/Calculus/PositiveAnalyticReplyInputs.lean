import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.CompletedRawTaylorTree
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.CleanedTransitions
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEvaluate
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticListJoint
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticListRule
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticMemberInputs
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticMemberTransitions
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticNarrowingThreshold
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOutputColumns
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOutputSources
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticParentLetters
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReadingCleaned
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReplyGrowth
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReplyPremises
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticRetag
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.Tools.JointLawSmallerItems
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.CoreTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
import Hilbert16.OrdinaryPacketPackages.Affine.Words
import Hilbert16.PacketCalculus.SourceRequirements
import Hilbert16.Retest.FormalArray
/-! # The members' transition data in a reply

In a reply of the analytic rule the members are estimated on the list's family at their common demand
(`PositiveAnalytic.memberFamily`), read at the frame's terminal marks, with the bounds of the joint estimates read at
those marks (`PositiveAnalytic.markedBounds`). The children which the output retains are canonical, so they lie below
`max 0 M + 1` (`PositiveAnalytic.outputTerms_lt`); the demand of the frame and the members has every member transition
of the output's transitions (`PositiveAnalytic.memberDemand_transitions`) and only words up to the output's longest
(`PositiveAnalytic.memberDemand_words_le`); and the members' zero children and canonical children at those transitions
are demanded by it. So the members' transition data which the output's bounds ask hold given a reading of the members
whose request reaches the distance of the cleaned transitions, the cleaned transitions of the members on the reading
family past that distance, label growth of the members, side weights over the rate of the list, and at the last band
positive members and the fit of the coefficients (`PositiveAnalytic.replyTransitionInputs_of_reading`).
Source: `03-separation.tex:91–147`; `04-calculus.tex:46–77,95–158,245–313,494–537,616–652`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial Hilbert16.AnalyticOperations
open Hilbert16.CleanRoom.JointGrowth Hilbert16.FramePolynomial

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}

section Demands

variable (H : RegularOperation A B) (rm : Room A H.domain) (Q S : PacketRequest m n k b)

/-- The children which the output retains above a prefix lie below `max 0 M + 1`. -/
theorem outputTerms_lt {sign : Bool} {j : Fin m} {μ : Space j.val} {M c : ℝ} (hc : c ∈ outputTerms H rm sign j μ M) :
    c < max 0 M + 1 := by
  have h := (((sourcePrefixTruncation (core H rm).tree sign j μ M).exact_terms c).mp hc).2
  exact h

/-- The demand of the frame and the members has every member transition of the output's transitions. -/
theorem memberDemand_transitions {t : TransitionRequest m} (ht : t ∈ S.transitions) {t' : TransitionRequest m}
    (ht' : t' ∈ memberTransitions A t) : t' ∈ (memberDemand H Q S).transitions :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, ht'⟩)

/-- The demand of the frame and the members has only words up to the output's longest. -/
theorem memberDemand_words_le : ∀ w ∈ (memberDemand H Q S).derivatives, w.length ≤ S.derivatives.sup List.length :=
  fun _ hw => OrdinaryPacketPackages.mem_wordsUpTo.mp hw

end Demands

section Output

variable (H : RegularOperation A B) (rm : Room A H.domain) {Q : PacketRequest m n k b} {ι : Type}
  (Af : ControlledPacketTests F b Q ι) (S : PacketRequest m n k b)

variable {Y' : Fin (s + 1) → FrameAtom C} {start : ∀ e i, PacketEvaluation (Y' e).core ((memberFamily H Af S).test i)}
  {Good : ∀ (R : PacketRequest m n k b) (T : PacketTest F n b R) (e : Fin (s + 1)), PacketEvaluation (Y' e).core T → Prop}
  (J : FrameEstimates (memberFamily H Af S) (s + 1) Y' start Good) (h₀ : (Y' 0).core = C)
  (hm : ∀ e, (Y' e.succ).core = A.core e)
  (cutoffs : ∀ e (src : PacketSourceIndex (J.bounds e).toUniformPacketBounds), src.term.mechanism.joinIndex = none)
  (marks : ∀ e, TerminalMarksFree (A.core e).toPacketAtlas)
  (backgrounds : ∀ e l, TerminalMarksFree ((A.core e).backgroundAtlas l))

/-- The bounds of a member in a reply, read at the frame's terminal marks. -/
abbrev markedBounds (e : Fin s) :
    DifferentiatedPacketBounds (memberFamily H Af S) (fun i => markedMember J h₀ hm marks backgrounds i e) :=
  (retagJoint (fun i => (frameEvaluation J h₀ i).terminalLift) marks backgrounds
    (analyticJointEstimates_of_frameEstimates J h₀ hm cutoffs)).member e

/-- **The members' transition data in a reply, from a reading.** The members' transition data which the output's
bounds ask (`exists_output_differentiatedBounds_of_frame`) hold given
* a reading of the members from the backstep of the list, whose cuts lie at least `D₀ ≥ 0` before the members' cuts;
* below the last band, the cleaned transition of every member on the reading family at the points at least `D₀` past
  its cuts, at the members' own cuts in the reply;
* label growth of the members at a request `L` containing their demand and asking its words, and side weights at least
  four times the growth constant over the rate of the list;
* at the last band, positive members and the room of the demand fitting the coefficients of their canonical children.
The zero children and the canonical children of the member prefixes are demanded by the need. -/
theorem replyTransitionInputs_of_reading {β : ℝ}
    (reading : MemberReading H (memberFamily H Af S) (markedMember J h₀ hm marks backgrounds) β
      (S.derivatives.sup List.length))
    {D₀ : ℝ} (hD : 0 ≤ D₀) (hβ : Q.backstep ≤ β) (hcut : Q.backstep + D₀ ≤ β + reading.request.backstep)
    (past : ∀ t (ht : t ∈ S.transitions), t.band.val + 1 < m → ∀ e, ∃ (K : ℝ) (Hx : RateThreshold m), 0 ≤ K ∧
      (∀ c ∈ Hx.comparisons, ∃ u ∈ reading.family.threshold.comparisons, c.1 = u.1) ∧
      ∀ i, ∀ z ∈ (reading.family.test i).admittedRegion Hx t.sign t.band .fringe,
        (reading.family.test i).workingAnchor - reading.request.backstep + D₀ ≤ z.re →
        ∀ word ∈ reading.request.derivatives,
          ‖transitionRemainderJet (reading.evaluation i e) ⟨t.sign, t.band, 0, memberBudget A t⟩
              (((markedBounds H Af S J h₀ hm cutoffs marks backgrounds e).transition _
                (memberDemand_transitions H Q S ht (zero_mem_memberTransitions t))).truncation.terms.filter
                  (0 ≤ ·)) word z‖ ≤
            K * Real.exp (-(memberBudget A t) *
              (((reading.family.test i).geometry.determination t.sign t.band).scale t.band z).re))
    {L : PacketRequest m n k b} {Kg : ℝ} (hL : (memberRequest A (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H) S).Refines L)
    (G : ∀ e, PacketLabelGrowth (memberFamily H Af S) (fun i => markedMember J h₀ hm marks backgrounds i e) L Kg)
    (hKg : 0 ≤ Kg) (wordsL : (memberDemand H Q S).derivatives ⊆ L.derivatives)
    (side : ∀ i, 4 * Kg ≤ listSideRate H (outputTerms H rm) ((childDemand H Q S).derivatives.sup List.length)
      S.transitions * ((memberFamily H Af S).test i).geometry.sideWeight)
    (positive : ∀ t ∈ S.transitions, t.band.val + 1 = m → ∀ e, (A.core e).tree.array.IsPositive)
    (fits : ∀ t ∈ S.transitions, t.band.val + 1 = m → ∀ e, ∀ α ∈ sourcePrefixes A t.sign t.band.castSucc t.prefixValues,
      ∀ c ∈ (sourcePrefixTruncation (A.core e).tree t.sign t.band α (memberBudget A t)).terms,
      ∀ hc : (PacketLabel.child t.band α c).1 = Fin.last m,
        closure (memberDemand H Q S).ordinary.larger ⊆
          ((A.core e).coefficient t.sign ((PacketLabel.child t.band α c).terminalExponent hc)).domain) :
    MemberTransitionInputs ((memberFamily H Af S).weaken (childDemand_refines H Q S) rfl)
      (fun e i => (markedMember J h₀ hm marks backgrounds i e).weaken (childDemand_refines H Q S)) H (outputTerms H rm)
      S.transitions := by
  have mem : ∀ t ∈ S.transitions, ∀ ν ∈ sourcePrefixes A t.sign t.band.castSucc t.prefixValues,
      (⟨t.sign, t.band, ν, memberBudget A t⟩ : TransitionRequest m) ∈ memberTransitions A t :=
    fun _ _ ν hν => List.mem_map.mpr ⟨ν, Finset.mem_toList.mpr hν, rfl⟩
  refine memberTransitionInputs_of_bounds (memberFamily H Af S) (fun e i => markedMember J h₀ hm marks backgrounds i e)
    (markedBounds H Af S J h₀ hm cutoffs marks backgrounds) (childDemand_refines H Q S) rfl H (outputTerms H rm)
    S.transitions (fun _ _ _ hc => outputTerms_lt H rm hc)
    (fun _ ht _ ht' => memberDemand_transitions H Q S ht ht') (childDemand_words H Q S)
    (fun t ht e i ν hν z hz => memberRequest_zeroChildDemand_admitted (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H)
      (PacketRequest.refines_refl _) (memberFamily H Af S) ht (mem t ht ν hν) e _ i z hz)
    (fun t ht hj e => ?_) G hKg wordsL (Hd := ⟨[]⟩) (fun _ h => by simp at h)
    (fun t ht _ e i α hα c hc z hz => memberRequest_childDemand_admitted (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H) hL
      (memberFamily H Af S) ht (mem t ht α hα) e _ i c hc z hz)
    side positive fits
  obtain ⟨K, Hx, hK, hx, hpast⟩ := past t ht hj e
  obtain ⟨Hc, hc, hcl⟩ := reading.cleanedTransition_of_bounds e (markedBounds H Af S J h₀ hm cutoffs marks backgrounds e)
    hj (memberDemand_transitions H Q S ht (zero_mem_memberTransitions t)) hD hβ hcut (memberDemand_words_le H Q S) hx
    hpast
  exact ⟨K, Hc, hK, hc, hcl⟩

end Output

section List

variable (H : RegularOperation A B) {u : ℕ} {W : ListRequest m n k u b} {ι : Type}
  {Af : ControlledPacketTests F b W.controls ι} (S : PacketRequest m n k b) {L : Fin u → FrameAtom C}
  (BL : OwnEstimates W Af L) (place : Option (Fin s) → Fin u)
  {start : ∀ e i, PacketEvaluation (L (slotIndex place e)).core ((memberFamily H Af S).test i)}
  {Good : ∀ (R : PacketRequest m n k b) (T : PacketTest F n b R) (e : Fin (s + 1)),
    PacketEvaluation (L (slotIndex place e)).core T → Prop}
  (J : FrameEstimates (memberFamily H Af S) (s + 1) (fun e => L (slotIndex place e)) start Good)
  (h₀ : (L (slotIndex place 0)).core = C) (hm : ∀ e, (L (slotIndex place e.succ)).core = A.core e)
  (marks : ∀ e, TerminalMarksFree (A.core e).toPacketAtlas)
  (backgrounds : ∀ e l, TerminalMarksFree ((A.core e).backgroundAtlas l))
  (reads : ∀ e, ReadsEstimates (BL.bounds (slotIndex place e)) (J.bounds e))
  (G' : Fin u → PacketRequest m n k b → ℝ)
  (growth : ∀ x Q, Q.Refines (W.member x) →
    PacketLabelGrowth (Af.withItems (W.items x)) (BL.evaluation x) Q (G' x Q))
  (paid : ∀ o, (memberRequest A (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H) S).Refines (W.member (place o)))

/-- The growth constant of the members in a reply: the sum over the members of the list's growth constants at their
places, at the demand of the frame and the members. It reads only the demand and the list's growth. -/
def memberGrowthConstant : ℝ :=
  ∑ e : Fin s, |G' (place (some e)) (memberRequest A (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H) S)|

theorem memberGrowthConstant_nonneg : 0 ≤ memberGrowthConstant H S place G' :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

include paid in
/-- The terminal children used by a member are among the new labels of its demand over the empty request. -/
theorem terminalMemberChild_fits (hcore : ∀ e : Fin s, (L (place (some e))).core = A.core e)
    (fits : ∀ e sign (α : PacketLabel m) (h : α.1 = Fin.last m),
      PacketRequest.NewLabel (L e).core (PacketRequest.empty W.controls.ordinary)
        { W.member e with ordinaryDomainRequirements := [] } sign α →
      closure W.controls.ordinary.larger ⊆ ((L e).core.coefficient sign (α.terminalExponent h)).domain)
    {t : TransitionRequest m} (ht : t ∈ S.transitions) (e : Fin s) {α : Space t.band.val}
    (hα : α ∈ sourcePrefixes A t.sign t.band.castSucc t.prefixValues) {c : ℝ}
    (hc : c ∈ (sourcePrefixTruncation (A.core e).tree t.sign t.band α (memberBudget A t)).terms)
    (hlast : (PacketLabel.child t.band α c).1 = Fin.last m) :
    closure (memberDemand H W.controls S).ordinary.larger ⊆
      ((A.core e).coefficient t.sign ((PacketLabel.child t.band α c).terminalExponent hlast)).domain := by
  let t' : TransitionRequest m := ⟨t.sign, t.band, α, memberBudget A t⟩
  have ht' : t' ∈ memberTransitions A t := List.mem_map.mpr ⟨α, Finset.mem_toList.mpr hα, rfl⟩
  let use : PacketDomainUse m := ⟨t.sign, PacketLabel.child t.band α c, none, t.band, .fringe⟩
  have huse : use ∈ (memberRequest A (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H) S).domainUses :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, List.mem_flatMap.mpr ⟨t', ht',
      List.mem_flatMap.mpr ⟨e, List.mem_finRange e,
        List.mem_map.mpr ⟨c, List.mem_cons_of_mem _ (Finset.mem_toList.mpr hc), rfl⟩⟩⟩⟩)
  have hnew : PacketRequest.NewLabel (L (place (some e))).core (PacketRequest.empty W.controls.ordinary)
      { W.member (place (some e)) with ordinaryDomainRequirements := [] } t.sign (PacketLabel.child t.band α c) :=
    Or.inr (Or.inl ⟨use, (paid (some e)).2.2.2.1 use huse, by simp [PacketRequest.empty], rfl, rfl⟩)
  have room := fits (place (some e)) t.sign (PacketLabel.child t.band α c) hlast hnew
  rw [hcore e] at room
  exact room

include reads paid in
/-- The marked member reads the canonical terms of the list at each transition of the member demand. -/
theorem markedMember_transition_terms
    (cutoffs : ∀ e (src : PacketSourceIndex (J.bounds e).toUniformPacketBounds), src.term.mechanism.joinIndex = none)
    (canonical : ∀ o t ht, ((BL.bounds (place o)).transition t ht).truncation.terms =
      (sourcePrefixTruncation (L (place o)).core.tree t.sign t.band t.prefixValues t.budget).terms)
    (e : Fin s) (t : TransitionRequest m) (ht : t ∈ (memberDemand H W.controls S).transitions) :
    ((markedBounds H Af S J h₀ hm cutoffs marks backgrounds e).transition t ht).truncation.terms =
      (sourcePrefixTruncation (A.core e).tree t.sign t.band t.prefixValues t.budget).terms := by
  have ht' : t ∈ (W.member (place (some e))).transitions :=
    (paid (some e)).2.2.2.2.2.2.1 t ht
  have cast_terms {K K' : PacketCore Tag F n b} (h : K = K')
      {E : ∀ i, PacketEvaluation K ((memberFamily H Af S).test i)}
      (U : DifferentiatedPacketBounds (memberFamily H Af S) E) :
      ((U.transition t ht).truncation.terms =
        (sourcePrefixTruncation K.tree t.sign t.band t.prefixValues t.budget).terms) →
      (((boundsCastCore h U).transition t ht).truncation.terms =
        (sourcePrefixTruncation K'.tree t.sign t.band t.prefixValues t.budget).terms) := by
    cases h
    exact id
  change (((boundsCastCore (hm e) (J.bounds e.succ)).transition t ht).truncation.terms = _)
  apply cast_terms
  rw [(reads e.succ).transition t ht' ht]
  exact canonical (some e) t ht'

include reads growth paid in
/-- **The members' label growth in a reply.** Frame estimates at the demand of the frame and the members which read the
estimates of the list give every member, read at the frame's terminal marks, label growth at that demand with the
growth constant of the members. -/
theorem markedMembers_labelGrowth (e : Fin s) :
    PacketLabelGrowth (memberFamily H Af S) (fun i => markedMember J h₀ hm marks backgrounds i e)
      (memberRequest A (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H) S) (memberGrowthConstant H S place G') := by
  have hK : G' (slotIndex place e.succ) (memberRequest A (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H) S) ≤
      memberGrowthConstant H S place G' :=
    (le_abs_self _).trans (Finset.single_le_sum
      (f := fun e' : Fin s => |G' (place (some e')) (memberRequest A (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H) S)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ e))
  exact packetLabelGrowth_mono hK (packetLabelGrowth_retag (marks e) (backgrounds e)
    (fun i => (frameEvaluation J h₀ i).terminalLift)
    (packetLabelGrowth_cast (hm e) ((reads e.succ).growth _ _ (growth (slotIndex place e.succ) _ (paid (some e))))))

end List

section Controls

variable (H : RegularOperation A B) (rm : Room A H.domain) {v : ℕ}
  (operand : Option (Fin s) → Fin v) (G : Fin v → PacketRequest m n k b → ℝ)

/-- The growth of the output from the common demand on the frame and the members at each smaller request. -/
def analyticListGrowth (S : PacketRequest m n k b) : ℝ :=
  (1 + wordBound A S) * (∑ e : Fin (s + 1),
    |G (slotIndex operand e) (memberRequest A (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H) S)| + 1)

theorem analyticListGrowth_shape (shape : ∀ e P Q, P.SameGrowthShape Q → G e P = G e Q)
    {S S' : PacketRequest m n k b} (h : S.SameGrowthShape S') :
    analyticListGrowth H operand G S = analyticListGrowth H operand G S' := by
  have hg : (∑ e : Fin (s + 1), |G (slotIndex operand e) (memberRequest A (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H) S)|) =
      ∑ e : Fin (s + 1), |G (slotIndex operand e) (memberRequest A (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H) S')| :=
    Finset.sum_congr rfl fun e _ => congrArg abs (shape (slotIndex operand e) _ _
      (memberRequest_sameGrowthShape A (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H) h))
  unfold analyticListGrowth
  rw [wordBound_sameGrowthShape A h, hg]

theorem analyticListGrowth_eq_of_places {u : ℕ} (place : Option (Fin s) → Fin u)
    (G' : Fin u → PacketRequest m n k b → ℝ) (growth : ∀ o, G' (place o) = G (operand o))
    (S : PacketRequest m n k b) : analyticListGrowth H place G' S = analyticListGrowth H operand G S := by
  have hg (e : Fin (s + 1)) : G' (slotIndex place e) = G (slotIndex operand e) := by
    refine Fin.cases ?_ (fun i => ?_) e
    · exact growth none
    · exact growth (some i)
  unfold analyticListGrowth
  simp only [hg]

/-- Choose the side weight from the member growth and the tree's side rate before the family. -/
def analyticSideWeight (S : PacketRequest m n k b) : ℝ :=
  max 1 (4 * memberGrowthConstant H S operand G /
    listSideRate H (outputTerms H rm) (S.derivatives.sup List.length) S.transitions)

theorem analyticSideWeight_positive (S : PacketRequest m n k b) :
    0 < analyticSideWeight H rm operand G S :=
  zero_lt_one.trans_le (le_max_left _ _)

theorem analyticSideWeight_shape
    (shape : ∀ e P Q, P.SameGrowthShape Q → G e P = G e Q) {S S' : PacketRequest m n k b}
    (h : S.SameGrowthShape S') : analyticSideWeight H rm operand G S = analyticSideWeight H rm operand G S' := by
  have hg : memberGrowthConstant H S operand G = memberGrowthConstant H S' operand G := by
    unfold memberGrowthConstant
    exact Finset.sum_congr rfl fun e _ => congrArg abs (shape (operand (some e)) _ _
      (memberRequest_sameGrowthShape A (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H) h))
  unfold analyticSideWeight
  rw [hg, h.2.2.1, h.2.2.2]

theorem memberGrowthConstant_le_of_sideWeight {u : ℕ} {W : ListRequest m n k u b} {ι : Type}
    (Af : ControlledPacketTests F b W.controls ι) (S : PacketRequest m n k b)
    (place : Option (Fin s) → Fin u) (G' : Fin u → PacketRequest m n k b → ℝ)
    (growth : ∀ o, G' (place o) = G (operand o))
    (side : analyticSideWeight H rm operand G S ≤ W.controls.minimumSideWeight) (i : ι) :
    4 * memberGrowthConstant H S place G' ≤
      listSideRate H (outputTerms H rm) ((childDemand H W.controls S).derivatives.sup List.length)
        S.transitions * ((memberFamily H Af S).test i).geometry.sideWeight := by
  have hg : memberGrowthConstant H S place G' = memberGrowthConstant H S operand G := by
    unfold memberGrowthConstant
    exact Finset.sum_congr rfl fun e _ => congrArg abs (congrFun (growth (some e)) _)
  have hs : analyticSideWeight H rm operand G S ≤ (Af.test i).geometry.sideWeight :=
    side.trans (Af.test i).side_weight_guard
  have rate := listSideRate_pos H (outputTerms H rm) (S.derivatives.sup List.length) S.transitions
  change 4 * memberGrowthConstant H S place G' ≤
    listSideRate H (outputTerms H rm) (S.derivatives.sup List.length) S.transitions * (Af.test i).geometry.sideWeight
  rw [hg, mul_comm (listSideRate H (outputTerms H rm) (S.derivatives.sup List.length) S.transitions)]
  exact (div_le_iff₀ rate).mp ((le_max_right _ _).trans hs)

variable (cap : TransitionRequest m → ℝ)

private def bandCeilingValues (S : PacketRequest m n k b) (j : Fin m) : Finset ℝ := by
  classical
  exact insert 1 ((S.transitions.toFinset.filter fun t => t.band = j).image cap)

private theorem bandCeilingValues_nonempty (S : PacketRequest m n k b) (j : Fin m) :
    (bandCeilingValues cap S j).Nonempty := by
  classical
  exact ⟨1, Finset.mem_insert_self _ _⟩

/-- A ceiling at a band meets all the bounds required by transitions at that band. -/
def analyticBandCeiling (S : PacketRequest m n k b) (j : Fin m) : ℝ :=
  (bandCeilingValues cap S j).min' (bandCeilingValues_nonempty cap S j)

set_option maxHeartbeats 600000 in
theorem analyticBandCeiling_positive (positive : ∀ t, 0 < cap t) (S : PacketRequest m n k b) (j : Fin m) :
    0 < analyticBandCeiling cap S j := by
  classical
  have h := Finset.min'_mem (bandCeilingValues cap S j) (bandCeilingValues_nonempty cap S j)
  change analyticBandCeiling cap S j ∈ insert 1 ((S.transitions.toFinset.filter fun t => t.band = j).image cap) at h
  rcases Finset.mem_insert.mp h with h | h
  · rw [h]
    exact zero_lt_one
  · obtain ⟨t, -, ht⟩ := Finset.mem_image.mp h
    rw [← ht]
    exact positive t

theorem analyticBandCeiling_le (S : PacketRequest m n k b) {t : TransitionRequest m} (ht : t ∈ S.transitions) :
    analyticBandCeiling cap S t.band ≤ cap t := by
  classical
  apply Finset.min'_le
  exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem cap (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ht, rfl⟩))

theorem analyticBandCeiling_band (S S' : PacketRequest m n k b) (j : Fin m)
    (same : ∀ t : TransitionRequest m, t.band = j → (t ∈ S.transitions ↔ t ∈ S'.transitions)) :
    analyticBandCeiling cap S j = analyticBandCeiling cap S' j := by
  classical
  have sets : (S.transitions.toFinset.filter fun t => t.band = j) =
      (S'.transitions.toFinset.filter fun t => t.band = j) := by
    ext t
    simp only [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => ⟨(same t h.2).mp h.1, h.2⟩, fun h => ⟨(same t h.2).mpr h.1, h.2⟩⟩
  have values : bandCeilingValues cap S j = bandCeilingValues cap S' j := by
    unfold bandCeilingValues
    rw [sets]
  simp only [analyticBandCeiling, values]

/-- A bound for the extra exponential cost of deleting a negative child
at a member's zero prefix, fixed by the trees and the output transition.
Source: `04-calculus.tex:510–532`. -/
def cleanupBudget (A : PacketTuple C s) (t : TransitionRequest m) : ℝ :=
  1 + |memberBudget A t + 1| + ∑ e, |childLowerBound (A.core e).tree t.sign t.band 0|

theorem cleanupBudget_positive (A : PacketTuple C s) (t : TransitionRequest m) : 0 < cleanupBudget A t :=
  add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg one_pos (abs_nonneg _))
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem cleanupBudget_le_bound (A : PacketTuple C s) (t : TransitionRequest m) (e : Fin s) {a : ℝ}
    (term : a ∈ (sourcePrefixTruncation (A.core e).tree t.sign t.band 0 (memberBudget A t)).terms) :
    memberBudget A t + 1 - a ≤ cleanupBudget A t := by
  have child := ((sourcePrefixTruncation (A.core e).tree t.sign t.band 0 (memberBudget A t)).exact_terms a).mp term
  have lower := childLowerBound_le (A.core e).tree t.sign t.band 0 child.1
  have sumLe : |childLowerBound (A.core e).tree t.sign t.band 0| ≤
      ∑ q, |childLowerBound (A.core q).tree t.sign t.band 0| :=
    Finset.single_le_sum (fun q _ => abs_nonneg (childLowerBound (A.core q).tree t.sign t.band 0))
      (Finset.mem_univ e)
  unfold cleanupBudget
  linarith only [lower, le_abs_self (memberBudget A t + 1),
    neg_le_abs (childLowerBound (A.core e).tree t.sign t.band 0), sumLe]

/-- The native decay rate at the band pays the finite extra cost once the
reply's angle is under this ceiling. Source: `04-calculus.tex:510–532`. -/
def cleanupCeiling (A : PacketTuple C s) (rate : Fin m → ℝ) (t : TransitionRequest m) : ℝ :=
  rate t.band / (2 * cleanupBudget A t)

theorem cleanupCeiling_positive (A : PacketTuple C s) {rate : Fin m → ℝ}
    (positive : ∀ j, 0 < rate j) (t : TransitionRequest m) :
    0 < cleanupCeiling A rate t :=
  div_pos (positive _) (mul_pos two_pos (cleanupBudget_positive A t))

theorem cleanupRateRoom_of_bandCeiling (A : PacketTuple C s) {rate : Fin m → ℝ}
    {S : PacketRequest m n k b} {t : TransitionRequest m} (ht : t ∈ S.transitions) {θ : ℝ}
    (ceiling : θ ≤ analyticBandCeiling (cleanupCeiling A rate) S t.band) :
    2 * θ * cleanupBudget A t ≤ rate t.band := by
  have fit : θ ≤ rate t.band / (2 * cleanupBudget A t) :=
    ceiling.trans (analyticBandCeiling_le (cleanupCeiling A rate) S ht)
  have paid := (le_div_iff₀ (mul_pos two_pos (cleanupBudget_positive A t))).mp fit
  simpa only [mul_left_comm θ (2 : ℝ), mul_assoc] using paid

/-- The demands on the family's contours, using the side floor of the cleanup estimates and the ceilings of their
individual transitions. -/
def analyticContourLimits (shape : ∀ e P Q, P.SameGrowthShape Q → G e P = G e Q) (sideFloor : ℝ)
    (positive : ∀ t, 0 < cap t) : AnalyticContourLimits m n k b where
  side S := max sideFloor (analyticSideWeight H rm operand G S)
  ceil := analyticBandCeiling cap
  side_positive S := (analyticSideWeight_positive H rm operand G S).trans_le (le_max_right _ _)
  ceil_positive := analyticBandCeiling_positive cap positive
  side_shape S S' h := by rw [analyticSideWeight_shape H rm operand G shape h]
  ceil_shape S S' h := funext fun j => analyticBandCeiling_band cap S S' j (fun t _ => by rw [h.2.2.1])
  ceil_band := analyticBandCeiling_band cap

end Controls

end Hilbert16.CleanRoom.PositiveAnalytic

#print axioms Hilbert16.CleanRoom.PositiveAnalytic.outputTerms_lt
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.memberDemand_transitions
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.memberDemand_words_le
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.replyTransitionInputs_of_reading
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.memberGrowthConstant_nonneg
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.analyticListGrowth_shape
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.analyticListGrowth_eq_of_places
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.analyticSideWeight_shape
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.memberGrowthConstant_le_of_sideWeight
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.analyticBandCeiling_le
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.cleanupBudget_le_bound
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.cleanupCeiling_positive
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.cleanupRateRoom_of_bandCeiling
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.analyticContourLimits
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.terminalMemberChild_fits
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.markedMember_transition_terms
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.markedMembers_labelGrowth
