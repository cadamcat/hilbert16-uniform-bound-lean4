import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticBounds
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEvaluate
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticFrameFields
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLabelGrowth
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticListJoint
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticListRule
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOutputGrowth
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOutputSources
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReplyPremises
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticRetag
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWindow
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.Tools.JointLawSmallerItems
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
import Hilbert16.OrdinaryPacketPackages.Affine.Words
/-! # The growth of the output in a reply

The demand of the frame and the members grows with the request: at a request whose items are among those of `S`, at
the same controls, it lies in every member request which contains the demand at `S`
(`PositiveAnalytic.memberRequest_refines_of`), and it reads only the labels, uses, transitions and words of the
request, as does the word bound (`PositiveAnalytic.memberRequest_sameGrowthShape`,
`PositiveAnalytic.wordBound_sameGrowthShape`). Label growth passes to larger constants, to equal cores and to other
terminal marks. In a reply the frame and the members read the growth of the list, so the output's labels at a smaller
request grow at most like the word bound times the list's growth at a demand containing the source request
(`PositiveAnalytic.output_labelGrowth_of_list`).
Source: `03-separation.tex:93–103,149–172`; `04-calculus.tex:59–71,101–109,288–306,623–640`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.AnalyticOperations
open Hilbert16.CleanRoom.JointGrowth Hilbert16.FramePolynomial
open scoped BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-! ### The demand of the frame and the members -/

section Requests

variable (A : PacketTuple C s) (tree : PacketTree m n b)

/-- **The demand at a smaller request.** At a request whose items are among those of `S` and whose controls are below
`O`, the demand of the frame and the members lies in every request at the controls `O` which contains the demand at
`S`. -/
theorem memberRequest_refines_of {O S X Q : PacketRequest m n k b} (hQ : Q.Refines (O.withItems S))
    (hS : (memberRequest A tree S).Refines (O.withItems X)) : (memberRequest A tree Q).Refines (O.withItems X) := by
  classical
  obtain ⟨qL, qJ, qD, qU, qW, qE, qT, qN, qJo, qTo, qB, qOs, qOl, qR⟩ := hQ
  obtain ⟨sL, -, sD, sU, -, -, sT, sN, -, -, -, -, -, sR⟩ := hS
  have hc : ∀ u ∈ (childUses C tree Q).domainUses, u ∈ (childUses C tree S).domainUses := by
    intro u hu
    change u ∈ Q.domainUses ++ Q.transitions.flatMap (analyticTransitionUses C tree) at hu
    change u ∈ S.domainUses ++ S.transitions.flatMap (analyticTransitionUses C tree)
    rcases List.mem_append.mp hu with hu | hu
    · exact List.mem_append_left _ (qU u hu)
    · obtain ⟨t, ht, hut⟩ := List.mem_flatMap.mp hu
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, qT t ht, hut⟩)
  refine ⟨?_, qJ, ?_, ?_, qW, qE, ?_, qN.trans sN, qJo, qTo, qB, qOs, qOl, fun U hU => sR U (qR U hU)⟩
  · intro x hx
    apply sL
    change x ∈ (childUses C tree Q).labels ∪ sourceLabels A (childUses C tree Q) at hx
    change x ∈ (childUses C tree S).labels ∪ sourceLabels A (childUses C tree S)
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Finset.mem_union_left _ (qL hx)
    · refine Finset.mem_union_right _ ?_
      unfold sourceLabels at hx ⊢
      obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_biUnion.mpr ⟨a, qL ha, hxa⟩
  · intro w hw
    apply sD
    have hw' := OrdinaryPacketPackages.mem_wordsUpTo.mp hw
    exact OrdinaryPacketPackages.mem_wordsUpTo.mpr (hw'.trans (Finset.sup_mono qD))
  · intro u hu
    apply sU
    change u ∈ ((childUses C tree Q).domainUses ++ sourceDomainUses A (childUses C tree Q).domainUses) ++
      Q.transitions.flatMap (memberChildUses A) at hu
    change u ∈ ((childUses C tree S).domainUses ++ sourceDomainUses A (childUses C tree S).domainUses) ++
      S.transitions.flatMap (memberChildUses A)
    rcases List.mem_append.mp hu with hu | hu
    · refine List.mem_append_left _ ?_
      rcases List.mem_append.mp hu with hu | hu
      · exact List.mem_append_left _ (hc u hu)
      · refine List.mem_append_right _ ?_
        unfold sourceDomainUses at hu ⊢
        obtain ⟨v, hv, huv⟩ := List.mem_flatMap.mp hu
        exact List.mem_flatMap.mpr ⟨v, hc v hv, huv⟩
    · obtain ⟨t, ht, hut⟩ := List.mem_flatMap.mp hu
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, qT t ht, hut⟩)
  · intro t ht
    apply sT
    change t ∈ Q.transitions ++ Q.transitions.flatMap (memberTransitions A) at ht
    change t ∈ S.transitions ++ S.transitions.flatMap (memberTransitions A)
    rcases List.mem_append.mp ht with ht | ht
    · exact List.mem_append_left _ (qT t ht)
    · obtain ⟨t', ht', htt⟩ := List.mem_flatMap.mp ht
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨t', qT t' ht', htt⟩)

/-- The demand of the frame and the members reads only the labels, uses, transitions and words of the request. -/
theorem memberRequest_sameGrowthShape {P P' : PacketRequest m n k b} (h : P.SameGrowthShape P') :
    (memberRequest A tree P).SameGrowthShape (memberRequest A tree P') := by
  obtain ⟨hl, hu, ht, hd⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [memberRequest, sourceRequest, childUses, sourceLabels, hl]
  · simp only [memberRequest, sourceRequest, childUses, hu, ht]
  · simp only [memberRequest, ht]
  · simp only [memberRequest, hd]

/-- The word bound reads only the labels and uses of the request. -/
theorem wordBound_sameGrowthShape {P P' : PacketRequest m n k b} (h : P.SameGrowthShape P') :
    wordBound A P = wordBound A P' := by
  obtain ⟨hl, hu, -, -⟩ := h
  simp only [wordBound, requestedPairs, hl, hu]

end Requests

/-! ### Label growth at larger constants, on equal cores and at other terminal marks -/

section Transport

variable {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι} {L : PacketRequest m n k b}

theorem packetLabelGrowthAt_mono {P : PacketCore Tag F n b} {E : ∀ i, PacketEvaluation P (T.test i)}
    {H : RateThreshold m} {K K' : ℝ} (hK : K ≤ K') (hg : PacketLabelGrowthAt T E L H K) :
    PacketLabelGrowthAt T E L H K' where
  raw_growth i sign j α word hw z hz :=
    (hg.raw_growth i sign j α word hw z hz).trans (growth_numerics hK
      ((T.test i).geometry.scale_re_positive (le_refl j)
        ((T.test i).admittedRegion_subset_domain H sign j .band hz.1)).le
      ((T.test i).path.enteringExceptional_nonnegative j))
  side_growth i sign j α word hw z hz hd :=
    (hg.side_growth i sign j α word hw z hz hd).trans (mul_le_mul_of_nonneg_right hK
      ((T.test i).geometry.scale_re_positive (le_refl j)
        ((T.test i).admittedRegion_subset_domain H sign j .fringe hz)).le)
  background_raw_growth i sign j α l hl word hw z hz hwin hd :=
    (hg.background_raw_growth i sign j α l hl word hw z hz hwin hd).trans (growth_numerics hK
      ((T.test i).geometry.scale_re_positive (le_refl j)
        (((T.test i).geometry.room sign j).belowSide_subset_domain hz)).le
      ((T.test i).path.enteringExceptional_nonnegative j))
  background_raw_side i sign j α l hl word hw z hz hwin hd :=
    (hg.background_raw_side i sign j α l hl word hw z hz hwin hd).trans (mul_le_mul_of_nonneg_right hK
      ((T.test i).geometry.scale_re_positive (le_refl j)
        (((T.test i).geometry.room sign j).belowSide_subset_domain
          (((T.test i).geometry.room sign j).fringe_subset_belowSide hz))).le)

theorem packetLabelGrowth_mono {P : PacketCore Tag F n b} {E : ∀ i, PacketEvaluation P (T.test i)} {K K' : ℝ}
    (hK : K ≤ K') (hg : PacketLabelGrowth T E L K) : PacketLabelGrowth T E L K' :=
  let ⟨H, hH, hg⟩ := hg
  ⟨H, hH, packetLabelGrowthAt_mono hK hg⟩

theorem packetLabelGrowth_cast {P P' : PacketCore Tag F n b} (hP : P = P') {E : ∀ i, PacketEvaluation P (T.test i)}
    {K : ℝ} (hg : PacketLabelGrowth T E L K) :
    PacketLabelGrowth T (fun i => evaluationCastCore hP (E i)) L K := by
  subst hP
  exact hg

/-- Label growth reads only jets and rooms, so it is that of the evaluation at other terminal marks. -/
theorem packetLabelGrowth_retag {K₀ : PacketCore Tag F n b} (marks : TerminalMarksFree K₀.toPacketAtlas)
    (backgrounds : ∀ l, TerminalMarksFree (K₀.backgroundAtlas l)) (tf : ι → Bool → Tag)
    {E : ∀ i, PacketEvaluation K₀ (T.test i)} {K : ℝ} (hg : PacketLabelGrowth T E L K) :
    PacketLabelGrowth T (retagFamily marks backgrounds tf E) L K :=
  let ⟨H, hH, hg⟩ := hg
  ⟨H, hH, ⟨hg.raw_growth, hg.side_growth, hg.background_raw_growth, hg.background_raw_side⟩⟩

end Transport

/-! ### The output's label growth in a reply -/

section Reply

variable {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}
  {u : ℕ} {W : ListRequest m n k u b} {ι : Type} {Af : ControlledPacketTests F b W.controls ι}
  {L : Fin u → FrameAtom C} (BL : OwnEstimates W Af L) {R : PacketRequest m n k b} {T : ControlledPacketTests F b R ι}
  (index : Fin (s + 1) → Fin u) {start : ∀ e i, PacketEvaluation (L (index e)).core (T.test i)}
  {Good : ∀ (R : PacketRequest m n k b) (T : PacketTest F n b R) (e : Fin (s + 1)),
    PacketEvaluation (L (index e)).core T → Prop}
  (J : FrameEstimates T (s + 1) (fun e => L (index e)) start Good) (h₀ : (L (index 0)).core = C)
  (hm : ∀ e, (L (index e.succ)).core = A.core e)
  (cutoffs : ∀ e (src : PacketSourceIndex (J.bounds e).toUniformPacketBounds), src.term.mechanism.joinIndex = none)
  (reads : ∀ e, ReadsEstimates (BL.bounds (index e)) (J.bounds e)) (tf : ι → Bool → Tag)
  (marks : ∀ e, TerminalMarksFree (A.core e).toPacketAtlas)
  (backgrounds : ∀ e l, TerminalMarksFree ((A.core e).backgroundAtlas l))
  (H : RegularOperation A B) (rm : Room A H.domain)
  {R' : PacketRequest m n k b} (h : R'.Refines R) (hB : R'.backstep = R.backstep)
  (htay : R'.taylorOrder = R.taylorOrder) (window : ι → RateThreshold m)
  (ready : ∀ i, ∀ᶠ u in atTop, (window i).Ready ((T.weaken h htay).test i).path u)
  (covers : ∀ i sign α z, ((T.weaken h htay).test i).InWindow (window i) z.re →
    ((T.weaken h htay).test i).MainDemandAt R' sign α z →
    z ∈ outputDomain H ((T.weaken h htay).test i) ((frameEvaluation J h₀ i).weaken h)
      (fun e => (retagMembers tf marks backgrounds (memberEvaluation J hm) i e).weaken h) sign α)
  {Hw : RateThreshold m}
  (Wz : ZeroPrefixWindow H T (retagMembers tf marks backgrounds (memberEvaluation J hm)) Hw
    (R'.derivatives.sup List.length))
  (hlift : ∀ i e sign j, (retagMembers tf marks backgrounds (memberEvaluation J hm) i e).lift sign j =
    (frameEvaluation J h₀ i).lift sign j)
  {D : DifferentiatedPacketBounds (T.weaken h htay) (outputEvaluation H rm h htay T (frameEvaluation J h₀)
    (retagMembers tf marks backgrounds (memberEvaluation J hm)) window ready covers)}
  (hD : OutputBoundsSpec H rm h htay T (frameEvaluation J h₀) (retagMembers tf marks backgrounds (memberEvaluation J hm))
    window ready covers (retagJoint tf marks backgrounds (analyticJointEstimates_of_frameEstimates J h₀ hm cutoffs))
    (Hw := Hw) D)

set_option maxHeartbeats 800000 in
include reads hB Wz hlift hD in
/-- **The output's label growth from the list.** In a reply where every member of the list has label growth at its own
demands with constants `G`, at a request `Q` smaller than the output's and a demand `Lq` of every listed member which
contains the source request of `Q` and its words, the output's labels at `Q` grow at most like
`(1 + wordBound A Q) (Kg + 1)` for any `Kg ≥ 0` above the list's growth at `Lq`. -/
theorem output_labelGrowth_of_list (G : Fin u → PacketRequest m n k b → ℝ)
    (growth : ∀ x Q, Q.Refines (W.member x) →
      PacketLabelGrowth (Af.withItems (W.items x)) (BL.evaluation x) Q (G x Q))
    {Q Lq : PacketRequest m n k b} (hQ : Q.Refines R') (hL : (sourceRequest A Q).Refines Lq)
    (hLw : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ Q.derivatives.sup List.length → w ∈ Lq.derivatives)
    (hLm : ∀ e, Lq.Refines (W.member (index e))) {Kg : ℝ} (hKg0 : 0 ≤ Kg) (hKg : ∀ e, G (index e) Lq ≤ Kg) :
    PacketLabelGrowth (T.weaken h htay)
      (outputEvaluation H rm h htay T (frameEvaluation J h₀) (retagMembers tf marks backgrounds (memberEvaluation J hm))
        window ready covers) Q ((1 + wordBound A Q) * (Kg + 1)) :=
  output_labelGrowth H rm h hB htay T (frameEvaluation J h₀) (retagMembers tf marks backgrounds (memberEvaluation J hm))
    window ready covers Wz hlift hQ hL hLw hKg0
    (fun e => packetLabelGrowth_mono (hKg e.succ) (packetLabelGrowth_retag (marks e) (backgrounds e) tf
      (packetLabelGrowth_cast (hm e) ((reads e.succ).growth Lq _ (growth (index e.succ) Lq (hLm e.succ))))))
    (packetLabelGrowth_mono (hKg 0)
      (packetLabelGrowth_cast h₀ ((reads 0).growth Lq _ (growth (index 0) Lq (hLm 0)))))
    D.threshold_expressions hD.window_ready hD.windows_ready

end Reply

end Hilbert16.CleanRoom.PositiveAnalytic

#print axioms Hilbert16.CleanRoom.PositiveAnalytic.memberRequest_refines_of
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.memberRequest_sameGrowthShape
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.wordBound_sameGrowthShape
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.packetLabelGrowthAt_mono
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.packetLabelGrowth_mono
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.packetLabelGrowth_cast
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.packetLabelGrowth_retag
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.output_labelGrowth_of_list
