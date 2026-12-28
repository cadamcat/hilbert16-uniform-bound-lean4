import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.CompletedRawTaylorTree
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.CleanedTransitions
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.NestedContours
import Hilbert16.CleanRoom.Calculus.OldReads
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticBounds
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCleanedStep
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEarlierWindow
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEvaluate
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticFrameFields
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticListJoint
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticListRule
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticMemberInputs
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticMemberTransitions
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticNarrowingThreshold
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticParentLetters
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticPreparedCleanup
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReplyInputs
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReplyList
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReplyMember
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReplyPremises
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticRetag
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWindow
import Hilbert16.CleanRoom.Calculus.SolvedTransition
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListMembers
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawPolynomialSeededReply
import Hilbert16.CleanRoom.Tools.JointLawSmallerItems
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
/-! # The transition inputs of the analytic reply

The list pays for the children of each operand, their label growth and their terminal coefficient domains.
Only the cleaned zero-prefix transitions below the last band are read separately.
Source: `04-calculus.tex:95–127,245–313,494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.AnalyticOperations
open Hilbert16.CleanRoom.JointGrowth Hilbert16.FramePolynomial

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}

/-- The estimates at the operands' demands give the transition inputs of the analytic rule with the side weight
chosen from their growth and the canonical cleaned transitions of the operands. -/
theorem replyTransitionInputs_of_list {u v : ℕ} {W : ListRequest m n k u b} {ι : Type}
    {Af : ControlledPacketTests F b W.controls ι} {L : Fin u → FrameAtom C}
    (BL : OwnEstimates W Af L) (place : Option (Fin s) → Fin u)
    (H : RegularOperation A B) (rm : Room A H.domain) (S : PacketRequest m n k b)
    {start : ∀ e i, PacketEvaluation (L (slotIndex place e)).core ((memberFamily H Af S).test i)}
    (J : FrameEstimates (memberFamily H Af S) (s + 1) (fun e => L (slotIndex place e)) start (fun _ _ _ _ => True))
    (h₀ : (L (slotIndex place 0)).core = C) (hm : ∀ e, (L (slotIndex place e.succ)).core = A.core e)
    (cutoffs : ∀ e (src : PacketSourceIndex (J.bounds e).toUniformPacketBounds), src.term.mechanism.joinIndex = none)
    (marks : ∀ e, TerminalMarksFree (A.core e).toPacketAtlas)
    (backgrounds : ∀ e l, TerminalMarksFree ((A.core e).backgroundAtlas l))
    (reads : ∀ e, ReadsEstimates (BL.bounds (slotIndex place e)) (J.bounds e))
    (G' : Fin u → PacketRequest m n k b → ℝ)
    (growth : ∀ e Q, Q.Refines (W.member e) →
      PacketLabelGrowth (Af.withItems (W.items e)) (BL.evaluation e) Q (G' e Q))
    (paid : ∀ o, (memberRequest A (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H) S).Refines (W.member (place o)))
    (canonical : ∀ o t ht, ((BL.bounds (place o)).transition t ht).truncation.terms =
      (sourcePrefixTruncation (L (place o)).core.tree t.sign t.band t.prefixValues t.budget).terms)
    (fits : ∀ e sign (α : PacketLabel m) (h : α.1 = Fin.last m),
      PacketRequest.NewLabel (L e).core (PacketRequest.empty W.controls.ordinary)
        { W.member e with ordinaryDomainRequirements := [] } sign α →
      closure W.controls.ordinary.larger ⊆ ((L e).core.coefficient sign (α.terminalExponent h)).domain)
    (operand : Option (Fin s) → Fin v) (G : Fin v → PacketRequest m n k b → ℝ)
    (growth_eq : ∀ o, G' (place o) = G (operand o))
    (side : analyticSideWeight H rm operand G S ≤ W.controls.minimumSideWeight)
    (positive : ∀ e, (A.core e).tree.array.IsPositive)
    (cleaned : ∀ t ∈ S.transitions, t.band.val + 1 < m → ∀ e, ∃ (Kc : ℝ) (Hc : RateThreshold m), 0 ≤ Kc ∧
      (∀ d ∈ Hc.comparisons, ∃ u ∈ Af.threshold.comparisons, d.1 = u.1) ∧
      Cleanup.CleanedTransition (memberFamily H Af S) (fun i => markedMember J h₀ hm marks backgrounds i e)
        ⟨t.sign, t.band, 0, memberBudget A t⟩
        (sourcePrefixTruncation (A.core e).tree t.sign t.band 0 (memberBudget A t)).terms Kc Hc) :
    MemberTransitionInputs ((memberFamily H Af S).weaken (childDemand_refines H W.controls S) rfl)
      (fun e i => (markedMember J h₀ hm marks backgrounds i e).weaken (childDemand_refines H W.controls S)) H
      (outputTerms H rm) S.transitions := by
  have member_mem {t : TransitionRequest m} {ν : Space t.band.val}
      (hν : ν ∈ sourcePrefixes A t.sign t.band.castSucc t.prefixValues) :
      (⟨t.sign, t.band, ν, memberBudget A t⟩ : TransitionRequest m) ∈ memberTransitions A t :=
    List.mem_map.mpr ⟨ν, Finset.mem_toList.mpr hν, rfl⟩
  refine memberTransitionInputs_of_bounds (memberFamily H Af S) (fun e i => markedMember J h₀ hm marks backgrounds i e)
    (markedBounds H Af S J h₀ hm cutoffs marks backgrounds) (childDemand_refines H W.controls S) rfl H
    (outputTerms H rm) S.transitions (fun _ _ _ hc => outputTerms_lt H rm hc)
    (fun _ ht _ ht' => memberDemand_transitions H W.controls S ht ht') (childDemand_words H W.controls S)
    (fun _ ht e i _ hν z hz => memberRequest_zeroChildDemand_admitted (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H)
      (PacketRequest.refines_refl _) (memberFamily H Af S) ht (member_mem hν) e _ i z hz)
    ?_ (L := memberRequest A (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H) S)
    (markedMembers_labelGrowth H S BL place J h₀ hm marks backgrounds reads G' growth paid)
    (memberGrowthConstant_nonneg H S place G') (fun _ h => h) (Hd := ⟨[]⟩) (fun _ h => by simp at h)
    (fun _ ht _ e i _ hν c hc z hz => memberRequest_childDemand_admitted (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H)
      (PacketRequest.refines_refl _) (memberFamily H Af S) ht (member_mem hν) e _ i c hc z hz)
    (memberGrowthConstant_le_of_sideWeight H rm operand G Af S place G' growth_eq side) (fun _ _ _ => positive)
    (fun _ ht _ e _ hν _ hc last => terminalMemberChild_fits (L := L) H S place paid hm fits ht e hν hc last)
  intro t ht hj e
  rw [markedMember_transition_terms H S BL place J h₀ hm marks backgrounds reads paid cutoffs canonical]
  exact cleaned t ht hj e

/-- At the operand demands of the selected list family, read the
zero-prefix window and the cuts that delete a negative child.
Source: `04-calculus.tex:40–77,95–109,494–537,540–605,795–855`. -/
def AnalyticOperandReadsAt (H : RegularOperation A B) {O : PacketRequest m n k b}
    {ι : Type} (fam : ControlledPacketTests F b O ι) (Q : PacketRequest m n k b) : Prop :=
  ∀ (E₀ : ∀ i, PacketEvaluation C ((memberFamily H fam Q).test i))
    (Em : ∀ i e, PacketEvaluation (A.core e) ((memberFamily H fam Q).test i))
    (bounds : ∀ e, DifferentiatedPacketBounds (memberFamily H fam Q) (fun i => Em i e)),
    (∀ i e, (Em i e).lift = (E₀ i).lift) →
    (∀ e t ht, ((bounds e).transition t ht).truncation.terms =
      (sourcePrefixTruncation (A.core e).tree t.sign t.band t.prefixValues t.budget).terms) →
    (∃ (far : RateThreshold m) (window : ZeroPrefixWindow H (memberFamily H fam Q) Em far
        (Q.derivatives.sup List.length)),
      (∀ d ∈ far.comparisons, ∃ t ∈ fam.threshold.comparisons, d.1 = t.1) ∧
        window.center = ordinaryLimitTuple B (Blueprint.complexify b) ∧ window.radius = admissionBall H) ∧
    (∀ t ∈ Q.transitions, t.band.val + 1 < m → ∀ e,
      let terms := (sourcePrefixTruncation (A.core e).tree t.sign t.band 0 (memberBudget A t)).terms
      (∃ a ∈ terms, a < 0) →
      ∃ (M : ℝ) (far : RateThreshold m), 0 ≤ M ∧
        (∀ d ∈ far.comparisons, ∃ u ∈ fam.threshold.comparisons, d.1 = u.1) ∧
        Cleanup.CleanedTransition (memberFamily H fam Q) (fun i => Em i e)
          ⟨t.sign, t.band, 0, memberBudget A t⟩ terms M far)

section Reply

variable {v : ℕ} {Y : Fin v → FrameAtom C} (V : ServedChart C) (c₀ : Fin v) (input : Fin s → Fin v)
  (isContext : (Y c₀).core = C) (isInput : ∀ e, (Y (input e)).core = A.core e)
  (H : RegularOperation A B) (rm : Room A H.domain) (free : rm.free = C.freeDomain)
  (G : Fin v → PacketRequest m n k b → ℝ) (shape : ∀ e P Q, P.SameGrowthShape Q → G e P = G e Q)
  (sideFloor : ℝ) (cap : TransitionRequest m → ℝ) (cap_positive : ∀ t, 0 < cap t)

local notation "operand" => (fun o : Option (Fin s) => Option.elim o c₀ input)
local notation "limits" => (analyticContourLimits H rm operand G cap shape sideFloor cap_positive)

/-- At the chosen request and its family the members' estimates give the analytic
reply at the output seed. The zero-prefix window and the cleaned transitions
are read on this family.
Source: `04-calculus.tex:46–77,95–109,494–537,540–605`. -/
private theorem analyticReplyAt_of_fullOperandReads
    {u : ℕ} {W : ListRequest m n k u b} {ι : Type} (Af : ControlledPacketTests F b W.controls ι)
    (S : PacketRequest m n k b) (side : analyticSideWeight H rm operand G S ≤ W.controls.minimumSideWeight)
    (marks : ∀ e, TerminalMarksFree (A.core e).toPacketAtlas)
    (backgrounds : ∀ e l, TerminalMarksFree ((A.core e).backgroundAtlas l))
    (positive : ∀ e, (A.core e).tree.array.IsPositive)
    (memberReads :
      ∀ (E₀ : ∀ i, PacketEvaluation C ((memberFamily H Af S).test i))
        (Em : ∀ i e, PacketEvaluation (A.core e) ((memberFamily H Af S).test i))
        (Bd : ∀ e, DifferentiatedPacketBounds (memberFamily H Af S) (fun i => Em i e)),
        (∀ i e, (Em i e).lift = (E₀ i).lift) →
        (∀ e t ht, ((Bd e).transition t ht).truncation.terms =
          (sourcePrefixTruncation (A.core e).tree t.sign t.band t.prefixValues t.budget).terms) →
        (∃ (Hw : RateThreshold m) (Wz : ZeroPrefixWindow H (memberFamily H Af S) Em Hw
          (S.derivatives.sup List.length)),
          (∀ c ∈ Hw.comparisons, ∃ t ∈ Af.threshold.comparisons, c.1 = t.1) ∧
            Wz.center = ordinaryLimitTuple B (fun j => (b j : ℂ)) ∧ Wz.radius = admissionBall H) ∧
        (∀ t ∈ S.transitions, t.band.val + 1 < m → ∀ e, ∃ (Kc : ℝ) (Hc : RateThreshold m), 0 ≤ Kc ∧
          (∀ c ∈ Hc.comparisons, ∃ d ∈ Af.threshold.comparisons, c.1 = d.1) ∧
          Cleanup.CleanedTransition (memberFamily H Af S) (fun i => Em i e) ⟨t.sign, t.band, 0, memberBudget A t⟩
            (sourcePrefixTruncation (A.core e).tree t.sign t.band 0 (memberBudget A t)).terms Kc Hc))
    (Es : ∀ i, PacketFlagEvaluation (core H rm) ((Af.withItems S).test i)) :
    AnalyticReplyAt c₀ input (memberRequest A (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H)) Y G
      (analyticAtom H rm free) (analyticListGrowth H operand G) Af S Es
      (fun o i => operandSeed H rm c₀ input isContext isInput (Es i) o) := by
  intro L BL place same common lifts hlifts G' growth heq paid hseed canonical fits
  obtain ⟨start, J, rates, -, -, reads, cutoffs, h₀, hm⟩ := frameEstimates_of_list_withFloor BL place same isContext isInput
    (memberRequest A (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H) S) paid G' growth
  have liftsJ := frame_lifts_of_reads BL reads lifts
  have aligned (i : ι) (e : Fin s) : (markedMember J h₀ hm marks backgrounds i e).lift = (frameEvaluation J h₀ i).lift :=
    funext fun sign => funext fun j => frame_lifts J h₀ hm liftsJ i e sign j
  obtain ⟨⟨Hw, Wz, hHw, hWc, hWr⟩, cleaned⟩ := memberReads (frameEvaluation J h₀)
    (markedMember J h₀ hm marks backgrounds) (markedBounds H Af S J h₀ hm cutoffs marks backgrounds) aligned
    (markedMember_transition_terms H S BL place J h₀ hm marks backgrounds reads paid cutoffs canonical)
  have hinputs := replyTransitionInputs_of_list BL place H rm S J h₀ hm cutoffs marks backgrounds reads G' growth paid
    canonical fits operand G heq side positive cleaned
  obtain ⟨window, ready, covers, _, Wz, D, -, -, -, hD⟩ := exists_output_differentiatedBounds_of_frame H rm Af S J
    h₀ hm cutoffs liftsJ marks backgrounds (Hw := Hw) hHw Wz hWc hWr hinputs
  obtain ⟨cut, M, floor, rest⟩ := exists_listMember_reply_withFloor BL place H rm free S J h₀ hm cutoffs reads marks backgrounds window ready covers Wz
    (frame_lifts J h₀ hm liftsJ) hD c₀ input isContext isInput same Es hseed common paid G' growth
    (analyticListGrowth H operand G) (fun Q _ => (analyticListGrowth_eq_of_places H operand G place G' heq Q).le) hlifts
  refine ⟨cut, M, ?_, rest⟩
  intro r pos one lower
  apply floor r pos one
  intro e
  rw [rates e]
  refine Fin.cases ?_ (fun i => ?_) e
  · exact lower none
  · exact lower (some i)

/-- The remaining data for the analytic reply are estimates of its members: the zero-prefix window and the cleaned
transitions at the canonical cuts below the last band. -/
theorem analyticReplyAtOperandSeeds_of_memberReads
    (marks : ∀ e, TerminalMarksFree (A.core e).toPacketAtlas)
    (backgrounds : ∀ e l, TerminalMarksFree ((A.core e).backgroundAtlas l))
    (positive : ∀ e, (A.core e).tree.array.IsPositive)
    (memberReads : ∀ {u : ℕ} {W : ListRequest m n k u b} {ι : Type} (Af : ControlledPacketTests F b W.controls ι),
      Af.InAngularRooms → V.carrier.Carries Af →
      ∀ (S : PacketRequest m n k b), (limits).side S ≤ W.controls.minimumSideWeight →
        (∀ t ∈ S.transitions, W.controls.maximumJoinEpsilon t.band ≤ (limits).ceil S t.band) →
        ∀ (E₀ : ∀ i, PacketEvaluation C ((memberFamily H Af S).test i))
          (Em : ∀ i e, PacketEvaluation (A.core e) ((memberFamily H Af S).test i))
          (Bd : ∀ e, DifferentiatedPacketBounds (memberFamily H Af S) (fun i => Em i e)),
          (∀ i e, (Em i e).lift = (E₀ i).lift) →
          (∀ e t ht, ((Bd e).transition t ht).truncation.terms =
            (sourcePrefixTruncation (A.core e).tree t.sign t.band t.prefixValues t.budget).terms) →
          (∃ (Hw : RateThreshold m) (Wz : ZeroPrefixWindow H (memberFamily H Af S) Em Hw
            (S.derivatives.sup List.length)),
            (∀ c ∈ Hw.comparisons, ∃ t ∈ Af.threshold.comparisons, c.1 = t.1) ∧
              Wz.center = ordinaryLimitTuple B (fun j => (b j : ℂ)) ∧ Wz.radius = admissionBall H) ∧
          (∀ t ∈ S.transitions, t.band.val + 1 < m → ∀ e, ∃ (Kc : ℝ) (Hc : RateThreshold m), 0 ≤ Kc ∧
            (∀ c ∈ Hc.comparisons, ∃ d ∈ Af.threshold.comparisons, c.1 = d.1) ∧
            Cleanup.CleanedTransition (memberFamily H Af S) (fun i => Em i e) ⟨t.sign, t.band, 0, memberBudget A t⟩
              (sourcePrefixTruncation (A.core e).tree t.sign t.band 0 (memberBudget A t)).terms Kc Hc)) :
    AnalyticReplyAtOperandSeeds H rm c₀ input V limits isContext isInput free G (analyticListGrowth H operand G) := by
  intro u W ι Af angular carried S hs hc Es
  exact analyticReplyAt_of_fullOperandReads c₀ input isContext isInput H rm free G Af S
    ((le_max_right _ _).trans hs) marks backgrounds positive (memberReads Af angular carried S hs hc) Es

/-- Use the window and the deleted-term estimates at the actual list request.
The existing differentiated transition supplies the estimate when all of its
terms are nonnegative.
Source: `04-calculus.tex:46–77,95–109,494–537,540–605`. -/
theorem analyticReplyAt_of_operandReads
    {u : ℕ} {W : ListRequest m n k u b} {ι : Type} (Af : ControlledPacketTests F b W.controls ι)
    (S : PacketRequest m n k b) (side : analyticSideWeight H rm operand G S ≤ W.controls.minimumSideWeight)
    (marks : ∀ e, TerminalMarksFree (A.core e).toPacketAtlas)
    (backgrounds : ∀ e l, TerminalMarksFree ((A.core e).backgroundAtlas l))
    (positive : ∀ e, (A.core e).tree.array.IsPositive)
    (reads : AnalyticOperandReadsAt H Af S)
    (Es : ∀ i, PacketFlagEvaluation (core H rm) ((Af.withItems S).test i)) :
    AnalyticReplyAt c₀ input (memberRequest A (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H)) Y G
      (analyticAtom H rm free) (analyticListGrowth H operand G) Af S Es
      (fun o i => operandSeed H rm c₀ input isContext isInput (Es i) o) := by
  refine analyticReplyAt_of_fullOperandReads c₀ input isContext isInput H rm free G Af S side
    marks backgrounds positive ?_ Es
  intro E₀ Em bounds aligned canonical
  obtain ⟨window, readCuts⟩ := reads E₀ Em bounds aligned canonical
  refine ⟨window, fun t ht next e => ?_⟩
  let step : TransitionRequest m := ⟨t.sign, t.band, 0, memberBudget A t⟩
  let hstep : step ∈ (memberDemand H W.controls S).transitions :=
    memberDemand_transitions H W.controls S ht (zero_mem_memberTransitions t)
  let terms := (sourcePrefixTruncation (A.core e).tree t.sign t.band 0 (memberBudget A t)).terms
  have cut : ((bounds e).transition step hstep).truncation.terms = terms := canonical e step hstep
  by_cases negative : ∃ a ∈ terms, a < 0
  · exact readCuts t ht next e negative
  · have nonnegative (a : ℝ) (mem : a ∈ ((bounds e).transition step hstep).truncation.terms) : 0 ≤ a :=
      le_of_not_gt fun neg => negative ⟨a, cut ▸ mem, neg⟩
    have cleaned := cleanedTransition_of_nonnegativeTerms (memberFamily H Af S) (bounds e) hstep nonnegative
    refine ⟨(bounds e).constant, (bounds e).threshold, (bounds e).constant_positive.le,
      (bounds e).threshold_expressions, ?_⟩
    change Cleanup.CleanedTransition (memberFamily H Af S) (fun i => Em i e) step terms
      (bounds e).constant (bounds e).threshold
    rw [← cut]
    exact cleaned

/-- The window and the cleaned reads at cuts with deleted terms supply the
analytic reply. At the other cuts the differentiated transition of the
member already estimates the retained sum.
Source: `04-calculus.tex:46–77,95–109,494–537,540–605`. -/
theorem analyticReplyAtOperandSeeds_of_windowAndDeletedCuts
    (marks : ∀ e, TerminalMarksFree (A.core e).toPacketAtlas)
    (backgrounds : ∀ e l, TerminalMarksFree ((A.core e).backgroundAtlas l))
    (positive : ∀ e, (A.core e).tree.array.IsPositive)
    (reads : ∀ {u : ℕ} {W : ListRequest m n k u b} {ι : Type} (Af : ControlledPacketTests F b W.controls ι),
      Af.InAngularRooms → V.carrier.Carries Af →
      ∀ (S : PacketRequest m n k b), (limits).side S ≤ W.controls.minimumSideWeight →
        (∀ t ∈ S.transitions, W.controls.maximumJoinEpsilon t.band ≤ (limits).ceil S t.band) →
        ∀ (E₀ : ∀ i, PacketEvaluation C ((memberFamily H Af S).test i))
          (Em : ∀ i e, PacketEvaluation (A.core e) ((memberFamily H Af S).test i))
          (Bd : ∀ e, DifferentiatedPacketBounds (memberFamily H Af S) (fun i => Em i e)),
          (∀ i e, (Em i e).lift = (E₀ i).lift) →
          (∀ e t ht, ((Bd e).transition t ht).truncation.terms =
            (sourcePrefixTruncation (A.core e).tree t.sign t.band t.prefixValues t.budget).terms) →
          (∃ (Hw : RateThreshold m) (Wz : ZeroPrefixWindow H (memberFamily H Af S) Em Hw
            (S.derivatives.sup List.length)),
            (∀ c ∈ Hw.comparisons, ∃ t ∈ Af.threshold.comparisons, c.1 = t.1) ∧
              Wz.center = ordinaryLimitTuple B (fun j => (b j : ℂ)) ∧ Wz.radius = admissionBall H) ∧
          (∀ t ∈ S.transitions, t.band.val + 1 < m → ∀ e,
            let terms := (sourcePrefixTruncation (A.core e).tree t.sign t.band 0 (memberBudget A t)).terms
            (∃ a ∈ terms, a < 0) →
            ∃ (Kc : ℝ) (Hc : RateThreshold m), 0 ≤ Kc ∧
              (∀ c ∈ Hc.comparisons, ∃ d ∈ Af.threshold.comparisons, c.1 = d.1) ∧
              Cleanup.CleanedTransition (memberFamily H Af S) (fun i => Em i e) ⟨t.sign, t.band, 0, memberBudget A t⟩
                terms Kc Hc)) :
    AnalyticReplyAtOperandSeeds H rm c₀ input V limits isContext isInput free G (analyticListGrowth H operand G) := by
  intro u W ι Af angular carried S hs hc Es
  exact analyticReplyAt_of_operandReads c₀ input isContext isInput H rm free G Af S ((le_max_right _ _).trans hs)
    marks backgrounds positive (reads Af angular carried S hs hc) Es

/-- The analytic reply reads the bounded window and the matched native
steps at cuts with deleted terms. The existing differentiated transition
pays each cut whose terms are all nonnegative.
Source: `04-calculus.tex:46–77,95–109,494–537,540–605`. -/
theorem analyticReplyAtOperandSeeds_of_windowAndMatchedSteps
    (marks : ∀ e, TerminalMarksFree (A.core e).toPacketAtlas)
    (backgrounds : ∀ e l, TerminalMarksFree ((A.core e).backgroundAtlas l))
    (positive : ∀ e, (A.core e).tree.array.IsPositive)
    (reads : ∀ {u : ℕ} {W : ListRequest m n k u b} {ι : Type} (Af : ControlledPacketTests F b W.controls ι),
      Af.InAngularRooms → V.carrier.Carries Af →
      ∀ (S : PacketRequest m n k b), (limits).side S ≤ W.controls.minimumSideWeight →
        (∀ t ∈ S.transitions, W.controls.maximumJoinEpsilon t.band ≤ (limits).ceil S t.band) →
        ∀ (E₀ : ∀ i, PacketEvaluation C ((memberFamily H Af S).test i))
          (Em : ∀ i e, PacketEvaluation (A.core e) ((memberFamily H Af S).test i)),
          (∀ i e, (Em i e).lift = (E₀ i).lift) →
          (∃ (Hw : RateThreshold m) (Wz : ZeroPrefixWindow H (memberFamily H Af S) Em Hw
            (S.derivatives.sup List.length)),
            (∀ c ∈ Hw.comparisons, ∃ t ∈ Af.threshold.comparisons, c.1 = t.1) ∧
              Wz.center = ordinaryLimitTuple B (fun j => (b j : ℂ)) ∧ Wz.radius = admissionBall H) ∧
          (∀ t ∈ S.transitions, t.band.val + 1 < m → ∀ e,
            let terms := (sourcePrefixTruncation (A.core e).tree t.sign t.band 0 (memberBudget A t)).terms
            (∃ a ∈ terms, a < 0) →
            ∃ (Q : PacketRequest m n k b) (Kc : ℝ) (Hc : RateThreshold m), 0 ≤ Kc ∧
              (∀ c ∈ Hc.comparisons, ∃ d ∈ Af.threshold.comparisons, c.1 = d.1) ∧
              ∀ i, ∀ z ∈ ((memberFamily H Af S).test i).admittedRegion Hc t.sign t.band .fringe,
                ∃ (trial : PacketTest F n b Q) (native : PacketEvaluation (A.core e) trial),
                  z ∈ (trial.geometry.room t.sign t.band).domain ∧
                  trial.input z = ((memberFamily H Af S).test i).input z ∧ native.lift = (Em i e).lift ∧
                  Series.StepAt ((A.core e).raw t.sign ⟨t.band.castSucc, 0⟩)
                    (fun a => (A.core e).raw t.sign (PacketLabel.child t.band 0 a))
                    ((A.core e).logarithm t.sign t.band t.band) (terms.filter (0 ≤ ·))
                    (native.lift t.sign t.band) (Series.nextLift native t.sign t.band) (trial.input z)
                    (S.derivatives.sup List.length)
                    (Kc * Real.exp (-(memberBudget A t) *
                      ((trial.geometry.determination t.sign t.band).scale t.band z).re)))) :
    AnalyticReplyAtOperandSeeds H rm c₀ input V limits isContext isInput free G (analyticListGrowth H operand G) := by
  refine analyticReplyAtOperandSeeds_of_windowAndDeletedCuts V c₀ input isContext isInput H rm free G shape sideFloor cap cap_positive
    marks backgrounds positive ?_
  intro u W ι Af angular carried S side ceiling E₀ Em bounds aligned canonical
  obtain ⟨window, readSteps⟩ := reads Af angular carried S side ceiling E₀ Em aligned
  refine ⟨window, fun t ht next e negative => ?_⟩
  let step : TransitionRequest m := ⟨t.sign, t.band, 0, memberBudget A t⟩
  let hstep : step ∈ (memberDemand H W.controls S).transitions :=
    memberDemand_transitions H W.controls S ht (zero_mem_memberTransitions t)
  let terms := (sourcePrefixTruncation (A.core e).tree t.sign t.band 0 (memberBudget A t)).terms
  have cut : ((bounds e).transition step hstep).truncation.terms = terms := canonical e step hstep
  obtain ⟨Q, Kc, far, nonnegative, named, steps⟩ := readSteps t ht next e negative
  obtain ⟨gate, common, cleaned⟩ :=
    cleanedTransition_of_matchedSteps (memberFamily H Af S) (bounds e) hstep next named
      (memberDemand_words_le H W.controls S) (by rwa [cut])
  refine ⟨Kc, gate, nonnegative, common, ?_⟩
  change Cleanup.CleanedTransition (memberFamily H Af S) (fun i => Em i e) step terms Kc gate
  rw [← cut]
  exact cleaned

end Reply

end Hilbert16.CleanRoom.PositiveAnalytic

#print axioms Hilbert16.CleanRoom.PositiveAnalytic.analyticReplyAt_of_operandReads
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.replyTransitionInputs_of_list
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.analyticReplyAtOperandSeeds_of_memberReads
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.analyticReplyAtOperandSeeds_of_windowAndDeletedCuts
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.analyticReplyAtOperandSeeds_of_windowAndMatchedSteps
