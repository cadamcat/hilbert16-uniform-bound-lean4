import Hilbert16.Blueprint.Controls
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
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.CompletedRawTaylorTree
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticBounds
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEarlierWindow
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEvaluate
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticFrameFields
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticListJoint
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticListRule
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticMemberTransitions
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOutputSources
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReplyMember
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReplyPremises
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticRetag
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWindow
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.Tools.JointLawListMembers
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawPolynomialSeededReply
import Hilbert16.CleanRoom.Tools.JointLawSmallerItems
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
/-! # The reply of the analytic rule from the estimates of the list

In a reply the list's estimates give frame estimates of the frame and the members at their demand
(`PositiveAnalytic.frameEstimates_of_list`). These give the output its differentiated bounds, given the members'
zero-prefix window and transition data
(`PositiveAnalytic.exists_output_differentiatedBounds_of_frame`). The output is then a member of the list with
the clauses of a reply (`PositiveAnalytic.exists_listMember_reply`). Every premise below is stated for every frame
estimates which read the list: the members' zero-prefix window and transition data. Source: `03-separation.tex:91–112,149–205`; `04-calculus.tex:46–77,95–158,407–452`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.AnalyticOperations
open Hilbert16.CleanRoom.JointGrowth Hilbert16.FramePolynomial

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}

section List

variable {u : ℕ} {W : ListRequest m n k u b} {ι : Type} {Af : ControlledPacketTests F b W.controls ι}
  {L : Fin u → FrameAtom C} (BL : OwnEstimates W Af L)

variable (place : Option (Fin s) → Fin u) (H : RegularOperation A B) (rm : Room A H.domain)
  (free : rm.free = C.freeDomain) (S : PacketRequest m n k b)
  {v : ℕ} {Y : Fin v → FrameAtom C} (c₀ : Fin v) (input : Fin s → Fin v) (isContext : (Y c₀).core = C)
  (isInput : ∀ e, (Y (input e)).core = A.core e) (same : ∀ o, L (place o) = Y (o.elim c₀ input))
  (Es : ∀ i, PacketFlagEvaluation (core H rm) ((Af.withItems S).test i))

/-- **The reply from the estimates of the list.** With the members' demand in the demand of every listed frame and
member, one lift for the list and the frame's lift equal to the seed's, and the operands' cutoffs agreeing with the
operand seeds, the output is a member of the list with every clause of a reply. This holds given the free terminal
marks of the members, a bound `g` above the output's growth from the list, and, for every frame estimates which read
the list, the members' zero-prefix window and transition data. -/
theorem exists_listMember_reply_of_list (common : CommonFar Af Af.threshold)
    (lifts : ∀ e e' i, (BL.evaluation e i).lift = (BL.evaluation e' i).lift)
    (hlifts : ∀ i, (BL.evaluation (place none) i).lift = (Es i).lift)
    (G' : Fin u → PacketRequest m n k b → ℝ)
    (growth : ∀ x Q, Q.Refines (W.member x) →
      PacketLabelGrowth (Af.withItems (W.items x)) (BL.evaluation x) Q (G' x Q))
    (paid : ∀ o, (memberRequest A (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H) S).Refines (W.member (place o)))
    (hseed : ∀ o i, CutoffSeedAgreement (evaluationCastCore (congrArg FrameAtom.core (same o)) (BL.evaluation (place o) i))
      (operandSeed H rm c₀ input isContext isInput (Es i) o))
    (marks : ∀ e, TerminalMarksFree (A.core e).toPacketAtlas)
    (backgrounds : ∀ e l, TerminalMarksFree ((A.core e).backgroundAtlas l))
    (g : PacketRequest m n k b → ℝ)
    (hg : ∀ Q, Q.Refines (W.controls.withItems S) →
      (1 + wordBound A Q) * (∑ e : Fin (s + 1),
        |G' (slotIndex place e) (memberRequest A (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H) Q)| + 1) ≤ g Q)
    (readWindow : ∀ (start : ∀ e i, PacketEvaluation (L (slotIndex place e)).core ((memberFamily H Af S).test i))
      (J : FrameEstimates (memberFamily H Af S) (s + 1) (fun e => L (slotIndex place e)) start (fun _ _ _ _ => True))
      (h₀ : (L (slotIndex place 0)).core = C) (hm : ∀ e, (L (slotIndex place e.succ)).core = A.core e),
      (∀ e, ReadsEstimates (BL.bounds (slotIndex place e)) (J.bounds e)) →
      ∃ (Hw : RateThreshold m)
        (Wz : ZeroPrefixWindow H (memberFamily H Af S) (markedMember J h₀ hm marks backgrounds) Hw
          (S.derivatives.sup List.length)),
        (∀ c ∈ Hw.comparisons, ∃ t ∈ Af.threshold.comparisons, c.1 = t.1) ∧
          Wz.center = ordinaryLimitTuple B (fun j => (b j : ℂ)) ∧ Wz.radius = admissionBall H)
    (inputs : ∀ (start : ∀ e i, PacketEvaluation (L (slotIndex place e)).core ((memberFamily H Af S).test i))
      (J : FrameEstimates (memberFamily H Af S) (s + 1) (fun e => L (slotIndex place e)) start (fun _ _ _ _ => True))
      (h₀ : (L (slotIndex place 0)).core = C) (hm : ∀ e, (L (slotIndex place e.succ)).core = A.core e),
      (∀ e, ReadsEstimates (BL.bounds (slotIndex place e)) (J.bounds e)) →
      MemberTransitionInputs ((memberFamily H Af S).weaken (childDemand_refines H W.controls S) rfl)
        (fun i q => (markedMember J h₀ hm marks backgrounds q i).weaken (childDemand_refines H W.controls S)) H
        (outputTerms H rm) S.transitions) :
    ∃ (cut : RateThreshold m) (M : ListMember BL cut (analyticAtom H rm free) S g), CommonFar Af cut ∧
      (∀ d ∈ cut.comparisons, ∃ t ∈ Af.threshold.comparisons, d.1 = t.1) ∧
      (∀ i, (M.evaluation i).lift = (Es i).lift) ∧ (∀ i, CutoffSeedAgreement (M.evaluation i) (Es i)) ∧
      (∀ t ht, (M.bounds.transition t ht).truncation =
        sourcePrefixTruncation (analyticAtom H rm free).core.tree t.sign t.band t.prefixValues t.budget) ∧
      ∀ l sign j t ht ht' matchAt, (M.bounds.background_transition l sign j t ht matchAt).truncation =
        moveCut (sameAtlas (L (place none)) (analyticAtom H rm free))
          ((BL.bounds (place none)).background_transition l sign j t ht' matchAt).truncation := by
  obtain ⟨start, J, -, -, reads, cutoffs, h₀, hm⟩ := frameEstimates_of_list BL place same isContext isInput
    (memberRequest A (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H) S) paid G' growth
  have liftsJ := frame_lifts_of_reads BL reads lifts
  obtain ⟨_, Wz, hHw, hWc, hWr⟩ := readWindow start J h₀ hm reads
  obtain ⟨window, ready, covers, _, Wz, D, -, -, -, hD⟩ := exists_output_differentiatedBounds_of_frame H rm Af S J
    h₀ hm cutoffs liftsJ marks backgrounds hHw Wz hWc hWr (inputs start J h₀ hm reads)
  exact exists_listMember_reply BL place H rm free S J h₀ hm cutoffs reads marks backgrounds window ready covers Wz
    (frame_lifts J h₀ hm liftsJ) hD c₀ input isContext isInput same Es hseed common paid G' growth g hg
    hlifts

end List

end Hilbert16.CleanRoom.PositiveAnalytic

#print axioms Hilbert16.CleanRoom.PositiveAnalytic.exists_listMember_reply_of_list
