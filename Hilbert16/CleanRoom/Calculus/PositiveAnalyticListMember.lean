import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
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
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticBounds
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEvaluate
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticFrameFields
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticListJoint
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOutputColumns
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReplyPremises
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticRetag
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticSourceOrigin
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.Tools.JointLawSmallerItems
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
/-! # The output in a reply: what it reads from the list

On a family whose threshold reads rates and gaps only, differentiated bounds have their own numerical losses
(`PositiveAnalytic.numericalSourceLossesOn_of_bounds`). In a reply the frame and the members read the estimates of the
list, so a column safe for every member of the list is safe for the frame and for every member read at the frame's
terminal marks, and then for the output (`PositiveAnalytic.output_column_of_list`); every source of the output comes
from a source of the list (`PositiveAnalytic.outputSource_from_list`), so it is a cutoff source
(`PositiveAnalytic.output_sources_cutoff`).
Source: `03-separation.tex:149–205`; `04-calculus.tex:59–72,101–127,407–429`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.AnalyticOperations
open Hilbert16.CleanRoom.JointGrowth Hilbert16.FramePolynomial

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-! ### Own losses -/

section Losses

variable {ι : Type} {R : PacketRequest m n k b} {T : ControlledPacketTests F b R ι} {K : PacketCore Tag F n b}

/-- **Own losses from the loss event.** On a family whose threshold reads rates and gaps only, differentiated bounds
have their own numerical losses: past the threshold of the bounds and that of the loss event, at its constant. -/
theorem numericalSourceLossesOn_of_bounds (common : CommonFar T T.threshold) {E : ∀ i, PacketEvaluation K (T.test i)}
    (D : DifferentiatedPacketBounds T E) : NumericalSourceLossesOn E D := by
  intro ε hε
  obtain ⟨K₀, H₀, hH₀, hK⟩ := D.sourceLossEvent ε hε
  obtain ⟨hK₀, hN⟩ := hK K₀ ⟨D.threshold.comparisons ++ H₀.comparisons⟩ le_rfl
    (fun e he => List.mem_append_right _ he)
  refine ⟨K₀, H₀, hK₀, fun e he => ?_, hN fun e he => List.mem_append_left _ he⟩
  obtain ⟨t, ht, het⟩ := hH₀ e he
  rw [het]
  exact common t ht

end Losses

/-! ### The frame and the members in a reply -/

section Joint

variable {A : PacketTuple C s} {u : ℕ} {W : ListRequest m n k u b} {ι : Type} {Af : ControlledPacketTests F b W.controls ι}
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

include reads in
/-- In a reply a column safe for every member of the list is safe for the frame's joint estimates. -/
theorem jointContext_column (i : ι) (v : ℝ)
    (hv : ∀ x, SafeColumn (BL.evaluation x i) (BL.bounds x).threshold (BL.bounds x).constant v) :
    SafeColumn (frameEvaluation J h₀ i)
      (retagJoint tf marks backgrounds (analyticJointEstimates_of_frameEstimates J h₀ hm cutoffs)).context.threshold
      (retagJoint tf marks backgrounds (analyticJointEstimates_of_frameEstimates J h₀ hm cutoffs)).context.constant
      v :=
  safeColumn_cast h₀ ((reads 0).column i v (hv (index 0)))

include reads in
/-- In a reply a column safe for every member of the list is safe for a member's joint estimates, read at the marks
`tf`. -/
theorem jointMember_column (i : ι) (v : ℝ) (e : Fin s)
    (hv : ∀ x, SafeColumn (BL.evaluation x i) (BL.bounds x).threshold (BL.bounds x).constant v) :
    SafeColumn (retagMembers tf marks backgrounds (memberEvaluation J hm) i e)
      ((retagJoint tf marks backgrounds (analyticJointEstimates_of_frameEstimates J h₀ hm cutoffs)).member e).threshold
      ((retagJoint tf marks backgrounds (analyticJointEstimates_of_frameEstimates J h₀ hm cutoffs)).member e).constant
      v :=
  retagSafeColumn (tf i) (marks e) (backgrounds e) (safeColumn_cast (hm e) ((reads e.succ).column i v (hv (index e.succ))))

/-! ### The output in a reply -/

variable {B : ∀ i, ZeroCoefficientData (A.core i)} (H : RegularOperation A B) (rm : Room A H.domain)
  {R' : PacketRequest m n k b} (h : R'.Refines R) (htay : R'.taylorOrder = R.taylorOrder) (window : ι → RateThreshold m)
  (ready : ∀ i, ∀ᶠ u in atTop, (window i).Ready ((T.weaken h htay).test i).path u)
  (covers : ∀ i sign α z, ((T.weaken h htay).test i).InWindow (window i) z.re →
    ((T.weaken h htay).test i).MainDemandAt R' sign α z →
    z ∈ outputDomain H ((T.weaken h htay).test i) ((frameEvaluation J h₀ i).weaken h)
      (fun e => (retagMembers tf marks backgrounds (memberEvaluation J hm) i e).weaken h) sign α)
  {Hw : RateThreshold m}
  {D : DifferentiatedPacketBounds (T.weaken h htay) (outputEvaluation H rm h htay T (frameEvaluation J h₀)
    (retagMembers tf marks backgrounds (memberEvaluation J hm)) window ready covers)}
  (hD : OutputBoundsSpec H rm h htay T (frameEvaluation J h₀) (retagMembers tf marks backgrounds (memberEvaluation J hm))
    window ready covers (retagJoint tf marks backgrounds (analyticJointEstimates_of_frameEstimates J h₀ hm cutoffs))
    (Hw := Hw) D)

include reads hD in
/-- **The output's column from the list.** In a reply a column safe for every member of the list is safe for the
output. -/
theorem output_column_of_list (i : ι) (v : ℝ)
    (hv : ∀ x, SafeColumn (BL.evaluation x i) (BL.bounds x).threshold (BL.bounds x).constant v) :
    SafeColumn (outputEvaluation H rm h htay T (frameEvaluation J h₀)
      (retagMembers tf marks backgrounds (memberEvaluation J hm)) window ready covers i) D.threshold D.constant v :=
  hD.column i v (jointContext_column BL index J h₀ hm cutoffs reads tf marks backgrounds i v hv)
    (fun e => jointMember_column BL index J h₀ hm cutoffs reads tf marks backgrounds i v e hv)

include reads hD in
/-- **The output's sources from the list.** In a reply every source of the output comes from a source of the list. -/
theorem outputSource_from_list (src : PacketSourceIndex D.toUniformPacketBounds) :
    ∃ x, ∃ old : PacketSourceIndex (BL.bounds x).toUniformPacketBounds, SourceFrom src old :=
  outputSource_from_of H rm h htay T (frameEvaluation J h₀) (retagMembers tf marks backgrounds (memberEvaluation J hm))
    window ready covers (retagJoint tf marks backgrounds (analyticJointEstimates_of_frameEstimates J h₀ hm cutoffs)) hD
    (fun x => (BL.bounds x).toUniformPacketBounds)
    (jointContext_from_list BL index J h₀ hm cutoffs reads tf marks backgrounds)
    (jointMember_from_list BL index J h₀ hm cutoffs reads tf marks backgrounds) src

include reads hD in
/-- In a reply every source of the output is a cutoff source, as every source of the list is. -/
theorem output_sources_cutoff (src : PacketSourceIndex D.toUniformPacketBounds) :
    src.term.mechanism.joinIndex = none := by
  obtain ⟨x, old, hold⟩ := outputSource_from_list BL index J h₀ hm cutoffs reads tf marks backgrounds H rm h htay
    window ready covers hD src
  exact hold.2.2.2.1.trans (BL.cutoff_sources x old)

end Joint

end Hilbert16.CleanRoom.PositiveAnalytic

#print axioms Hilbert16.CleanRoom.PositiveAnalytic.numericalSourceLossesOn_of_bounds
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.jointContext_column
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.jointMember_column
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.output_column_of_list
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.outputSource_from_list
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.output_sources_cutoff
