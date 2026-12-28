import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularPolynomialBlockReads
import Hilbert16.CleanRoom.Calculus.FrameRateLosses
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticListEstimates
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticListRule
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOutputColumns
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.Tools.JointLawSmallerItems
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.CoreTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
/-! # Joint estimates of the frame and the members from the estimates of a list at one demand

In a reply of the analytic rule the frame and the members are members of an estimated list, each at its own demands,
which contain one common demand. Restricted to the common demand, the frame and the members have joint frame estimates
on one family (`OwnEstimates.block`), which read the estimates of the list. Every source of the list is a cutoff source,
so the restricted estimates have only cutoff sources too, their join rooms and join losses are void, and every join
weight serves. So the frame and the members, read on their own cores, have the joint estimates of an analytic operation
on the family of the common demand (`PositiveAnalytic.analyticJointEstimates_of_frameEstimates`,
`PositiveAnalytic.frameEstimates_of_list`).
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–127,245–313,407–429`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.AnalyticOperations
open Hilbert16.CleanRoom.JointGrowth Hilbert16.FramePolynomial
open scoped BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {A : PacketTuple C s}

/-! ### Cross losses at cutoff sources, and estimates read on equal cores -/

section Cast

variable {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}

/-- When every source of the second packet is a cutoff source, a cross-loss event holds at every join weight. -/
theorem fixedCrossLossEvent_reweight {P P' : PacketCore Tag F n b} {E : ∀ i, PacketEvaluation P (T.test i)}
    {E' : ∀ i, PacketEvaluation P' (T.test i)} {U : UniformPacketBounds T E} {D : FixedSourceLossData T E U}
    {U' : UniformPacketBounds T E'} {w w' : ℝ} (h : FixedCrossLossEvent U D U' w)
    (cutoffs : ∀ src : PacketSourceIndex U', src.term.mechanism.joinIndex = none) :
    FixedCrossLossEvent U D U' w' := by
  intro ε hε
  obtain ⟨K₀, H₀, hH₀, hP⟩ := h ε hε
  refine ⟨K₀, H₀, hH₀, fun K H hK hH => ⟨(hP K H hK hH).1, fun h₁ h₂ src =>
    ⟨((hP K H hK hH).2 h₁ h₂ src).1, fun j hj => ?_⟩⟩⟩
  exact ((Option.some_ne_none j) (hj.symm.trans (cutoffs src))).elim

theorem fixedCrossLossEvent_cast {P P' Q Q' : PacketCore Tag F n b} (h : P = P') (h' : Q = Q')
    {E : ∀ i, PacketEvaluation P (T.test i)} {E' : ∀ i, PacketEvaluation Q (T.test i)}
    {U : DifferentiatedPacketBounds T E} {U' : DifferentiatedPacketBounds T E'} {w : ℝ}
    (hx : FixedCrossLossEvent U.toUniformPacketBounds U.fixedSourceLossData U'.toUniformPacketBounds w) :
    FixedCrossLossEvent (boundsCastCore h U).toUniformPacketBounds (boundsCastCore h U).fixedSourceLossData
      (boundsCastCore h' U').toUniformPacketBounds w := by
  subst h h'
  exact hx

theorem cutoffSources_cast {P P' : PacketCore Tag F n b} (h : P = P') {E : ∀ i, PacketEvaluation P (T.test i)}
    {U : DifferentiatedPacketBounds T E}
    (cutoffs : ∀ src : PacketSourceIndex U.toUniformPacketBounds, src.term.mechanism.joinIndex = none) :
    ∀ src : PacketSourceIndex (boundsCastCore h U).toUniformPacketBounds, src.term.mechanism.joinIndex = none := by
  subst h
  exact cutoffs

theorem safeColumn_cast {P P' : PacketCore Tag F n b} (h : P = P') {E : ∀ i, PacketEvaluation P (T.test i)}
    {U : DifferentiatedPacketBounds T E} {i : ι} {u : ℝ} (hs : SafeColumn (E i) U.threshold U.constant u) :
    SafeColumn (evaluationCastCore h (E i)) (boundsCastCore h U).threshold (boundsCastCore h U).constant u := by
  subst h
  exact hs

/-- **Joint estimates of the frame and the members from frame estimates.** Frame estimates of `s + 1` atoms whose first
core is the frame and whose others are the members, with only cutoff sources, are joint estimates of the frame and the
members read on their own cores; the join weight is that of the frame. -/
def analyticJointEstimates_of_frameEstimates {Y' : Fin (s + 1) → FrameAtom C}
    {start : ∀ e i, PacketEvaluation (Y' e).core (T.test i)}
    {Good : ∀ (R : PacketRequest m n k b) (T : PacketTest F n b R) (e : Fin (s + 1)), PacketEvaluation (Y' e).core T → Prop}
    (J : FrameEstimates T (s + 1) Y' start Good) (h₀ : (Y' 0).core = C) (h : ∀ e, (Y' e.succ).core = A.core e)
    (cutoffs : ∀ e (src : PacketSourceIndex (J.bounds e).toUniformPacketBounds), src.term.mechanism.joinIndex = none) :
    AnalyticJointEstimates (A := A) T (fun i => evaluationCastCore h₀ (J.evaluation 0 i))
      (fun i e => evaluationCastCore (h e) (J.evaluation e.succ i)) where
  context := boundsCastCore h₀ (J.bounds 0)
  member e := boundsCastCore (h e) (J.bounds e.succ)
  commonThreshold := J.commonThreshold
  common_expressions := J.common_threshold_expressions
  ready_context i u hr := by
    rw [boundsCastCore_threshold]
    exact J.bounds_ready 0 i u hr
  ready_member e i u hr := by
    rw [boundsCastCore_threshold]
    exact J.bounds_ready e.succ i u hr
  joinWeight := |(boundsCastCore h₀ (J.bounds 0)).fixedSourceLossData.joinWeight|
  joinWeight_nonnegative := abs_nonneg _
  context_weight := le_abs_self _
  context_join_room src j hj :=
    ((Option.some_ne_none j) (hj.symm.trans (cutoffSources_cast h₀ (cutoffs 0) src))).elim
  member_join_room e src j hj :=
    ((Option.some_ne_none j) (hj.symm.trans (cutoffSources_cast (h e) (cutoffs e.succ) src))).elim
  cross_context_member e := fixedCrossLossEvent_reweight (fixedCrossLossEvent_cast h₀ (h e) (J.cross_loss 0 e.succ))
    (cutoffSources_cast (h e) (cutoffs e.succ))
  cross_member_context e := fixedCrossLossEvent_reweight (fixedCrossLossEvent_cast (h e) h₀ (J.cross_loss e.succ 0))
    (cutoffSources_cast h₀ (cutoffs 0))
  cross_member_member e e' := fixedCrossLossEvent_reweight
    (fixedCrossLossEvent_cast (h e) (h e') (J.cross_loss e.succ e'.succ)) (cutoffSources_cast (h e') (cutoffs e'.succ))
  common_safe_columns i a ha hready := by
    obtain ⟨u, hu, hcol⟩ := J.common_safe_columns i a ha hready
    exact ⟨u, hu, safeColumn_cast h₀ (hcol 0), fun e => safeColumn_cast (h e) (hcol e.succ)⟩

end Cast

/-! ### The frame and the members of a list at one demand -/

/-- The places of the frame and the members in a list, the frame first. -/
def slotIndex {u : ℕ} (place : Option (Fin s) → Fin u) : Fin (s + 1) → Fin u :=
  Fin.cons (α := fun _ => Fin u) (place none) fun e => place (some e)

variable {v u : ℕ} {Y : Fin v → FrameAtom C} {c₀ : Fin v} {input : Fin s → Fin v}
  {W : ListRequest m n k u b} {ι : Type} {Af : ControlledPacketTests F b W.controls ι} {L : Fin u → FrameAtom C}

/-- **The frame and the members of a list at one demand.** When the frame and the members of an estimated list have
demands which contain one demand `X`, they have frame estimates on the family at `X`, at the threshold of the list, which
read the estimates of the list and have only cutoff sources; the atoms have the cores of the frame and the members. -/
theorem frameEstimates_of_list_withFloor (BL : OwnEstimates W Af L) (place : Option (Fin s) → Fin u)
    (same : ∀ o, L (place o) = Y (o.elim c₀ input)) (isContext : (Y c₀).core = C)
    (isInput : ∀ e, (Y (input e)).core = A.core e) (X : PacketRequest m n k b)
    (paid : ∀ o, X.Refines (W.member (place o))) (G' : Fin u → PacketRequest m n k b → ℝ)
    (growth : ∀ e Q, Q.Refines (W.member e) →
      PacketLabelGrowth (Af.withItems (W.items e)) (BL.evaluation e) Q (G' e Q)) :
    ∃ (start : ∀ e i, PacketEvaluation (L (slotIndex place e)).core ((Af.withItems X).test i))
      (J : FrameEstimates (Af.withItems X) (s + 1) (fun e => L (slotIndex place e)) start (fun _ _ _ _ => True)),
      (∀ e, (J.bounds e).sourcePrecision = (BL.bounds (slotIndex place e)).sourcePrecision) ∧
      J.commonThreshold = BL.threshold ∧ J.growthBound = (fun e => G' (slotIndex place e)) ∧
      (∀ e, ReadsEstimates (BL.bounds (slotIndex place e)) (J.bounds e)) ∧
      (∀ e (src : PacketSourceIndex (J.bounds e).toUniformPacketBounds), src.term.mechanism.joinIndex = none) ∧
      (L (slotIndex place 0)).core = C ∧ ∀ e, (L (slotIndex place e.succ)).core = A.core e := by
  have small (e : Fin (s + 1)) : (W.controls.withItems X).Refines (W.member (slotIndex place e)) := by
    refine Fin.cases ?_ (fun e => ?_) e
    · exact withItems_refines_of (paid none)
    · exact withItems_refines_of (paid (some e))
  obtain ⟨start, J, threshold, growthJ, -, reads, -, -, rates, _⟩ := BL.block_withRates (slotIndex place) X small G' growth
  refine ⟨start, J, rates, threshold, growthJ, reads, fun e src => ?_, ?_, fun e => ?_⟩
  · obtain ⟨old, -, -, -, join, -⟩ := (reads e).source src
    exact join.trans (BL.cutoff_sources _ old)
  · exact (congrArg FrameAtom.core (same none)).trans isContext
  · exact (congrArg FrameAtom.core (same (some e))).trans (isInput e)

theorem frameEstimates_of_list (BL : OwnEstimates W Af L) (place : Option (Fin s) → Fin u)
    (same : ∀ o, L (place o) = Y (o.elim c₀ input)) (isContext : (Y c₀).core = C)
    (isInput : ∀ e, (Y (input e)).core = A.core e) (X : PacketRequest m n k b)
    (paid : ∀ o, X.Refines (W.member (place o))) (G' : Fin u → PacketRequest m n k b → ℝ)
    (growth : ∀ e Q, Q.Refines (W.member e) →
      PacketLabelGrowth (Af.withItems (W.items e)) (BL.evaluation e) Q (G' e Q)) :
    ∃ (start : ∀ e i, PacketEvaluation (L (slotIndex place e)).core ((Af.withItems X).test i))
      (J : FrameEstimates (Af.withItems X) (s + 1) (fun e => L (slotIndex place e)) start (fun _ _ _ _ => True)),
      J.commonThreshold = BL.threshold ∧ J.growthBound = (fun e => G' (slotIndex place e)) ∧
      (∀ e, ReadsEstimates (BL.bounds (slotIndex place e)) (J.bounds e)) ∧
      (∀ e (src : PacketSourceIndex (J.bounds e).toUniformPacketBounds), src.term.mechanism.joinIndex = none) ∧
      (L (slotIndex place 0)).core = C ∧ ∀ e, (L (slotIndex place e.succ)).core = A.core e := by
  obtain ⟨start, J, _, paid⟩ :=
    frameEstimates_of_list_withFloor BL place same isContext isInput X paid G' growth
  exact ⟨start, J, paid⟩

#print axioms frameEstimates_of_list_withFloor

end Hilbert16.CleanRoom.PositiveAnalytic

#print axioms Hilbert16.CleanRoom.PositiveAnalytic.fixedCrossLossEvent_reweight
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.analyticJointEstimates_of_frameEstimates
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.frameEstimates_of_list
