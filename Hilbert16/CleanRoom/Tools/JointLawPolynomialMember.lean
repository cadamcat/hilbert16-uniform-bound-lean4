import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FrameRateLosses
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.Tools.JointLawAppendFrame
import Hilbert16.CleanRoom.Tools.JointLawContextBackgrounds
import Hilbert16.CleanRoom.Tools.JointLawListMembers
import Hilbert16.CleanRoom.Tools.JointLawPolynomialBlocks
import Hilbert16.CleanRoom.Tools.JointLawPolynomialColumn
import Hilbert16.CleanRoom.Tools.JointLawSmallerItems
import Hilbert16.FrameMaps.Pending.NumericalCrossLossTransport
import Hilbert16.FramePolynomial.Atom
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.BackgroundPreparation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.CoreTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.JointBackgroundChildren
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.JointInputData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # A polynomial over a block of a list with own demands

The context and the inputs of a polynomial are members of an estimated list. The demands of an input contain the
sources of the polynomial, and those of the context contain also the sources of the backgrounds. The polynomial at its
own demands takes its sources, factors, safe columns and column growth from the list. The demands of the other members
of the list are not read.
Source: `03-separation.tex:91–112,132–205`; `04-calculus.tex:46–77,95–158,245–313,407–429`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.PacketCalculus

open private labelGrowth_castCore from Hilbert16.FramePolynomial.Pending.FramePolyJoint.JointBackgroundChildren
open private numericalLossFactorsAt_mono from Hilbert16.FrameMaps.Pending.NumericalCrossLossTransport

variable {Tag : Type} {m n k s u : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {ι : Type}

open Classical in
/-- The demands of both lists, with the ordinary domains of the second one. -/
def joinItems (R X : PacketRequest m n k b) : PacketRequest m n k b :=
  { X with
    labels := X.labels ∪ R.labels
    domainUses := X.domainUses ++ R.domainUses
    derivatives := X.derivatives ∪ R.derivatives
    derivatives_sublist := X.derivatives_sublist.union R.derivatives_sublist
    transitions := X.transitions ++ R.transitions
    normalizations := X.normalizations ∪ R.normalizations }

theorem withItems_refines_join (O R X : PacketRequest m n k b) :
    (O.withItems X).Refines (O.withItems (joinItems R X)) :=
  ⟨Finset.subset_union_left, subset_rfl, Finset.subset_union_left, fun _ h => List.mem_append_left _ h, le_rfl,
    fun _ => le_rfl, fun _ h => List.mem_append_left _ h, Finset.subset_union_left, le_rfl, le_rfl, le_rfl,
    subset_rfl, subset_rfl, fun _ h => h⟩

/-- The evaluation of a polynomial has the marks of its context and the cutoffs of its context and of its inputs.
Source: `04-calculus.tex:90–109,291–313,407–429`. -/
def ReadsOperands {A : PacketTuple C s} {p : PacketPolynomial s} {R : PacketRequest m n k b}
    {S : Option (Fin s) → PacketRequest m n k b} {T : PacketTest F n b R} {U : ∀ o, PacketTest F n b (S o)}
    (E : PacketEvaluation (framePolyAtom A p).core T) (context : PacketEvaluation C (U none))
    (inputs : ∀ e, PacketEvaluation (A.core e) (U (some e))) : Prop :=
  E.lift = context.lift ∧
  (∀ c : C.Cutoff, E.cutoffDomain (Sum.inl c) = context.cutoffDomain c ∧
    ∀ word z, (E.cutoff (Sum.inl c)).jet word z = (context.cutoff c).jet word z) ∧
  ∀ e (c : (A.core e).Cutoff), E.cutoffDomain (Sum.inr ⟨e, c⟩) = (inputs e).cutoffDomain c ∧
    ∀ word z, (E.cutoff (Sum.inr ⟨e, c⟩)).jet word z = ((inputs e).cutoff c).jet word z

private theorem reads_cast {K K' : PacketCore Tag F n b} {R S : PacketRequest m n k b} {A : ControlledPacketTests F b R ι}
    {A' : ControlledPacketTests F b S ι} {E : ∀ i, PacketEvaluation K (A.test i)} {B : DifferentiatedPacketBounds A E}
    {E' : ∀ i, PacketEvaluation K (A'.test i)} {B' : DifferentiatedPacketBounds A' E'} (h : K = K')
    (reads : ReadsEstimates B B') (i : ι) :
    (evaluationCastCore h (E' i)).lift = (evaluationCastCore h (E i)).lift ∧
    ∀ c, (evaluationCastCore h (E' i)).cutoffDomain c = (evaluationCastCore h (E i)).cutoffDomain c ∧
      ∀ word z, ((evaluationCastCore h (E' i)).cutoff c).jet word z = ((evaluationCastCore h (E i)).cutoff c).jet word z := by
  subst h
  exact ⟨reads.lift i, fun c => ⟨reads.cutoffDomain i c, reads.cutoff i c⟩⟩

variable {W : ListRequest m n k u b} {T : ControlledPacketTests F b W.controls ι} {Z : Fin u → FrameAtom C}

/-- The sources of a polynomial: the demands at which its inputs are read.
Source: `04-calculus.tex:46–77,95–127,245–313`. -/
abbrev inputSource (A : PacketTuple C s) (p : PacketPolynomial s) (R : PacketRequest m n k b) : PacketRequest m n k b :=
  polyOrdinarySourceRequest A p (polyTransitionClosure A p R)

theorem refines_inputSource (A : PacketTuple C s) (p : PacketPolynomial s) (R : PacketRequest m n k b) :
    R.Refines (inputSource A p R) :=
  (polyTransitionClosure_refines A p R).trans (polyOrdinarySourceRequest_refines A p (polyTransitionClosure A p R))

set_option maxHeartbeats 1600000 in
/-- A polynomial whose context and inputs are members of an estimated list, at its own demands. The context contains
the full prepared demand, and the inputs contain the sources of the polynomial.
Source: `03-separation.tex:91–112,132–205`; `04-calculus.tex:46–77,95–158,245–313,407–429`. -/
theorem polynomialMember_exists (A : PacketTuple C s) (p : PacketPolynomial s) (B : OwnEstimates W T Z)
    (G : Fin u → PacketRequest m n k b → ℝ)
    (growth : ∀ e Q, Q.Refines (W.member e) → PacketLabelGrowth (T.withItems (W.items e)) (B.evaluation e) Q (G e Q))
    (rates : CommonFar T T.threshold) (lifts : ∀ e e' i, (B.evaluation e i).lift = (B.evaluation e' i).lift)
    (operand : Option (Fin s) → Fin u) (isContext : (Z (operand none)).core = C)
    (isInput : ∀ e, (Z (operand (some e))).core = A.core e) {G' : Fin s → PacketRequest m n k b → ℝ}
    {G₀ : PacketRequest m n k b → ℝ} (growthInput : ∀ e, G (operand (some e)) = G' e) (growthContext : G (operand none) = G₀)
    (R : PacketRequest m n k b) (contextDemand : (frameJointRequest A p G' G₀ R).Refines (W.member (operand none)))
    (inputDemand : ∀ e, (inputSource A p R).Refines (W.member (operand (some e)))) :
    ∃ (cut : RateThreshold m) (M : ListMember B cut (framePolyAtom A p) R
        (framePolyGrowthBound A p G' G₀)),
      CommonFar T cut ∧ (∀ d ∈ cut.comparisons, ∃ e ∈ T.threshold.comparisons, d.1 = e.1) ∧
      (∀ i v, cut.Ready (T.test i).path v → B.threshold.Ready (T.test i).path v) ∧
      (∀ i, ReadsOperands (U := fun o => (T.withItems (W.items (operand o))).test i) (M.evaluation i)
        (evaluationCastCore isContext (B.evaluation (operand none) i))
        fun e => evaluationCastCore (isInput e) (B.evaluation (operand (some e)) i)) ∧
      CanonicalSourceCuts M.bounds := by
  classical
  let O := W.controls
  let X := inputSource A p R
  let Q := joinItems R X
  let g := framePolyGrowthBound A p G' G₀
  have named : ∀ U ∈ R.ordinaryDomainRequirements, U ∈ X.ordinaryDomainRequirements :=
    (refines_inputSource A p R).2.2.2.2.2.2.2.2.2.2.2.2.2
  have contextSource : X.Refines (O.withItems (W.items (operand none))) :=
    (frameJointRequest_refines_source A p G' G₀ R).trans contextDemand
  have source : X.Refines (O.withItems X) := refines_withItems_self contextSource
  have small (o : Option (Fin s)) : (O.withItems X).Refines (W.member (operand o)) := by
    cases o with
    | none => exact withItems_refines_of contextSource
    | some e => exact withItems_refines_of (inputDemand e)
  have paidX : (O.withItems X).Refines (O.withItems Q) := withItems_refines_join O R X
  have paidR : R.Refines (O.withItems Q) := ((refines_inputSource A p R).trans source).trans paidX
  let base := T.withItems Q
  let S : PacketRequest m n k b := { R with ordinaryDomainRequirements := X.ordinaryDomainRequirements }
  have inner : base.weaken (PacketRequest.frameOverlay_refines_right (S := O.withItems X) (Q := O.withItems Q) paidX) rfl =
      T.withItems X :=
    withItems_weaken (S := X) (R := Q) T
      (PacketRequest.frameOverlay_refines_right (S := O.withItems X) (Q := O.withItems Q) paidX)
  have outer : base.weaken (PacketRequest.frameOverlay_refines_right (S := R) (Q := O.withItems Q) paidR) rfl =
      T.withItems S :=
    withItems_weaken (S := S) (R := Q) T
      (PacketRequest.frameOverlay_refines_right (S := R) (Q := O.withItems Q) paidR)
  let index : Fin (s + 1) → Fin u := Fin.cons (operand none) fun e => operand (some e)
  have least (e : Fin (s + 1)) : (O.withItems X).Refines (W.member (index e)) := by
    refine Fin.cases ?_ (fun e => ?_) e
    · exact small none
    · exact small (some e)
  let Facts (U : ControlledPacketTests F b (O.withItems X) ι) : Prop :=
    ∃ (start : ∀ e i, PacketEvaluation (Z (index e)).core (U.test i))
      (J : FrameEstimates U (s + 1) (fun e => Z (index e)) start (fun _ _ _ _ => True)),
      J.commonThreshold = B.threshold ∧ J.growthBound = (fun e => G (index e)) ∧
      (∀ e e', J.crossJoinWeight e e' = B.joinWeight) ∧
      (∀ e, ReadsEstimates (B.bounds (index e)) (J.bounds e)) ∧ FrameRatePairLosses J ∧ FrameRateSourceLosses J
  have facts : Facts (base.weaken (PacketRequest.frameOverlay_refines_right (S := O.withItems X) (Q := O.withItems Q) paidX) rfl) :=
    cast (congrArg Facts inner.symm) (B.block index X least G growth)
  obtain ⟨start, J, threshold, growthJ, weight, reads, pairs, own⟩ := facts
  have startLift (x y : Fin (s + 1)) (i : ι) (sign : Bool) (j : Fin m) :
      (start x i).lift sign j = (start y i).lift sign j := by
    rw [← J.same_lifts x i sign j, ← J.same_lifts y i sign j, (reads x).lift i, (reads y).lift i,
      lifts (index x) (index y) i]
  obtain ⟨side, backgroundSide⟩ := frameJointRequest_side A p G' G₀ R (W.member (operand none)) contextDemand
  have rates' : CommonFar base base.threshold := rates
  -- the background transitions come from the context at its own demands
  have contextGrowth := labelGrowth_castCore isContext (growth (operand none) _
    ((frameJointRequest_refines_background A p G' G₀ R).trans contextDemand))
  rw [growthContext] at contextGrowth
  obtain ⟨cut, w, numerical, names, common, nonnegative, dominates, _, new, _, newFacts⟩ :=
    framePoly_blocks_of_backgrounds A p G' G₀ (R := R) (X := O.withItems X) source paidX paidR side base J startLift
      rates' pairs own (κ := Unit) (fun _ => 0) (fun _ => isContext)
      (fun _ e => e.succ) (fun _ e => isInput e) (fun _ e => (congrFun growthJ _).trans (growthInput e))
      (fun _ => (congrFun growthJ _).trans growthContext)
      (fun _ => polynomialBackgrounds_of_context T (boundsCastCore isContext (B.bounds (operand none)))
        ((frameJointRequest_refines_background A p G' G₀ R).trans contextDemand) contextGrowth backgroundSide
        (refines_inputSource A p R) paidR _ fun i =>
          (((reads 0).backgrounds i).cast isContext isContext).trans
            ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩)
  obtain ⟨losses, growthN, evaluationN, canonical⟩ := newFacts ()
  let N := new ()
  let Good (U : ControlledPacketTests F b (O.withItems S) ι) : Prop :=
    ∃ M : SourcedOn B cut (framePolyAtom A p) U g,
      (∀ i, ReadsOperands (U := fun o => (T.withItems (W.items (operand o))).test i) (M.evaluation i)
        (evaluationCastCore isContext (B.evaluation (operand none) i))
        fun e => evaluationCastCore (isInput e) (B.evaluation (operand (some e)) i)) ∧ CanonicalSourceCuts M.bounds
  have weights : B.joinWeight ≤ w := by
    rw [← weight 0 0]
    exact dominates 0 0
  have good : Good (base.weaken (PacketRequest.frameOverlay_refines_right paidR) rfl) := by
    refine ⟨{
      evaluation := N.evaluation
      bounds := N.bounds
      growth := fun L hL => by
        have grown := N.growth L hL
        rw [show N.growthBound = g from growthN] at grown
        exact grown
      ready := N.ready
      own_losses := losses
      source_origin := fun src => ?_
      factor_transport := ?_
      source_room := fun src j hj => ?_
      column := fun i v safe => N.column i v fun e => (reads e).column i v (safe (index e)) }, fun i => ?_, canonical⟩
    · obtain ⟨e, mid, member, sign, band, join, cost, active⟩ := N.source_origin src
      obtain ⟨old, member', sign', band', join', cost', _, active'⟩ := (reads e).source mid
      exact ⟨index e, old, member'.trans member, sign'.trans sign, band'.trans band, join.trans join',
        fun z hz h => ⟨active' z (active z hz h), fun _ => congrFun (cost.trans cost') z⟩⟩
    · obtain ⟨κ, offset, large, positive, cutoffs, joins⟩ := N.factor_transport
      have nonnegative : 0 ≤ κ := zero_le_one.trans large
      exact ⟨κ, offset, nonnegative, positive,
        fun η c η' c' hη hc hη' hc' i sign j z cost hcost hz _ _ h =>
          numericalLossFactorsAt_mono (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hη') nonnegative)
            (add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hc') nonnegative) le_rfl) hcost
            (cutoffs η c hη hc i sign j z cost hcost hz fun e => (reads e).factors _ _ _ _ _ _ _ (h (index e))),
        fun η c hη hc w' i sign j z _ h => joins η c hη hc w' i sign j z
          fun e => (reads e).join_factors _ _ _ _ _ _ _ (h (index e))⟩
    · refine le_trans ?_ (N.source_room src j hj)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right weights
        (T.test src.member).geometry.constant_positive.le) ((T.test src.member).geometry.epsilon_positive j).le
    · obtain ⟨liftC, cutoffC⟩ := reads_cast isContext (reads 0) i
      change ReadsOperands (N.evaluation i) _ _
      rw [evaluationN i]
      exact ⟨liftC, cutoffC, fun e => (reads_cast (isInput e) (reads e.succ) i).2⟩
  have placed : Good (T.withItems S) := cast (congrArg Good outer) good
  obtain ⟨M, operands, cuts⟩ := placed
  obtain ⟨M', read⟩ := ListMember.restrict M (S' := R)
    ⟨subset_rfl, subset_rfl, subset_rfl, fun _ h => h, le_rfl, fun _ => le_rfl, fun _ h => h, subset_rfl, le_rfl,
      le_rfl, le_rfl, subset_rfl, subset_rfl, named⟩
  refine ⟨cut, M', numerical, names, fun i v h => ?_, fun i => ?_, ?_, ?_⟩
  · have h' := common i v h
    rwa [threshold] at h'
  · obtain ⟨lift, contextCutoffs, inputCutoffs⟩ := operands i
    refine ⟨(read.lift i).trans lift, fun c => ?_, fun e c => ?_⟩
    · exact ⟨(read.cutoffDomain i _).trans (contextCutoffs c).1,
        fun word z => (read.cutoff i _ word z).trans ((contextCutoffs c).2 word z)⟩
    · exact ⟨(read.cutoffDomain i _).trans (inputCutoffs e c).1,
        fun word z => (read.cutoff i _ word z).trans ((inputCutoffs e c).2 word z)⟩
  · exact fun t ht => (read.transition t ht ht).trans (cuts.1 t ht)
  · exact fun l sign j t ht matchAt => (read.background l sign j t ht ht matchAt).trans (cuts.2 l sign j t ht matchAt)

#print axioms polynomialMember_exists

end Hilbert16.CleanRoom.JointGrowth
