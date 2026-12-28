import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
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
import Hilbert16.CleanRoom.Calculus.NumericalSourceCut
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.Tools.JointLawOverlayAdmission
import Hilbert16.CleanRoom.Tools.JointLawPolynomialPairs
import Hilbert16.CleanRoom.Tools.JointLawPolynomialSourceLosses
import Hilbert16.FramePolynomial.Atom
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.BackgroundPreparation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.JointInputData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.NumericalJointAssembly
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.NumericalMemberConstructors
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.NumericalMemberData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.NumericalPreparation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.NumericalSelectedMembers
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.PreparationData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # Appending a polynomial to joint frame estimates -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.PacketCalculus Hilbert16.CleanRoom

variable {Tag : Type} {m n k s t : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {Y : Fin t → FrameAtom C}
  {R O : PacketRequest m n k b} {ι : Type}

/-- An appended joint law supplies the new member's own uniform datum. -/
theorem append_uniform (Z : FrameAtom C) (law : JointLaw C (Fin.snoc Y Z)) :
    UniformDatumLaw Z.core := by
  simpa only [Fin.snoc_last] using law.uniform (Fin.last t)

/-- The selected bounds use the canonical source cuts for every raw and
background transition of their working request.
Source: 03-separation.tex:132–147; 04-calculus.tex:141–158,291–313. -/
def CanonicalSourceCuts {K : PacketCore Tag F n b} {U : PacketRequest m n k b}
    {T : ControlledPacketTests F b U ι} {E : ∀ i, PacketEvaluation K (T.test i)}
    (B : DifferentiatedPacketBounds T E) : Prop :=
  (∀ t ht, (B.transition t ht).truncation =
    sourcePrefixTruncation K.tree t.sign t.band t.prefixValues t.budget) ∧
  ∀ l sign j t ht matchAt, (B.background_transition l sign j t ht matchAt).truncation =
    sourcePrefixTruncation (K.backgroundAtlas l).tree sign j 0 t.budget

/-- The canonical product rule keeps the original response thresholds
inside the actual numerical polynomial frame. -/
theorem framePoly_append_estimates_with_native_thresholds (X : PacketTuple C s) (p : PacketPolynomial s)
    (G : Fin s → PacketRequest m n k b → ℝ) (G₀ : PacketRequest m n k b → ℝ)
    (hQ : (frameJointRequest X p G G₀ R).Refines O) (hR : R.Refines O)
    (A : ControlledPacketTests F b O ι)
    (seed : ∀ e i, PacketEvaluation (Y e).core
      ((A.weaken (PacketRequest.frameOverlay_refines_right hQ) rfl).test i))
    (B : FrameEstimates (A.weaken (PacketRequest.frameOverlay_refines_right hQ) rfl) t Y seed
      (fun _ _ _ _ => True))
    (context : Fin t) (isContext : (Y context).core = C)
    (input : Fin s → Fin t) (isInput : ∀ e, (Y (input e)).core = X.core e)
    (lifts : ∀ x i sign j, (seed x i).lift sign j = (seed context i).lift sign j)
    (growthInput : ∀ e, B.growthBound (input e) = G e)
    (growthContext : B.growthBound context = G₀) :
    let T := A.weaken (PacketRequest.frameOverlay_refines_right hR) rfl
    let Z := Fin.snoc Y (framePolyAtom X p)
    ∀ (seed' : ∀ e i, PacketEvaluation (Z e).core (T.test i)),
      (∀ e i sign j, (seed' e i).lift sign j = (seed context i).lift sign j) →
      ∃ B' : FrameEstimates T (t + 1) Z seed' (fun _ _ _ _ => True),
        (∀ e : Fin t, B'.growthBound e.castSucc = B.growthBound e) ∧
        B'.growthBound (Fin.last t) = framePolyGrowthBound X p G G₀ ∧
        (∀ (e : Fin t) i, HEq (B'.evaluation e.castSucc i)
          ((B.evaluation e i).weaken (PacketRequest.frameOverlay_mono_left O
            (((polyTransitionClosure_refines X p R).trans
              (polyOrdinarySourceRequest_refines X p (polyTransitionClosure X p R))).trans
              (frameJointRequest_refines_source X p G G₀ R))))) ∧
        (∀ i, HEq (B'.evaluation (Fin.last t) i)
          (framePolyOverlayEvaluation X p R (frameJointRequest X p G G₀ R) O
            (frameJointRequest_refines_source X p G G₀ R) hQ hR (A.test i)
            (frameJointContext B context isContext i) (fun e => frameJointInputs X B input isInput e i)
            (fun e => frameJointInputBands X B context isContext input isInput lifts e i))) ∧
        (FrameRatePairLosses B → FrameRateSourceLosses B →
          FrameRatePairLosses B' ∧ FrameRateSourceLosses B') ∧
        (let Q := frameJointRequest X p G G₀ R
         let paid := frameJointRequest_refines_source X p G G₀ R
         FrameRatePairLosses B →
         FrameRawTransitionTail X p R Q O paid hQ hR A Y seed B context isContext input isInput lifts →
         FrameBackgroundTransitionTail X p R Q O paid hQ hR A Y seed B context isContext input isInput lifts →
         PaidByNumericalTail A B.commonThreshold B'.commonThreshold) ∧
        (FrameRatePairLosses B → m = 1 → PaidByNumericalTail A B.commonThreshold B'.commonThreshold) ∧
        CanonicalSourceCuts (B'.bounds (Fin.last t)) ∧
        (∀ e : Fin t, (B'.bounds e.castSucc).threshold = (B.bounds e).threshold) ∧
        ((B'.bounds (Fin.last t)).threshold = B'.commonThreshold) ∧
        ∀ i u, B'.commonThreshold.Ready (A.test i).path u → B.commonThreshold.Ready (A.test i).path u := by
  intro T Z seed' same
  let Q := frameJointRequest X p G G₀ R
  have hsrc := frameJointRequest_refines_source X p G G₀ R
  have hbg := frameJointRequest_refines_background X p G G₀ R
  obtain ⟨hside, hbgside⟩ := frameJointRequest_side X p G G₀ R O hQ
  obtain ⟨P, numerical⟩ := frameNumericalJointPreparation_with_tail X p R Q O hsrc hQ hR A Y seed B
    context isContext input isInput lifts hbg G growthInput G₀ growthContext hside hbgside
  let pick : Fin (t + 1) → Option (Fin t) := Fin.lastCases none some
  have keep (e : Fin (t + 1)) (x : Fin t) (h : pick e = some x) : Z e = Y x := by
    induction e using Fin.lastCases with
    | last => simp [pick] at h
    | cast j =>
      have eq : j = x := by simpa [pick] using h
      simpa [Z, Fin.snoc_castSucc] using congrArg Y eq
  have output (e : Fin (t + 1)) (h : pick e = none) : Z e = framePolyAtom X p := by
    induction e using Fin.lastCases with
    | last => simp [Z, Fin.snoc_last]
    | cast j => simp [pick] at h
  let M := frameJointNumericalSelectedMember X p R Q O hsrc hQ hR A Y seed B context isContext
    input isInput lifts P G G₀ growthInput growthContext Z pick keep output
  let B' := frameJointNumericalEstimatesOfMembers X p R Q O hsrc hQ hR A Y seed B context isContext
    input isInput lifts P Z M seed' same
  let Member := FrameJointNumericalMemberData X p R Q O hsrc hQ hR A Y seed B context isContext
    input isInput lifts P
  have castEvaluation {U V : FrameAtom C} (h : U = V) (member : Member U) (i : ι) :
      HEq ((FrameJointNumericalMemberData.cast X p R Q O hsrc hQ hR A Y seed B context isContext
        input isInput lifts P h member).evaluation i) (member.evaluation i) := by
    subst V
    rfl
  have castThreshold {U V : FrameAtom C} (h : U = V) (member : Member U) :
      (FrameJointNumericalMemberData.cast X p R Q O hsrc hQ hR A Y seed B context isContext
        input isInput lifts P h member).bounds.threshold = member.bounds.threshold := by
    subst V
    rfl
  refine ⟨B', ?_, ?_, ?_, ?_, ?_, numerical, ?_, ?_, ?_, ?_, P.ready_common⟩
  · intro e
    exact frameJointNumericalSelectedMember_growth_some X p R Q O hsrc hQ hR A Y seed B
      context isContext input isInput lifts P G G₀ growthInput growthContext Z pick keep output
      e.castSucc e (by simp [pick])
  · exact frameJointNumericalSelectedMember_growth_none X p R Q O hsrc hQ hR A Y seed B
      context isContext input isInput lifts P G G₀ growthInput growthContext Z pick keep output
      (Fin.last t) (by simp [pick])
  · intro e i
    change HEq ((M e.castSucc).evaluation i) _
    rw [show M e.castSucc = _ from frameJointNumericalSelectedMember_some X p R Q O hsrc hQ hR A
      Y seed B context isContext input isInput lifts P G G₀ growthInput growthContext Z pick keep output
      e.castSucc e (by simp [pick])]
    exact castEvaluation _ _ i
  · intro i
    change HEq ((M (Fin.last t)).evaluation i) _
    rw [show M (Fin.last t) = _ from frameJointNumericalSelectedMember_none X p R Q O hsrc hQ hR A
      Y seed B context isContext input isInput lifts P G G₀ growthInput growthContext Z pick keep output
      (Fin.last t) (by simp [pick])]
    exact castEvaluation _ _ i
  · intro pairs own
    exact ⟨selectedPolynomialFrame_ratePairLosses P pairs G G₀ growthInput growthContext
        Z pick keep output seed' same,
      selectedPolynomialFrame_rateSourceLosses P own pairs G G₀ growthInput growthContext
        Z pick keep output seed' same⟩

  · intro pairs oneBand
    have raw := frameRawTransitionTail_of_single_band X p R Q O hsrc hQ hR A Y seed B
      context isContext input isInput lifts oneBand G growthInput hside
    have bg := frameBackgroundTransitionTail_of_single_band X p R Q O hsrc hQ hR A Y seed B
      context isContext input isInput lifts oneBand hbg G₀ growthContext hbgside
    exact numerical pairs raw bg

  · exact ⟨frameJointNumericalSelectedMember_transition_canonical X p R Q O hsrc hQ hR
      A Y seed B context isContext input isInput lifts P G G₀ growthInput growthContext
      Z pick keep output (Fin.last t) (by simp [pick]),
      frameJointNumericalSelectedMember_background_transition_canonical X p R Q O hsrc hQ hR
        A Y seed B context isContext input isInput lifts P G G₀ growthInput growthContext
        Z pick keep output (Fin.last t) (by simp [pick])⟩
  · intro e
    change (M e.castSucc).bounds.threshold = (B.bounds e).threshold
    rw [show M e.castSucc = _ from frameJointNumericalSelectedMember_some X p R Q O hsrc hQ hR A
      Y seed B context isContext input isInput lifts P G G₀ growthInput growthContext Z pick keep output
      e.castSucc e (by simp [pick])]
    rw [castThreshold]
    rfl
  · change (M (Fin.last t)).bounds.threshold = P.threshold
    rw [show M (Fin.last t) = _ from frameJointNumericalSelectedMember_none X p R Q O hsrc hQ hR A
      Y seed B context isContext input isInput lifts P G G₀ growthInput growthContext Z pick keep output
      (Fin.last t) (by simp [pick])]
    rw [castThreshold]
    rfl

/-- The canonical polynomial product rule retains all the indexed old members
and appends the polynomial, using the old estimates' common join reserve. -/
theorem framePoly_append_estimates_with_tail (X : PacketTuple C s) (p : PacketPolynomial s)
    (G : Fin s → PacketRequest m n k b → ℝ) (G₀ : PacketRequest m n k b → ℝ)
    (hQ : (frameJointRequest X p G G₀ R).Refines O) (hR : R.Refines O)
    (A : ControlledPacketTests F b O ι)
    (seed : ∀ e i, PacketEvaluation (Y e).core
      ((A.weaken (PacketRequest.frameOverlay_refines_right hQ) rfl).test i))
    (B : FrameEstimates (A.weaken (PacketRequest.frameOverlay_refines_right hQ) rfl) t Y seed
      (fun _ _ _ _ => True))
    (context : Fin t) (isContext : (Y context).core = C)
    (input : Fin s → Fin t) (isInput : ∀ e, (Y (input e)).core = X.core e)
    (lifts : ∀ x i sign j, (seed x i).lift sign j = (seed context i).lift sign j)
    (growthInput : ∀ e, B.growthBound (input e) = G e)
    (growthContext : B.growthBound context = G₀) :
    let T := A.weaken (PacketRequest.frameOverlay_refines_right hR) rfl
    let Z := Fin.snoc Y (framePolyAtom X p)
    ∀ (seed' : ∀ e i, PacketEvaluation (Z e).core (T.test i)),
      (∀ e i sign j, (seed' e i).lift sign j = (seed context i).lift sign j) →
      ∃ B' : FrameEstimates T (t + 1) Z seed' (fun _ _ _ _ => True),
        (∀ e : Fin t, B'.growthBound e.castSucc = B.growthBound e) ∧
        B'.growthBound (Fin.last t) = framePolyGrowthBound X p G G₀ ∧
        (∀ (e : Fin t) i, HEq (B'.evaluation e.castSucc i)
          ((B.evaluation e i).weaken (PacketRequest.frameOverlay_mono_left O
            (((polyTransitionClosure_refines X p R).trans
              (polyOrdinarySourceRequest_refines X p (polyTransitionClosure X p R))).trans
              (frameJointRequest_refines_source X p G G₀ R))))) ∧
        (∀ i, HEq (B'.evaluation (Fin.last t) i)
          (framePolyOverlayEvaluation X p R (frameJointRequest X p G G₀ R) O
            (frameJointRequest_refines_source X p G G₀ R) hQ hR (A.test i)
            (frameJointContext B context isContext i) (fun e => frameJointInputs X B input isInput e i)
            (fun e => frameJointInputBands X B context isContext input isInput lifts e i))) ∧
        (FrameRatePairLosses B → FrameRateSourceLosses B →
          FrameRatePairLosses B' ∧ FrameRateSourceLosses B') ∧
        (let Q := frameJointRequest X p G G₀ R
         let paid := frameJointRequest_refines_source X p G G₀ R
         FrameRatePairLosses B →
         FrameRawTransitionTail X p R Q O paid hQ hR A Y seed B context isContext input isInput lifts →
         FrameBackgroundTransitionTail X p R Q O paid hQ hR A Y seed B context isContext input isInput lifts →
         PaidByNumericalTail A B.commonThreshold B'.commonThreshold) ∧
        (FrameRatePairLosses B → m = 1 → PaidByNumericalTail A B.commonThreshold B'.commonThreshold) ∧
        CanonicalSourceCuts (B'.bounds (Fin.last t)) := by
  intro T Z seed' same
  obtain ⟨B', old, output, readback, polynomial, losses, numerical, terminal, cuts, _, _, _⟩ :=
    framePoly_append_estimates_with_native_thresholds X p G G₀ hQ hR A seed B
      context isContext input isInput lifts growthInput growthContext seed' same
  exact ⟨B', old, output, readback, polynomial, losses, numerical, terminal, cuts⟩

/-- Append the polynomial estimates and retain the actual evaluations,
growth functions and fixed numerical source losses.
Source: 03-separation.tex:149–204; 04-calculus.tex:245–313,407–429. -/
theorem framePoly_append_estimates (X : PacketTuple C s) (p : PacketPolynomial s)
    (G : Fin s → PacketRequest m n k b → ℝ) (G₀ : PacketRequest m n k b → ℝ)
    (hQ : (frameJointRequest X p G G₀ R).Refines O) (hR : R.Refines O)
    (A : ControlledPacketTests F b O ι)
    (seed : ∀ e i, PacketEvaluation (Y e).core
      ((A.weaken (PacketRequest.frameOverlay_refines_right hQ) rfl).test i))
    (B : FrameEstimates (A.weaken (PacketRequest.frameOverlay_refines_right hQ) rfl) t Y seed
      (fun _ _ _ _ => True))
    (context : Fin t) (isContext : (Y context).core = C)
    (input : Fin s → Fin t) (isInput : ∀ e, (Y (input e)).core = X.core e)
    (lifts : ∀ x i sign j, (seed x i).lift sign j = (seed context i).lift sign j)
    (growthInput : ∀ e, B.growthBound (input e) = G e)
    (growthContext : B.growthBound context = G₀) :
    let T := A.weaken (PacketRequest.frameOverlay_refines_right hR) rfl
    let Z := Fin.snoc Y (framePolyAtom X p)
    ∀ (seed' : ∀ e i, PacketEvaluation (Z e).core (T.test i)),
      (∀ e i sign j, (seed' e i).lift sign j = (seed context i).lift sign j) →
      ∃ B' : FrameEstimates T (t + 1) Z seed' (fun _ _ _ _ => True),
        (∀ e : Fin t, B'.growthBound e.castSucc = B.growthBound e) ∧
        B'.growthBound (Fin.last t) = framePolyGrowthBound X p G G₀ ∧
        (∀ (e : Fin t) i, HEq (B'.evaluation e.castSucc i)
          ((B.evaluation e i).weaken (PacketRequest.frameOverlay_mono_left O
            (((polyTransitionClosure_refines X p R).trans
              (polyOrdinarySourceRequest_refines X p (polyTransitionClosure X p R))).trans
              (frameJointRequest_refines_source X p G G₀ R))))) ∧
        (∀ i, HEq (B'.evaluation (Fin.last t) i)
          (framePolyOverlayEvaluation X p R (frameJointRequest X p G G₀ R) O
            (frameJointRequest_refines_source X p G G₀ R) hQ hR (A.test i)
            (frameJointContext B context isContext i) (fun e => frameJointInputs X B input isInput e i)
            (fun e => frameJointInputBands X B context isContext input isInput lifts e i))) ∧
        (FrameRatePairLosses B → FrameRateSourceLosses B →
          FrameRatePairLosses B' ∧ FrameRateSourceLosses B') := by
  intro T Z seed' same
  obtain ⟨B', old, output, readback, polynomial, losses, _, _, _⟩ :=
    framePoly_append_estimates_with_tail X p G G₀ hQ hR A seed B
      context isContext input isInput lifts growthInput growthContext seed' same
  exact ⟨B', old, output, readback, polynomial, losses⟩

#print axioms framePoly_append_estimates_with_native_thresholds
#print axioms framePoly_append_estimates_with_tail

#print axioms JointGrowth.single
#print axioms append_uniform
#print axioms framePoly_append_estimates

end Hilbert16.CleanRoom.JointGrowth
