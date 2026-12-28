import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.MarkReads
import Hilbert16.CleanRoom.Calculus.PrunedMembers
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawAppendFrame
import Hilbert16.CleanRoom.Tools.JointLawListMembers
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.Tools.JointLawMarkGerms
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawPolynomialDemands
import Hilbert16.CleanRoom.Tools.JointLawPolynomialMember
import Hilbert16.CleanRoom.Tools.JointLawPolynomialSeed
import Hilbert16.CleanRoom.Tools.JointLawPolynomialSeededReply
import Hilbert16.CleanRoom.Tools.JointLawPolynomialSeeds
import Hilbert16.CleanRoom.Tools.JointLawTerminalMarks
import Hilbert16.FramePolynomial.Atom
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.FramePolynomial.Pending.FramePolyPlanned
import Hilbert16.OrdinaryPacketPackages.Pending.FittedSourcePlan
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
/-! # The law of a list with a polynomial in its members

The context and the inputs of a polynomial are members of the list. The context has the full prepared demand, with the
sources of the backgrounds, and the inputs have the sources of the polynomial. The canonical truncations are used for
the polynomial and for the backgrounds.
Source: `03-separation.tex:91–112,132–205,1107–1115,1211–1254`;
`04-calculus.tex:34–77,95–158,223–241,245–313,407–432`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.PacketCalculus Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint.Elimination Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k s v : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {Y : Fin v → FrameAtom C}

open Classical in
/-- The demand of a polynomial on one member: the full prepared demand for the context, and the sources of the
polynomial for an input. Source: `04-calculus.tex:46–77,95–158,245–313`. -/
def polynomialNeed (X : PacketTuple C s) (p : PacketPolynomial s) (G : Fin v → PacketRequest m n k b → ℝ) (c₀ : Fin v)
    (input : Fin s → Fin v) (x : Fin v) (R : PacketRequest m n k b) : PacketRequest m n k b :=
  if x = c₀ then frameJointRequest X p (G ∘ input) (G c₀) R else inputSource X p R

section Need

variable {X : PacketTuple C s} {p : PacketPolynomial s} {G : Fin v → PacketRequest m n k b → ℝ} {c₀ : Fin v}
  {input : Fin s → Fin v}

theorem polynomialNeed_context (R : PacketRequest m n k b) :
    polynomialNeed X p G c₀ input c₀ R = frameJointRequest X p (G ∘ input) (G c₀) R := if_pos rfl

theorem inputSource_refines_need (x : Fin v) (R : PacketRequest m n k b) :
    (inputSource X p R).Refines (polynomialNeed X p G c₀ input x R) := by
  unfold polynomialNeed
  split_ifs
  · exact frameJointRequest_refines_source X p _ _ R
  · exact PacketRequest.refines_refl _

theorem polynomialNeed_refines (x : Fin v) (R : PacketRequest m n k b) :
    (polynomialNeed X p G c₀ input x R).Refines (frameJointRequest X p (G ∘ input) (G c₀) R) := by
  unfold polynomialNeed
  split_ifs
  · exact PacketRequest.refines_refl _
  · exact frameJointRequest_refines_source X p _ _ R

theorem polynomialNeed_items (x : Fin v) {R R' : PacketRequest m n k b} (h : R.SameItems R') :
    (polynomialNeed X p G c₀ input x R).SameItems (polynomialNeed X p G c₀ input x R') := by
  cases R
  cases R'
  obtain ⟨labels, joins, uses, transitions, normalizations, room, named⟩ := h
  dsimp only at labels joins uses transitions normalizations room named
  subst labels joins uses transitions normalizations room named
  unfold polynomialNeed
  split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem polynomialNeed_listItems (x : Fin v) {R R' : PacketRequest m n k b} (h : R.SameListItems R') :
    (polynomialNeed X p G c₀ input x R).SameListItems (polynomialNeed X p G c₀ input x R') := by
  cases R
  cases R'
  obtain ⟨labels, joins, uses, transitions, normalizations, named⟩ := h
  dsimp only at labels joins uses transitions normalizations named
  subst labels joins uses transitions normalizations named
  unfold polynomialNeed
  split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem polynomialNeed_before (x : Fin v) {R R' : PacketRequest m n k b} (h : R.SameBeforeCeiling R') :
    (polynomialNeed X p G c₀ input x R).SameBeforeCeiling (polynomialNeed X p G c₀ input x R') := by
    cases R
    cases R'
    obtain ⟨labels, joins, uses, words, transitions, normalizations, jet, taylor, buffers, safe, collar, room, named⟩ := h
    dsimp only at labels joins uses words transitions normalizations jet taylor buffers safe collar room named
    subst labels joins uses words transitions normalizations jet taylor buffers safe collar room named
    unfold polynomialNeed
    split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Need

/-- The closed demand does not depend on the numerical controls and the derivative words.
Source: `03-separation.tex:91–112`; `04-calculus.tex:46–77`. -/
theorem polynomialNext_items (X : PacketTuple C s) (p : PacketPolynomial s) {R R' : PacketRequest m n k b}
    (h : R.SameItems R') : (polynomialNext X p R).SameItems (polynomialNext X p R') := by
  cases R
  cases R'
  obtain ⟨labels, joins, uses, transitions, normalizations, room, named⟩ := h
  dsimp only at labels joins uses transitions normalizations room named
  subst labels joins uses transitions normalizations room named
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The items of the closed demand do not read the ordinary room. -/
theorem polynomialNext_listItems (X : PacketTuple C s) (p : PacketPolynomial s) {R R' : PacketRequest m n k b}
    (h : R.SameListItems R') : (polynomialNext X p R).SameListItems (polynomialNext X p R') := by
  cases R
  cases R'
  obtain ⟨labels, joins, uses, transitions, normalizations, named⟩ := h
  dsimp only at labels joins uses transitions normalizations named
  subst labels joins uses transitions normalizations named
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem polynomialNext_before (X : PacketTuple C s) (p : PacketPolynomial s) {R R' : PacketRequest m n k b}
    (h : R.SameBeforeCeiling R') : (polynomialNext X p R).SameBeforeCeiling (polynomialNext X p R') := by
    cases R
    cases R'
    obtain ⟨labels, joins, uses, words, transitions, normalizations, jet, taylor, buffers, safe, collar, room, named⟩ := h
    dsimp only at labels joins uses words transitions normalizations jet taylor buffers safe collar room named
    subst labels joins uses words transitions normalizations jet taylor buffers safe collar room named
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 800000 in
/-- A polynomial in members of a list, as a rule.
Source: `03-separation.tex:91–112,132–205`; `04-calculus.tex:46–77,95–158,245–313,407–432`. -/
def polynomialRule {V : ServedChart C} (X : PacketTuple C s) (p : PacketPolynomial s) (c₀ : Fin v) (isContext : (Y c₀).core = C)
    (input : Fin s → Fin v) (isInput : ∀ i, (Y (input i)).core = X.core i) (G : Fin v → PacketRequest m n k b → ℝ) :
    ListRule V Y G (framePolyAtom X p) (framePolyGrowthBound X p (G ∘ input) (G c₀)) where
  Slot := Option (Fin s)
  slots := inferInstance
  operand := fun o => o.elim c₀ input
  top := none
  next := polynomialNext X p
  need := polynomialNeed X p G c₀ input
  Closed := ClosedDemands (framePolyCore X p)
  backgrounds := none
  next_pays R := ⟨polynomialNext_refines X p R, fun _ h => h, le_rfl, le_rfl⟩
  next_transitions _ := rfl
  next_normalizations _ := rfl
  next_ordinary _ := rfl
  next_joins _ := rfl
  next_ceilings _ := rfl
  next_keeps _ := ⟨Finset.Subset.rfl, le_rfl, le_rfl⟩
  next_words h := h
  next_items h := polynomialNext_items X p h
  next_listItems h := polynomialNext_listItems X p h
  next_before h := polynomialNext_before X p h
  next_closed R room := closedDemands_plan (framePolyCore X p) R room
  children closed := closed.children
  next_fits closed fit := polynomialNext_fits closed fit
  need_pays x R := by
    unfold polynomialNeed
    split_ifs
    · exact ⟨refines_frameJoint X p _ _ R, fun _ h => h, le_rfl, le_rfl⟩
    · exact ⟨refines_inputSource X p R, fun _ h => h, le_rfl, le_rfl⟩
  need_top o R := by
    rw [show (none : Option (Fin s)).elim c₀ input = c₀ from rfl, polynomialNeed_context]
    exact polynomialNeed_refines _ R
  need_joins x R := by
    unfold polynomialNeed
    split_ifs <;> rfl
  need_ceilings x R := by
    unfold polynomialNeed
    split_ifs <;> rfl
  need_items x {_ _} h := polynomialNeed_items x h
  need_listItems x {_ _} h words := ⟨polynomialNeed_listItems x h, by
    unfold polynomialNeed
    split_ifs <;> exact words⟩
  need_before x {_ _} h := polynomialNeed_before x h
  need_orders x R := by
    unfold polynomialNeed
    split_ifs <;> exact ⟨le_rfl, le_rfl⟩
  need_normalizations x R := by
    unfold polynomialNeed
    split_ifs <;> exact subset_rfl
  need_transitions x L R := by
    unfold polynomialNeed
    split_ifs <;> exact frameJointRequest_transitions X p (G ∘ input) (G c₀) L R
  need_fits o R S B room paid later smaller larger fit := by
    unfold polynomialNeed at paid ⊢
    split_ifs at paid ⊢ with isC
    · rw [show (Y (o.elim c₀ input)).core = C from (congrArg (fun x => (Y x).core) isC).trans isContext]
      exact contextDemand_fits paid smaller larger fit
    · rcases o with _ | i
      · exact (isC rfl).elim
      · rw [show (Y ((some i).elim c₀ input)).core = X.core i from isInput i]
        exact inputDemand_fits paid later smaller larger fit i
  need_keeps {R S B room} paid later smaller larger fit inner outer := by
    rw [show (none : Option (Fin s)).elim c₀ input = c₀ from rfl, polynomialNeed_context] at paid ⊢
    exact sourceRoom_keeps paid smaller larger fit inner outer
  ordinary t read := by
    refine ⟨?_, mem_iInter.mpr fun i => ?_⟩
    · have h := read none
      change t ∈ (Y c₀).core.ordinaryDomain at h
      rwa [isContext] at h
    · have h := read (some i)
      change t ∈ (Y (input i)).core.ordinaryDomain at h
      rwa [isInput i] at h
  side _ := 1
  ceil _ _ := 1
  side_positive _ := one_pos
  ceil_positive _ _ := one_pos
  side_shape _ _ _ := rfl
  ceil_shape _ _ _ := rfl
  ceil_band _ _ _ _ := rfl
  reply {u W ι} A _ _ S _ _ E := by
    choose src lifts reads using fun i => blockSeed_exists (R := S) (W := W.controls.withItems S) (p := p)
      (context := c₀) (input := input) isContext isInput none (E i)
    refine ⟨fun o i => match o with
      | none => src i none
      | some j => src i (some j), fun o i => ?_, ?_⟩
    · rcases o with _ | j
      · exact lifts i none
      · exact lifts i (some j)
    intro L B place same rates sameLift liftE G' growth growths paid agree _ _
    have isC : (L (place none)).core = C := (congrArg FrameAtom.core (same none)).trans isContext
    have isI (i) : (L (place (some i))).core = X.core i := (congrArg FrameAtom.core (same (some i))).trans (isInput i)
    have contextPaid : (frameJointRequest X p (G ∘ input) (G c₀) S).Refines (W.member (place none)) := by
      have h := paid none
      rwa [show (none : Option (Fin s)).elim c₀ input = c₀ from rfl, polynomialNeed_context] at h
    obtain ⟨cut, M, cutRates, names, _, operands, canonical⟩ :=
      polynomialMember_exists X p B G' growth rates sameLift place isC isI
        (G' := G ∘ input) (G₀ := G c₀) (fun i => growths (some i)) (growths none) S contextPaid
        fun i => (inputSource_refines_need _ S).trans (paid (some i))
    refine ⟨cut, M, cutRates, names, fun i => ?_, fun i => ?_, canonical.1, canonical.2⟩
    · rw [(operands i).1, evaluationCastCore_lift]
      exact liftE i
    · obtain ⟨contextReads, inputReads⟩ := reads i
      obtain ⟨_, contextCutoffs, inputCutoffs⟩ := operands i
      intro d word z here there
      change C.Cutoff ⊕ (Σ e : Fin s, (X.core e).Cutoff) at d
      rcases d with d | ⟨j, d⟩
      · have read := agreement_cast (congrArg FrameAtom.core (same none)) isContext _ _ (agree none i)
        exact ((contextCutoffs d).2 word z).trans
          ((read d word z ((contextCutoffs d).1 ▸ here) ((contextReads d).1 ▸ there)).trans ((contextReads d).2 word z))
      · have read := agreement_cast (congrArg FrameAtom.core (same (some j))) (isInput j) _ _ (agree (some j) i)
        exact ((inputCutoffs j d).2 word z).trans
          ((read d word z ((inputCutoffs j d).1 ▸ here) ((inputReads j d).1 ▸ there)).trans ((inputReads j d).2 word z))

/-- The law of a finite list passes to a polynomial in its members.
Source: `03-separation.tex:78–205,1107–1115,1211–1254`; `04-calculus.tex:34–77,90–158,223–241,245–313,407–432`. -/
theorem FiniteListLaw.polynomial {V : ServedChart C} {near : Set (ComplexSpace n)} {order : ℕ}
    (law : FiniteListLaw V near order Y) (X : PacketTuple C s) (p : PacketPolynomial s) (c₀ : Fin v)
    (isContext : (Y c₀).core = C) (input : Fin s → Fin v) (isInput : ∀ i, (Y (input i)).core = X.core i) :
    FiniteListLaw V near order (Fin.snoc (α := fun _ => FrameAtom C) Y (framePolyAtom X p)) :=
  law.append (framePolyAtom X p) (framePoly_terminalMarksFree X p)
    (fun sign j t t' y _ h => framePoly_sameGerms X p (isContext ▸ h c₀) fun i => isInput i ▸ h (input i))
    (coherence_of_injective_lift (framePolyAtom X p).core Function.injective_id)
    (fun G shape => ⟨_, fun P Q shaped => framePolyGrowthBound_sameShape X p _ (fun i => shape (input i)) _ (shape c₀) shaped,
      ⟨polynomialRule X p c₀ isContext input isInput G⟩⟩) (Hilbert16.PacketCalculus.polyRealDomain_subset X)
    (framePolyAtom_zeroPrefixPruned X (fun i => isInput i ▸ law.zero_pruned (input i)) p)

#print axioms polynomialRule
#print axioms FiniteListLaw.polynomial

end Hilbert16.CleanRoom.JointGrowth
