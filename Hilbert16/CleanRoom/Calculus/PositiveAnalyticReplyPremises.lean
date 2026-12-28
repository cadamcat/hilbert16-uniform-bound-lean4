import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.Positive.UniformPositivePacketBounds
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
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEarlierWindow
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEvaluate
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticListJoint
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticListRule
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticMemberTransitions
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOutputBounds
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticRetag
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWindow
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawSmallerItems
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
import Hilbert16.OrdinaryPacketPackages.Affine.Words
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The output's bounds at the joint estimates of the frame and the members of a list

In a reply of the analytic rule the output is evaluated at its demand `S` together with the uses of the source plans of
its transitions (`PositiveAnalytic.childDemand`), and the frame and the members are estimated at their common demand
`memberRequest`. The first demand refines the second, also after the members' sources are added; every word up to the
longest word of the output is a word of the members; and at every transition the parent label is demanded on the
fringe of its band and every child label of the canonical truncation is demanded there, since the source plan of the
transition lists these uses. The frame and the members read one lift, so their logarithms, which are one lifted
function, agree on the rooms (`PositiveAnalytic.logarithm_jet_eq_of_lifts`). So the output has an evaluation with
differentiated bounds from the joint estimates of the frame and the members, with the members read at the frame's
terminal marks, given their zero-prefix window and transition data
(`PositiveAnalytic.exists_output_differentiatedBounds_of_frame`).
Source: `03-separation.tex:91–147`; `04-calculus.tex:46–77,95–158,245–313,569–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.AnalyticOperations
open Hilbert16.CleanRoom.JointGrowth Hilbert16.FramePolynomial

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}

/-! ### The demands of a reply -/

section Demands

/-- Demands at common controls refine as their items do. -/
theorem withItems_refines_withItems (Q : PacketRequest m n k b) {S S' : PacketRequest m n k b} (h : S.Refines S') :
    (Q.withItems S).Refines (Q.withItems S') := by
  obtain ⟨labels, _, words, uses, _, _, transitions, normalizations, _, _, _, _, _, named⟩ := h
  exact ⟨labels, subset_rfl, words, uses, le_rfl, fun _ => le_rfl, transitions, normalizations, le_rfl, le_rfl, le_rfl,
    subset_rfl, subset_rfl, named⟩

theorem childUses_refines_member (A : PacketTuple C s) (tree : PacketTree m n b) (S : PacketRequest m n k b) :
    (childUses C tree S).Refines (memberRequest A tree S) :=
  (sourceRequest_refines A _).trans (sourceRequest_refines_member A tree S)

variable (H : RegularOperation A B) (rm : Room A H.domain) (Q S : PacketRequest m n k b)

/-- The demand at which the output is evaluated in a reply: the output's demand with the uses of the source plans of
its transitions, at the controls `Q`. -/
abbrev childDemand : PacketRequest m n k b :=
  Q.withItems (childUses C (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H) S)

/-- The demand of the frame and the members in a reply, at the controls `Q`. -/
abbrev memberDemand : PacketRequest m n k b :=
  Q.withItems (memberRequest A (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H) S)

/-- The finite items and words of the operand demand are determined by those of the output
and the selected joins of the working request. Source: `04-calculus.tex:34–39,95–127,245–313`. -/
theorem memberDemand_listItems {O O' R R' : PacketRequest m n k b}
    (joins : O'.retainedJoins = O.retainedJoins) (items : R.SameListItems R')
    (words : R'.derivatives = R.derivatives) :
    (memberDemand H O R).SameListItems (memberDemand H O' R') ∧
      (memberDemand H O' R').derivatives = (memberDemand H O R).derivatives := by
  let tree := Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H
  have expanded := memberRequest_listItems A tree items
  exact ⟨⟨expanded.labels, joins, expanded.domainUses, expanded.transitions,
    expanded.normalizations, expanded.ordinaryDomainRequirements⟩, memberRequest_words A tree words⟩

theorem childDemand_refines : (childDemand H Q S).Refines (memberDemand H Q S) :=
  withItems_refines_withItems Q (childUses_refines_member A _ S)

theorem childDemand_source_refines : (sourceRequest A (childDemand H Q S)).Refines (memberDemand H Q S) :=
  withItems_refines_withItems Q (sourceRequest_refines_member A _ S)

/-- Every word up to the longest word of the output is a word of the frame and the members. -/
theorem childDemand_words (w : List (ComplexDerivativeSlot (n + k)))
    (hw : w.length ≤ (childDemand H Q S).derivatives.sup List.length) : w ∈ (memberDemand H Q S).derivatives :=
  OrdinaryPacketPackages.mem_wordsUpTo.mpr hw

/-- **The parent and the children of a transition are demanded on its fringe.** At a transition of the output's demand,
on the fringe of its band, the parent label and every child label of the canonical truncation are demanded by the uses
of the source plan of the transition. -/
theorem childDemand_mainDemand {R : PacketRequest m n k b} (T : PacketTest F n b R) {t : TransitionRequest m}
    (ht : t ∈ S.transitions) {z : ℂ} (hz : z ∈ T.ownerRegion t.sign t.band .fringe) :
    T.MainDemandAt (childDemand H Q S) t.sign ⟨t.band.castSucc, t.prefixValues⟩ z ∧
      ∀ c ∈ outputTerms H rm t.sign t.band t.prefixValues t.budget,
        T.MainDemandAt (childDemand H Q S) t.sign (PacketLabel.child t.band t.prefixValues c) z := by
  have hp : ({ sign := t.sign, label := ⟨t.band.castSucc, t.prefixValues⟩, backgroundNode := none,
               owner := t.band, region := .band } : PacketDomainUse m) ∈ (childDemand H Q S).domainUses :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, List.mem_cons_self⟩)
  refine ⟨Or.inr ⟨_, hp, rfl, rfl, rfl, Or.inl rfl,
    BandRoom.fringe_subset_belowSide (T.geometry.room t.sign t.band) hz⟩, fun c hc => ?_⟩
  have hc' : ({ sign := t.sign, label := PacketLabel.child t.band t.prefixValues c, backgroundNode := none,
                owner := t.band, region := .fringe } : PacketDomainUse m) ∈ (childDemand H Q S).domainUses :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_map.mpr ⟨c, Finset.mem_toList.mpr hc, rfl⟩))⟩)
  exact Or.inr ⟨_, hc', rfl, rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩), hz⟩

end Demands

/-! ### The lifts and the logarithms of frame estimates -/

section Logarithms

open Filter Topology

/-- **Logarithms read at one lift.** Two evaluations on one test of cores with the same logarithms and the same lifts
have the same logarithm jets on the rooms: there both are given by representatives of one lifted function with one
tag, which agree near the point. -/
theorem logarithm_jet_eq_of_lifts {K K' : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation K T) (E' : PacketEvaluation K' T) (same : K'.logarithm = K.logarithm)
    (lifts : ∀ sign j, E'.lift sign j = E.lift sign j) {sign : Bool} {j l : Fin m}
    (u : List (ComplexDerivativeSlot (n + k))) {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain) :
    (E'.logarithm sign j l).jet u z = (E.logarithm sign j l).jet u z := by
  obtain ⟨W, r, -, hzW, tag, rep⟩ := (E.logarithm sign j l).locally_represented z hz
  obtain ⟨W', r', -, hzW', tag', rep'⟩ := (E'.logarithm sign j l).locally_represented z hz
  rw [(rep' z ⟨hzW', hz⟩).2 u, (rep z ⟨hzW, hz⟩).2 u]
  have tagr : (K.logarithm sign j l).tag r = E.lift sign j := tag.trans (E.logarithm_lift sign j l)
  have key : ∀ (g' : LiftedFunction Tag (n + k)), g' = K.logarithm sign j l → ∀ r' : g'.Representative,
      g'.tag r' = E.lift sign j → T.input z ∈ g'.domain r' →
        complexIndependentJet u (g'.value r') (T.input z) =
          complexIndependentJet u ((K.logarithm sign j l).value r) (T.input z) := by
    intro g' hg
    subst hg
    intro r' ht' hd'
    have hd := (rep z ⟨hzW, hz⟩).1
    have near : (K.logarithm sign j l).value r' =ᶠ[𝓝 (T.input z)] (K.logarithm sign j l).value r :=
      eventuallyEq_of_mem ((((K.logarithm sign j l).domain_open r').inter
        ((K.logarithm sign j l).domain_open r)).mem_nhds ⟨hd', hd⟩)
        ((K.logarithm sign j l).overlap r' r (ht'.trans tagr.symm))
    exact (complexIndependentJet_eventuallyEq near u).eq_of_nhds
  exact key (K'.logarithm sign j l) (congrFun (congrFun (congrFun same sign) j) l) r'
    (tag'.trans ((E'.logarithm_lift sign j l).trans (lifts sign j))) (rep' z ⟨hzW', hz⟩).1

end Logarithms

section Frame

variable {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι} {Y' : Fin (s + 1) → FrameAtom C}
  {start : ∀ e i, PacketEvaluation (Y' e).core (T.test i)}
  {Good : ∀ (R : PacketRequest m n k b) (T : PacketTest F n b R) (e : Fin (s + 1)), PacketEvaluation (Y' e).core T → Prop}
  (J : FrameEstimates T (s + 1) Y' start Good) (h₀ : (Y' 0).core = C) (hm : ∀ e, (Y' e.succ).core = A.core e)

/-- The frame's evaluation of frame estimates whose first atom has the frame's core. -/
abbrev frameEvaluation (i : ι) : PacketEvaluation C (T.test i) :=
  evaluationCastCore h₀ (J.evaluation 0 i)

/-- The members' evaluations of frame estimates whose other atoms have the members' cores. -/
abbrev memberEvaluation (i : ι) (e : Fin s) : PacketEvaluation (A.core e) (T.test i) :=
  evaluationCastCore (hm e) (J.evaluation e.succ i)

/-- When the atoms of frame estimates read one lift, the members read the frame's lift. -/
theorem frame_lifts (lifts : ∀ e e' i, (J.evaluation e i).lift = (J.evaluation e' i).lift) (i : ι) (e : Fin s)
    (sign : Bool) (j : Fin m) : (memberEvaluation J hm i e).lift sign j = (frameEvaluation J h₀ i).lift sign j := by
  dsimp only [memberEvaluation, frameEvaluation]
  rw [evaluationCastCore_lift, evaluationCastCore_lift, lifts e.succ 0 i]

/-- The members of frame estimates read at the frame's terminal marks, where their terminal raws keep their marks. -/
abbrev markedMember (marks : ∀ e, TerminalMarksFree (A.core e).toPacketAtlas)
    (backgrounds : ∀ e l, TerminalMarksFree ((A.core e).backgroundAtlas l)) (i : ι) (e : Fin s) :
    PacketEvaluation (A.core e) (T.test i) :=
  retagMembers (fun i => (frameEvaluation J h₀ i).terminalLift) marks backgrounds (memberEvaluation J hm) i e

end Frame

/-! ### The members read on a family with positive bounds -/

section Reading

variable (H : RegularOperation A B) {O : PacketRequest m n k b} {ι : Type}

/-- **The members read on a family with positive bounds.** A family on which every member has positive bounds, whose
tests read the points of `fam` from the backstep `β` before its working anchors: with the same inputs, rooms, sides
and fringes at least those of `fam`, ordinary tests in the admission ball of the operation, the zero-prefix domains
of `Em` there and the zero-prefix lifts of `Em`, the lifts of `Em` at every band, the domains of `Em` there at the
children of the zero prefixes below the last band, every word up to the length `N`, and thresholds readied by those of
`fam`. It speaks of the members only.
Source: `04-calculus.tex:46–77,197–205,540–605`. -/
structure MemberReading (fam : ControlledPacketTests F b O ι) (Em : ∀ i e, PacketEvaluation (A.core e) (fam.test i))
    (β : ℝ) (N : ℕ) where
  request : PacketRequest m n k b
  family : ControlledPacketTests F b request ι
  evaluation : ∀ i e, PacketEvaluation (A.core e) (family.test i)
  positive : ∀ e, UniformPositivePacketBounds (A.core e) (B e).zero.value family (fun i => evaluation i e)
  words : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N → w ∈ request.derivatives
  ordinary : ∀ i sign j z, z ∈ ((family.test i).geometry.room sign j).domain →
    dist ((family.test i).ordinary.value z) (fun j => (b j : ℂ)) ≤ admissionRadius H
  anchor : ∀ i, (family.test i).workingAnchor ≤ (fam.test i).workingAnchor - β
  input : ∀ i z, (fam.test i).input z = (family.test i).input z
  below : ∀ i sign j, ((fam.test i).geometry.room sign j).belowSide ⊆ ((family.test i).geometry.room sign j).belowSide
  fringe : ∀ i sign j, ((fam.test i).geometry.room sign j).fringe ⊆ ((family.test i).geometry.room sign j).fringe
  room : ∀ i sign j, ((fam.test i).geometry.room sign j).domain ⊆ ((family.test i).geometry.room sign j).domain
  domain : ∀ i e sign d z, (fam.test i).workingAnchor - β ≤ z.re →
    z ∈ (Em i e).domain sign ⟨d, 0⟩ → z ∈ (evaluation i e).domain sign ⟨d, 0⟩
  zero_lift : ∀ i e sign d, ((Em i e).raw sign ⟨d, 0⟩).lift = ((evaluation i e).raw sign ⟨d, 0⟩).lift
  lift : ∀ i e sign j, (evaluation i e).lift sign j = (Em i e).lift sign j
  child_domain : ∀ i e sign (j : Fin m), j.val + 1 < m → ∀ (c : ℝ) z, (fam.test i).workingAnchor - β ≤ z.re →
    z ∈ (Em i e).domain sign (PacketLabel.child j 0 c) → z ∈ (evaluation i e).domain sign (PacketLabel.child j 0 c)
  threshold : ∀ Hx : RateThreshold m, (∀ c ∈ Hx.comparisons, ∃ t ∈ family.threshold.comparisons, c.1 = t.1) →
    ∃ Hy : RateThreshold m, (∀ c ∈ Hy.comparisons, ∃ t ∈ fam.threshold.comparisons, c.1 = t.1) ∧
      ∀ i u, Hy.Ready (fam.test i).path u → Hx.Ready (family.test i).path u

end Reading

section NoMembers

variable {A₀ : PacketTuple C 0} {B₀ : ∀ i, ZeroCoefficientData (A₀.core i)} (H₀ : RegularOperation A₀ B₀)
  {O : PacketRequest m n k b} {ι : Type}

/-- An inhabitant: without members a family whose ordinary tests lie in the admission ball and whose request has the
words up to `N` is its own reading at a backstep `β ≤ 0`. -/
def MemberReading.ofNoMembers (fam : ControlledPacketTests F b O ι) (Em : ∀ i e, PacketEvaluation (A₀.core e) (fam.test i))
    {β : ℝ} (hβ : β ≤ 0) {N : ℕ} (words : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N → w ∈ O.derivatives)
    (ordinary : ∀ i sign j z, z ∈ ((fam.test i).geometry.room sign j).domain →
      dist ((fam.test i).ordinary.value z) (fun j => (b j : ℂ)) ≤ admissionRadius H₀) :
    MemberReading H₀ fam Em β N where
  request := O
  family := fam
  evaluation := Em
  positive e := e.elim0
  words := words
  ordinary := ordinary
  anchor _ := by linarith
  input _ _ := rfl
  below _ _ _ := subset_rfl
  fringe _ _ _ := subset_rfl
  room _ _ _ := subset_rfl
  domain _ e := e.elim0
  zero_lift _ e := e.elim0
  lift _ e := e.elim0
  child_domain _ e := e.elim0
  threshold Hx hx := ⟨Hx, hx, fun _ _ h => h⟩

end NoMembers

/-- The block of a list which reads one lift reads one lift. -/
theorem frame_lifts_of_reads {u r : ℕ} {W : ListRequest m n k u b} {ι : Type} {Af : ControlledPacketTests F b W.controls ι}
    {L : Fin u → FrameAtom C} (BL : OwnEstimates W Af L) {index : Fin r → Fin u} {X : PacketRequest m n k b}
    {start : ∀ e i, PacketEvaluation (L (index e)).core ((Af.withItems X).test i)}
    {Good : ∀ (R : PacketRequest m n k b) (T : PacketTest F n b R) (e : Fin r),
      PacketEvaluation (L (index e)).core T → Prop}
    {J : FrameEstimates (Af.withItems X) r (fun e => L (index e)) start Good}
    (reads : ∀ e, ReadsEstimates (BL.bounds (index e)) (J.bounds e))
    (lifts : ∀ e e' i, (BL.evaluation e i).lift = (BL.evaluation e' i).lift) (e e' : Fin r) (i : ι) :
    (J.evaluation e i).lift = (J.evaluation e' i).lift :=
  ((reads e).lift i).trans ((lifts _ _ i).trans ((reads e').lift i).symm)

/-! ### The output's bounds in a reply -/

section Output

variable (H : RegularOperation A B) (rm : Room A H.domain) {Q : PacketRequest m n k b} {ι : Type}
  (Af : ControlledPacketTests F b Q ι) (S : PacketRequest m n k b)

/-- The family of the frame and the members in a reply: the list's family at their demand. -/
abbrev memberFamily : ControlledPacketTests F b (memberDemand H Q S) ι :=
  Af.withItems (memberRequest A (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H) S)

variable {Y' : Fin (s + 1) → FrameAtom C} {start : ∀ e i, PacketEvaluation (Y' e).core ((memberFamily H Af S).test i)}
  {Good : ∀ (R : PacketRequest m n k b) (T : PacketTest F n b R) (e : Fin (s + 1)), PacketEvaluation (Y' e).core T → Prop}
  (J : FrameEstimates (memberFamily H Af S) (s + 1) Y' start Good) (h₀ : (Y' 0).core = C)
  (hm : ∀ e, (Y' e.succ).core = A.core e)

/-- **The output's bounds at the frame estimates of a reply.** Frame estimates of the frame and the members at their
demand, with only cutoff sources and one lift, give the output an evaluation with differentiated bounds at the output's
demand with the uses of the source plans and with what they are made of (`OutputBoundsWith`), the members read at the frame's terminal marks (their terminal raws keep
their marks), given the zero-prefix window of the members, and the members' transition data. The members' logarithms agree with the frame's on the rooms, since they read one lift. -/
theorem exists_output_differentiatedBounds_of_frame
    (cutoffs : ∀ e (src : PacketSourceIndex (J.bounds e).toUniformPacketBounds), src.term.mechanism.joinIndex = none)
    (lifts : ∀ e e' i, (J.evaluation e i).lift = (J.evaluation e' i).lift)
    (marks : ∀ e, TerminalMarksFree (A.core e).toPacketAtlas)
    (backgrounds : ∀ e l, TerminalMarksFree ((A.core e).backgroundAtlas l))
    {Hw : RateThreshold m} (hHw : ∀ c ∈ Hw.comparisons, ∃ t ∈ Af.threshold.comparisons, c.1 = t.1)
    (Wz : ZeroPrefixWindow H (memberFamily H Af S) (markedMember J h₀ hm marks backgrounds) Hw
      (S.derivatives.sup List.length))
    (hWc : Wz.center = ordinaryLimitTuple B (fun j => (b j : ℂ))) (hWr : Wz.radius = admissionBall H)
    (hinputs : MemberTransitionInputs ((memberFamily H Af S).weaken (childDemand_refines H Q S) rfl)
      (fun i q => (markedMember J h₀ hm marks backgrounds q i).weaken (childDemand_refines H Q S)) H (outputTerms H rm)
      S.transitions) :
    ∃ (window : ι → RateThreshold m)
      (ready : ∀ i, ∀ᶠ u in atTop,
        (window i).Ready (((memberFamily H Af S).weaken (childDemand_refines H Q S) rfl).test i).path u)
      (covers : ∀ i sign α z,
        (((memberFamily H Af S).weaken (childDemand_refines H Q S) rfl).test i).InWindow (window i) z.re →
        (((memberFamily H Af S).weaken (childDemand_refines H Q S) rfl).test i).MainDemandAt (childDemand H Q S)
          sign α z →
        z ∈ outputDomain H (((memberFamily H Af S).weaken (childDemand_refines H Q S) rfl).test i)
          ((frameEvaluation J h₀ i).weaken (childDemand_refines H Q S))
          (fun e => (markedMember J h₀ hm marks backgrounds i e).weaken (childDemand_refines H Q S)) sign α),
      OutputBoundsWith H rm (childDemand_refines H Q S) rfl (memberFamily H Af S) (frameEvaluation J h₀)
        (markedMember J h₀ hm marks backgrounds) window ready covers
        (retagJoint (fun i => (frameEvaluation J h₀ i).terminalLift) marks backgrounds
          (analyticJointEstimates_of_frameEstimates J h₀ hm cutoffs)) :=
  exists_output_differentiatedBounds_of_window H rm (childDemand_refines H Q S) rfl rfl (childDemand_source_refines H Q S)
    (memberFamily H Af S) (frameEvaluation J h₀) (markedMember J h₀ hm marks backgrounds)
    (retagJoint (fun i => (frameEvaluation J h₀ i).terminalLift) marks backgrounds
      (analyticJointEstimates_of_frameEstimates J h₀ hm cutoffs)) (childDemand_words H Q S) (frame_lifts J h₀ hm lifts)
    (fun _ _ _ => rfl) (fun i e sign j u z hz => logarithm_jet_eq_of_lifts (frameEvaluation J h₀ i)
      (markedMember J h₀ hm marks backgrounds i e)
      (A.logarithm e) (fun sign j => frame_lifts J h₀ hm lifts i e sign j) u hz) le_rfl le_rfl hHw Wz hWc hWr
    (fun _ _ ht _ hz => childDemand_mainDemand H rm Q S _ ht hz) hinputs

end Output

end Hilbert16.CleanRoom.PositiveAnalytic

#print axioms Hilbert16.CleanRoom.PositiveAnalytic.memberDemand_listItems
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.childDemand_mainDemand
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.frame_lifts_of_reads
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.exists_output_differentiatedBounds_of_frame
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.logarithm_jet_eq_of_lifts
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.MemberReading.ofNoMembers
