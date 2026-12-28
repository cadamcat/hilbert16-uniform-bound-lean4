import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.TransitionWindowDomainsFinite
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.CompletedRawTaylorTree
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.DerivativeMember
import Hilbert16.CleanRoom.Calculus.MarkReads
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEvaluate
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListMembers
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawPolynomialSeed
import Hilbert16.CleanRoom.Tools.JointLawPolynomialSeededReply
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
import Hilbert16.IndependentDerivatives.DerivItemLists
import Hilbert16.IndependentDerivatives.Pending.DerivOutputFit
import Hilbert16.OrdinaryPacketPackages.Affine.Words
import Hilbert16.OrdinaryPacketPackages.Pending.FittedSourcePlan
import Hilbert16.RawPackets.Pending.FrameAtomFlagSeed
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
/-! # The analytic operation on positive members as a rule of a list

The output of a regular analytic operation on members of a list, on an admitted room whose free room is the frame's, is
an atom on the frame (`PositiveAnalytic.analyticAtom`). Its demands close under the children of their transitions as
those of any packet do, since its item lists are the lists of a source plan over the frame. The frame and every member
are asked one demand (`PositiveAnalytic.memberRequest`): the members' labels and uses which the output reads, and at
every transition of the output the transitions of its band at every member prefix of its prefix, at a raised budget.
The demand also asks the uses of the source plans of the transitions and every word up to the longest word. An ordinary
room which fits a later demand on the output fits the later demand on the frame and on every member, since the output
lists every domain which those read beyond its earlier demands. So the analytic operation is a rule of the
list which computes the output from the frame and the members (`PositiveAnalytic.analyticRule`), given its reply. The
seeds of the frame and the members are read from a seed of the output (`PositiveAnalytic.operandSeed`), so the reply is
its reply at those seeds (`PositiveAnalytic.analyticReply_of_seeds`). The law of a finite list passes to the list with
the output appended (`FiniteListLaw.appendAnalytic`), given the reply at the seeds, the marks and the germs of the output
and its pruning at zero prefixes (`PositiveAnalytic.AnalyticLeaves`).
Source: `03-separation.tex:91–112,132–205,1107–1115,1146–1162`;
`04-calculus.tex:34–77,95–158,223–241,245–313,407–432`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth Hilbert16.AnalyticOperations

variable {Tag : Type} {m n k s v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}

/-! ### Domains of terminal labels -/

/-- The coefficient domain of a terminal label is listed for its pair. -/
theorem mem_labelTerminalDomains (K : PacketCore Tag F n b) (sign : Bool) (α : PacketLabel m)
    (h : α.1 = Fin.last m) :
    (K.coefficient sign (α.terminalExponent h)).domain ∈ PacketRequest.labelTerminalDomains K (sign, α) := by
  unfold PacketRequest.labelTerminalDomains
  split_ifs with h'
  · exact List.mem_singleton_self _
  · exact absurd h h'

/-- The coefficient domain of a terminal child below the budget of a transition is in its window. -/
theorem mem_transitionWindowDomains (K : PacketCore Tag F n b) (t : TransitionRequest m) {sign : Bool}
    {α : PacketLabel m} (h : α.1 = Fin.last m) {a : ℝ} (ha : a < max 0 t.budget + 1)
    (hcase : (t.sign = sign ∧ a ∈ K.tree.children sign t.band t.prefixValues ∧
        α = PacketLabel.child t.band t.prefixValues a) ∨
      ∃ j l : Fin m, a ∈ (K.backgroundAtlas l).tree.children sign j 0 ∧ α = PacketLabel.child j 0 a) :
    (K.coefficient sign (α.terminalExponent h)).domain ∈ PacketRequest.transitionWindowDomains K t := by
  unfold PacketRequest.transitionWindowDomains
  rw [dif_pos (PacketRequest.transitionWindowDomains_finite K t)]
  exact Finset.mem_toList.mpr
    ((Set.Finite.mem_toFinset (PacketRequest.transitionWindowDomains_finite K t)).mpr ⟨sign, α, h, a, ha, hcase, rfl⟩)

/-! ### The demand on the frame and the members -/

/-- The words up to a length are closed under subwords. -/
theorem wordsUpTo_sublistClosed (N : ℕ) : SublistClosed (OrdinaryPacketPackages.wordsUpTo (n := n) (k := k) N) :=
  fun _ hw _ hv => OrdinaryPacketPackages.mem_wordsUpTo.mpr (hv.length_le.trans (OrdinaryPacketPackages.mem_wordsUpTo.mp hw))

theorem derivatives_subset_wordsUpTo (R : PacketRequest m n k b) :
    R.derivatives ⊆ OrdinaryPacketPackages.wordsUpTo (R.derivatives.sup List.length) :=
  fun _ hw => OrdinaryPacketPackages.mem_wordsUpTo.mpr (Finset.le_sup (f := List.length) hw)

open Classical in
/-- The trial reads the parent and its children, and the background
children at the same sign and band when the transition is at zero.
Source: `03-separation.tex:132–147`, `04-calculus.tex:141–158,280–304`. -/
def analyticTransitionUses (C : PacketCore Tag F n b) (tree : PacketTree m n b)
    (t : TransitionRequest m) : List (PacketDomainUse m) :=
  ⟨t.sign, ⟨t.band.castSucc, t.prefixValues⟩, none, t.band, .band⟩ ::
    (((sourcePrefixTruncation tree t.sign t.band t.prefixValues t.budget).terms.toList.map fun a =>
      ⟨t.sign, PacketLabel.child t.band t.prefixValues a, none, t.band, .fringe⟩) ++
      ((List.finRange m).flatMap fun l => [true, false].flatMap fun sign =>
        (List.finRange m).flatMap fun j =>
          if t.Matches sign j 0 then
            (sourcePrefixTruncation (C.backgroundAtlas l).tree sign j 0 t.budget).terms.toList.map fun a =>
              ⟨sign, PacketLabel.child j 0 a, some l, j, .fringe⟩
          else []))

theorem analyticTransitionUses_subset {tree : PacketTree m n b} {t : TransitionRequest m}
    {u : PacketDomainUse m} (used : u ∈ analyticTransitionUses C tree t) :
    u ∈ IndependentDerivatives.derivSourceUses C tree t := by
  classical
  rcases List.mem_cons.mp used with rfl | child
  · exact List.mem_cons_self
  refine List.mem_cons_of_mem _ ?_
  rcases List.mem_append.mp child with main | background
  · exact List.mem_append_left _ main
  obtain ⟨l, hl, other⟩ := List.mem_flatMap.mp background
  obtain ⟨sign, hs, other⟩ := List.mem_flatMap.mp other
  obtain ⟨j, hj, term⟩ := List.mem_flatMap.mp other
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, hl, List.mem_flatMap.mpr
    ⟨sign, hs, List.mem_flatMap.mpr ⟨j, hj, ?_⟩⟩⟩)
  split_ifs at term
  · exact term
  · exact (List.not_mem_nil term).elim

/-- A demand on the output with the uses which the source plan of each of its transitions generates on a tree: the
parent, the children below the budget and the background children at the zero prefix.
Source: `03-separation.tex:91–98,132–147`; `04-calculus.tex:101–109,141–158`. -/
def childUses (C : PacketCore Tag F n b) (tree : PacketTree m n b) (R : PacketRequest m n k b) : PacketRequest m n k b :=
  { R with domainUses := R.domainUses ++ R.transitions.flatMap (analyticTransitionUses C tree) }

theorem refines_childUses (C : PacketCore Tag F n b) (tree : PacketTree m n b) (R : PacketRequest m n k b) :
    R.Refines (childUses C tree R) :=
  ⟨subset_rfl, subset_rfl, subset_rfl, fun _ h => List.mem_append_left _ h, le_rfl, fun _ => le_rfl, fun _ h => h,
    subset_rfl, le_rfl, le_rfl, le_rfl, subset_rfl, subset_rfl, fun _ h => h⟩

/-- The demand of the output on the frame and on every member: the members' labels and uses which it reads with the
uses of the source plans of its transitions, the members' own children at the transitions which these read, its
transitions together with the transitions which they read, and every word up to the length of its longest word.
Source: `04-calculus.tex:95–127,141–158,245–313`. -/
def memberRequest (A : PacketTuple C s) (tree : PacketTree m n b) (R : PacketRequest m n k b) :
    PacketRequest m n k b :=
  { sourceRequest A (childUses C tree R) with
    domainUses := (sourceRequest A (childUses C tree R)).domainUses ++ R.transitions.flatMap (memberChildUses A)
    transitions := R.transitions ++ R.transitions.flatMap (memberTransitions A)
    derivatives := OrdinaryPacketPackages.wordsUpTo (R.derivatives.sup List.length)
    derivatives_sublist := wordsUpTo_sublistClosed _ }

theorem sourceRequest_refines_member (A : PacketTuple C s) (tree : PacketTree m n b) (R : PacketRequest m n k b) :
    (sourceRequest A (childUses C tree R)).Refines (memberRequest A tree R) :=
  ⟨subset_rfl, subset_rfl, derivatives_subset_wordsUpTo R, fun _ h => List.mem_append_left _ h, le_rfl, fun _ => le_rfl,
    fun _ h => List.mem_append_left _ h, subset_rfl, le_rfl, le_rfl, le_rfl, subset_rfl, subset_rfl, fun _ h => h⟩

theorem refines_memberRequest (A : PacketTuple C s) (tree : PacketTree m n b) (R : PacketRequest m n k b) :
    R.Refines (memberRequest A tree R) :=
  ((refines_childUses C tree R).trans (sourceRequest_refines A _)).trans (sourceRequest_refines_member A tree R)

theorem memberRequest_pays (A : PacketTuple C s) (tree : PacketTree m n b) (R : PacketRequest m n k b) :
    PaysFiniteRequest R (memberRequest A tree R) :=
  ⟨refines_memberRequest A tree R, fun _ h => h, le_rfl, le_rfl⟩

theorem memberRequest_items (A : PacketTuple C s) (tree : PacketTree m n b) {R R' : PacketRequest m n k b}
    (h : R.SameItems R') : (memberRequest A tree R).SameItems (memberRequest A tree R') := by
  cases R
  cases R'
  obtain ⟨labels, joins, uses, transitions, normalizations, room, named⟩ := h
  dsimp only at labels joins uses transitions normalizations room named
  subst labels joins uses transitions normalizations room named
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem memberRequest_listItems (A : PacketTuple C s) (tree : PacketTree m n b) {R R' : PacketRequest m n k b}
    (h : R.SameListItems R') : (memberRequest A tree R).SameListItems (memberRequest A tree R') := by
  cases R
  cases R'
  obtain ⟨labels, joins, uses, transitions, normalizations, named⟩ := h
  dsimp only at labels joins uses transitions normalizations named
  subst labels joins uses transitions normalizations named
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem memberRequest_words (A : PacketTuple C s) (tree : PacketTree m n b) {R R' : PacketRequest m n k b}
    (words : R'.derivatives = R.derivatives) :
    (memberRequest A tree R').derivatives = (memberRequest A tree R).derivatives := by
  show OrdinaryPacketPackages.wordsUpTo (R'.derivatives.sup List.length) =
    OrdinaryPacketPackages.wordsUpTo (R.derivatives.sup List.length)
  rw [words]

theorem memberRequest_before (A : PacketTuple C s) (tree : PacketTree m n b) {R R' : PacketRequest m n k b}
    (h : R.SameBeforeCeiling R') : (memberRequest A tree R).SameBeforeCeiling (memberRequest A tree R') := by
  cases R
  cases R'
  obtain ⟨labels, joins, uses, words, transitions, normalizations, jet, taylor, buffers, safe, collar, room, named⟩ := h
  dsimp only at labels joins uses words transitions normalizations jet taylor buffers safe collar room named
  subst labels joins uses words transitions normalizations jet taylor buffers safe collar room named
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Every transition of the demand comes from a transition of the output at its band. -/
theorem memberRequest_transitions (A : PacketTuple C s) (tree : PacketTree m n b) (L R : PacketRequest m n k b) :
    TransitionOrigins L.transitions R.transitions (memberRequest A tree L).transitions
      (memberRequest A tree R).transitions := by
  intro t ht
  rcases List.mem_append.mp ht with ht | ht
  · exact ⟨t, ht, rfl, fun hR => List.mem_append_left _ hR⟩
  · obtain ⟨u, hu, htu⟩ := List.mem_flatMap.mp ht
    obtain ⟨ν, -, rfl⟩ := List.mem_map.mp htu
    exact ⟨u, hu, rfl, fun hR => List.mem_append_right _ (List.mem_flatMap.mpr ⟨u, hR, htu⟩)⟩

/-! ### New items of the demand come from new items of the output -/

theorem mem_sourceUses_of {X : List (PacketDomainUse m)} {u : PacketDomainUse m}
    (h : u ∈ X ++ sourceDomainUses A X) : ∃ u₀ ∈ X, u ∈ u₀ :: sourceDomainUses A [u₀] := by
  rcases List.mem_append.mp h with h | h
  · exact ⟨u, h, List.mem_cons_self⟩
  · obtain ⟨u₀, h₀, hu⟩ := List.mem_flatMap.mp h
    exact ⟨u₀, h₀, List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨u₀, List.mem_singleton_self _, hu⟩)⟩

theorem mem_sourceUses {X : List (PacketDomainUse m)} {u u₀ : PacketDomainUse m} (h₀ : u₀ ∈ X)
    (h : u ∈ u₀ :: sourceDomainUses A [u₀]) : u ∈ X ++ sourceDomainUses A X := by
  rcases List.mem_cons.mp h with rfl | h
  · exact List.mem_append_left _ h₀
  · obtain ⟨u₁, h₁, hu⟩ := List.mem_flatMap.mp h
    rw [List.mem_singleton] at h₁
    subst h₁
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, h₀, hu⟩)

section New

variable {tree : PacketTree m n b} {R S W : PacketRequest m n k b} (paid : (memberRequest A tree R).Refines W)
include paid

theorem memberRequest_newLabel {x : Bool × PacketLabel m} (hx : x ∈ (memberRequest A tree S).labels)
    (hnx : x ∉ W.labels) : ∃ a ∈ S.labels, a ∉ R.labels ∧ x ∈ sourcePairs A a := by
  classical
  have old : ∀ y ∈ R.labels ∪ sourceLabels A R, y ∈ W.labels := fun y hy => paid.1 hy
  change x ∈ S.labels ∪ sourceLabels A S at hx
  rcases Finset.mem_union.mp hx with hx | hx
  · exact ⟨x, hx, fun hR => hnx (old x (Finset.mem_union_left _ hR)), List.mem_cons_self⟩
  · unfold sourceLabels at hx
    obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hxa
    refine ⟨a, ha, fun hR => hnx (old _ (Finset.mem_union_right _ ?_)), ?_⟩
    · unfold sourceLabels
      exact Finset.mem_biUnion.mpr ⟨a, hR, Finset.mem_image.mpr ⟨β, hβ, rfl⟩⟩
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨β, Finset.mem_toList.mpr hβ, rfl⟩)

/-- A new use of the demand is read from a new use of the output, from a use of the source plan of a new transition, or
is a member's child at a transition which a new transition reads. -/
theorem memberRequest_newUse {u : PacketDomainUse m} (hu : u ∈ (memberRequest A tree S).domainUses)
    (hnu : u ∉ W.domainUses) :
    (∃ u₀ ∈ S.domainUses, u₀ ∉ R.domainUses ∧ u ∈ u₀ :: sourceDomainUses A [u₀]) ∨
      (∃ t ∈ S.transitions, t ∉ R.transitions ∧ ∃ u₀ ∈ IndependentDerivatives.derivSourceUses C tree t,
        u ∈ u₀ :: sourceDomainUses A [u₀]) ∨
      ∃ t ∈ S.transitions, t ∉ R.transitions ∧ u ∈ memberChildUses A t := by
  have old : ∀ w ∈ ((childUses C tree R).domainUses ++ sourceDomainUses A (childUses C tree R).domainUses) ++
      R.transitions.flatMap (memberChildUses A), w ∈ W.domainUses := fun w hw => paid.2.2.2.1 w hw
  change u ∈ ((childUses C tree S).domainUses ++ sourceDomainUses A (childUses C tree S).domainUses) ++
    S.transitions.flatMap (memberChildUses A) at hu
  rcases List.mem_append.mp hu with hu | hu
  · obtain ⟨u₀, h₀, hu₀⟩ := mem_sourceUses_of (A := A) hu
    have fresh : u₀ ∉ (childUses C tree R).domainUses := fun hR =>
      hnu (old u (List.mem_append_left _ (mem_sourceUses hR hu₀)))
    rcases List.mem_append.mp h₀ with h₀ | h₀
    · exact Or.inl ⟨u₀, h₀, fun hR => fresh (List.mem_append_left _ hR), hu₀⟩
    · obtain ⟨t, ht, ht₀⟩ := List.mem_flatMap.mp h₀
      exact Or.inr (Or.inl ⟨t, ht, fun hR => fresh (List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, hR, ht₀⟩)),
        u₀, analyticTransitionUses_subset ht₀, hu₀⟩)
  · obtain ⟨t, ht, hut⟩ := List.mem_flatMap.mp hu
    exact Or.inr (Or.inr ⟨t, ht, fun hR => hnu (old u (List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, hR, hut⟩))),
      hut⟩)

theorem memberRequest_newTransition {t : TransitionRequest m} (ht : t ∈ (memberRequest A tree S).transitions)
    (hnt : t ∉ W.transitions) : ∃ u ∈ S.transitions, u ∉ R.transitions ∧ (t = u ∨ t ∈ memberTransitions A u) := by
  have old : ∀ w ∈ (memberRequest A tree R).transitions, w ∈ W.transitions := fun w hw => paid.2.2.2.2.2.2.1 w hw
  rcases List.mem_append.mp ht with ht | ht
  · exact ⟨t, ht, fun hR => hnt (old t (List.mem_append_left _ hR)), Or.inl rfl⟩
  · obtain ⟨u, hu, htu⟩ := List.mem_flatMap.mp ht
    exact ⟨u, hu, fun hR => hnt (old t (List.mem_append_right _ (List.mem_flatMap.mpr ⟨u, hR, htu⟩))), Or.inr htu⟩

end New

/-! ### The output lists what the frame and the members read -/

section Read

variable (H : RegularOperation A B) (rm : Room A H.domain) {K : PacketCore Tag F n b}
  (hK : K = C ∨ ∃ e, K = A.core e)
include hK

theorem labelDomains_read {x y : Bool × PacketLabel m} (hy : y ∈ sourcePairs A x) {U : Set (ComplexSpace n)}
    (hU : U ∈ (ItemDomainLists.empty : ItemDomainLists m n b).baseLabel K y) : U ∈ (core H rm).labelDomains x := by
  have h : U ∈ readLabelDomains A x := by
    refine List.mem_flatMap.mpr ⟨y, hy, ?_⟩
    rcases hK with rfl | ⟨e, rfl⟩
    · exact List.mem_append_left _ hU
    · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, List.mem_finRange e, hU⟩)
  show U ∈ IndependentDerivatives.derivLabelLists C (readLists A) x
  exact List.mem_append_left _ (List.mem_append_right _ h)

theorem readUseDomains_of_base {u w : PacketDomainUse m} (hw : w ∈ u :: sourceDomainUses A [u])
    {U : Set (ComplexSpace n)} (hU : U ∈ (ItemDomainLists.empty : ItemDomainLists m n b).baseUse K w) :
    U ∈ readUseDomains A u := by
  refine List.mem_flatMap.mpr ⟨w, hw, ?_⟩
  rcases hK with rfl | ⟨e, rfl⟩
  · exact List.mem_append_left _ hU
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, List.mem_finRange e, hU⟩)

theorem useDomains_read {u w : PacketDomainUse m} (hw : w ∈ u :: sourceDomainUses A [u]) {U : Set (ComplexSpace n)}
    (hU : U ∈ (ItemDomainLists.empty : ItemDomainLists m n b).baseUse K w) : U ∈ (core H rm).useDomains u := by
  show U ∈ IndependentDerivatives.derivUseLists C (readLists A) u
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (readUseDomains_of_base hK hw hU)))

/-- A use of the source plan of a transition of the output is read through the lists of the transition. -/
theorem sourceUse_transitionDomains_read {t : TransitionRequest m} {u w : PacketDomainUse m}
    (hu : u ∈ IndependentDerivatives.derivSourceUses C (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H) t)
    (hw : w ∈ u :: sourceDomainUses A [u]) {U : Set (ComplexSpace n)}
    (hU : U ∈ (ItemDomainLists.empty : ItemDomainLists m n b).baseUse K w) : U ∈ (core H rm).transitionDomains t := by
  have h : U ∈ IndependentDerivatives.derivUseLists C (readLists A) u :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (readUseDomains_of_base hK hw hU)))
  show U ∈ IndependentDerivatives.derivTransitionLists C (readLists A) (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H) t
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨u, hu, h⟩)

theorem transitionDomains_read {t t' : TransitionRequest m} (ht' : t' = t ∨ t' ∈ memberTransitions A t)
    {U : Set (ComplexSpace n)} (hU : U ∈ (ItemDomainLists.empty : ItemDomainLists m n b).baseTransition K t') :
    U ∈ (core H rm).transitionDomains t := by
  have h : U ∈ readAtTransition A t' := by
    rcases hK with rfl | ⟨e, rfl⟩
    · exact List.mem_append_left _ hU
    · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, List.mem_finRange e, hU⟩)
  have h' : U ∈ readTransitionDomains A t := by
    rcases ht' with rfl | ht'
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨t', ht', h⟩))
  show U ∈ IndependentDerivatives.derivTransitionLists C (readLists A) (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H) t
  exact List.mem_append_left _ (List.mem_append_right _ h')

/-- A member's child at a transition which a transition of the output reads is read through the lists of the
transition. -/
theorem memberChildUse_transitionDomains_read {t : TransitionRequest m} {u : PacketDomainUse m}
    (hu : u ∈ memberChildUses A t) {U : Set (ComplexSpace n)}
    (hU : U ∈ (ItemDomainLists.empty : ItemDomainLists m n b).baseUse K u) : U ∈ (core H rm).transitionDomains t := by
  have h : U ∈ readUseDomains A u := readUseDomains_of_base hK List.mem_cons_self hU
  have h' : U ∈ readTransitionDomains A t :=
    List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨u, hu, h⟩))
  show U ∈ IndependentDerivatives.derivTransitionLists C (readLists A) (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H) t
  exact List.mem_append_left _ (List.mem_append_right _ h')

/-- **The room of the frame and of the members.** An ordinary room which fits a later demand on the output, over an
earlier one whose demand on the frame or a member is paid, fits the later demand on the frame and on every member.
Source: `03-separation.tex:91–112,1146–1162`; `04-calculus.tex:46–77,95–127,245–313`. -/
theorem memberRequest_fits {R S W : PacketRequest m n k b} {room : OrdinaryRoom n b}
    (paid : (memberRequest A (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H) R).Refines W)
    (fit : OrdinaryRoomFits (core H rm) (R.withRoom room) S) :
    OrdinaryRoomFits K (W.withRoom room) (memberRequest A (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H) S) := by
  refine ⟨fun sign α hα hnew => ?_, fun U hU hnU => ?_, fun U hnew => ?_⟩
  · rcases hnew with ⟨hin, hnot⟩ | ⟨u, hu, hnu, hs, hl⟩ | ⟨t, ht, hnt, a, ha, hcase⟩
    · obtain ⟨x, hx, hnx, hy⟩ := memberRequest_newLabel paid hin hnot
      exact fit.2.2 _ (Or.inr (Or.inl ⟨x, hx, hnx, labelDomains_read H rm hK hy
        (List.mem_append_left _ (List.mem_append_left _ (mem_labelTerminalDomains K sign α hα)))⟩))
    · subst hs hl
      have hU : (K.coefficient u.sign (u.label.terminalExponent hα)).domain ∈
          (ItemDomainLists.empty : ItemDomainLists m n b).baseUse K u :=
        List.mem_append_left _ (List.mem_append_left _ (mem_labelTerminalDomains K u.sign u.label hα))
      rcases memberRequest_newUse paid hu hnu with ⟨u₀, hu₀, hnu₀, hw⟩ | ⟨t, ht, hnt, u₀, hgen, hw⟩ |
          ⟨t, ht, hnt, hcu⟩
      · exact fit.2.2 _ (Or.inr (Or.inr ⟨u₀, hu₀, hnu₀, useDomains_read H rm hK hw hU⟩))
      · exact fit.2.2 _ (Or.inl ⟨t, ht, hnt, sourceUse_transitionDomains_read H rm hK hgen hw hU⟩)
      · exact fit.2.2 _ (Or.inl ⟨t, ht, hnt, memberChildUse_transitionDomains_read H rm hK hcu hU⟩)
    · obtain ⟨u, hu, hnu, htu⟩ := memberRequest_newTransition paid ht hnt
      exact fit.2.2 _ (Or.inl ⟨u, hu, hnu, transitionDomains_read H rm hK htu
        (List.mem_append_left _ (List.mem_append_left _ (mem_transitionWindowDomains K t hα ha hcase)))⟩)
  · exact fit.2.1 U hU fun hR => hnU (paid.2.2.2.2.2.2.2.2.2.2.2.2.2 U hR)
  · rcases hnew with ⟨t, ht, hnt, hU⟩ | ⟨x, hx, hnx, hU⟩ | ⟨u, hu, hnu, hU⟩
    · obtain ⟨u, hu, hnu, htu⟩ := memberRequest_newTransition paid ht hnt
      exact fit.2.2 _ (Or.inl ⟨u, hu, hnu, transitionDomains_read H rm hK htu
        (List.mem_append_left _ (List.mem_append_right _ hU))⟩)
    · obtain ⟨a, ha, hna, hy⟩ := memberRequest_newLabel paid hx hnx
      exact fit.2.2 _ (Or.inr (Or.inl ⟨a, ha, hna, labelDomains_read H rm hK hy
        (List.mem_append_left _ (List.mem_append_right _ hU))⟩))
    · have hU' : U ∈ (ItemDomainLists.empty : ItemDomainLists m n b).baseUse K u :=
        List.mem_append_left _ (List.mem_append_right _ hU)
      rcases memberRequest_newUse paid hu hnu with ⟨u₀, hu₀, hnu₀, hw⟩ | ⟨t, ht, hnt, u₀, hgen, hw⟩ |
          ⟨t, ht, hnt, hcu⟩
      · exact fit.2.2 _ (Or.inr (Or.inr ⟨u₀, hu₀, hnu₀, useDomains_read H rm hK hw hU'⟩))
      · exact fit.2.2 _ (Or.inl ⟨t, ht, hnt, sourceUse_transitionDomains_read H rm hK hgen hw hU'⟩)
      · exact fit.2.2 _ (Or.inl ⟨t, ht, hnt, memberChildUse_transitionDomains_read H rm hK hcu hU'⟩)

end Read

/-! ### The output as an atom and the closure of its demands -/

variable (H : RegularOperation A B) (rm : Room A H.domain)

/-- The output as an atom on the frame, when its free room is the frame's. -/
def analyticAtom (free : rm.free = C.freeDomain) : FrameAtom C :=
  ⟨core H rm, rfl, rfl, rfl, rfl, free⟩

/-- The generated uses of the output read domains which its later demands already list.
Source: `03-separation.tex:91–112,1146–1162`; `04-calculus.tex:46–77,101–158`. -/
theorem analyticNext_fits {R S : PacketRequest m n k b} {room : OrdinaryRoom n b}
    (closed : ClosedDemands (core H rm) R) (fit : OrdinaryRoomFits (core H rm) (R.withRoom room) S) :
    OrdinaryRoomFits (core H rm) (R.withRoom room) (sourceNext (core H rm) S) :=
  IndependentDerivatives.sourcePlan_outputRoomFits C (core H rm) (readLists A) rfl (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (R.withRoom room) S _ closed.labels closed.uses fit rfl rfl rfl fun U hU fresh => fit.2.1 U hU fresh

/-- The closure of the demands on the output: the children of their transitions and the parents.
Source: `03-separation.tex:91–98,132–147,1146–1162`; `04-calculus.tex:46–77,101–158`. -/
def analyticClosure : DemandClosure (core H rm) where
  next := sourceNext (core H rm)
  Closed := ClosedDemands (core H rm)
  next_pays R := by
    obtain ⟨c, d⟩ := refines_iff.mp (OrdinaryPacketPackages.fittedSourcePlan (core H rm) R 1 one_pos).refines
    exact ⟨refines_iff.mpr ⟨⟨c.joins, c.side, c.angle, c.jet, c.taylor, c.backstep, subset_rfl, subset_rfl⟩,
      ⟨d.labels, d.words, d.uses, d.transitions, d.normalizations, d.named⟩⟩, fun _ h => h, le_rfl, le_rfl⟩
  next_transitions _ := rfl
  next_normalizations _ := rfl
  next_ordinary _ := rfl
  next_joins _ := rfl
  next_ceilings _ := rfl
  next_keeps _ := ⟨Finset.Subset.rfl, le_rfl, le_rfl⟩
  next_words h := h
  next_items {R R'} h := by
    cases R
    cases R'
    obtain ⟨labels, joins, uses, transitions, normalizations, room, named⟩ := h
    dsimp only at labels joins uses transitions normalizations room named
    subst labels joins uses transitions normalizations room named
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  next_listItems {R R'} h := by
    cases R
    cases R'
    obtain ⟨labels, joins, uses, transitions, normalizations, named⟩ := h
    dsimp only at labels joins uses transitions normalizations named
    subst labels joins uses transitions normalizations named
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  next_before {R R'} h := by
    cases R
    cases R'
    obtain ⟨labels, joins, uses, words, transitions, normalizations, jet, taylor, buffers, safe, collar, room, named⟩ := h
    dsimp only at labels joins uses words transitions normalizations jet taylor buffers safe collar room named
    subst labels joins uses words transitions normalizations jet taylor buffers safe collar room named
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  next_closed R room := closedDemands_plan (core H rm) R room
  children closed := closed.children
  next_fits closed fit := analyticNext_fits H rm closed fit

/-! ### The rule -/

variable {Y : Fin v → FrameAtom C} (c₀ : Fin v) (input : Fin s → Fin v)

/-- The side weight and the angular ceilings needed by the analytic reply. The ceiling at a retained join depends
only on the transitions at its band, which subsequent demands keep. -/
structure AnalyticContourLimits (m n k : ℕ) (b : Space n) where
  side : PacketRequest m n k b → ℝ
  ceil : PacketRequest m n k b → Fin m → ℝ
  side_positive : ∀ S, 0 < side S
  ceil_positive : ∀ S j, 0 < ceil S j
  side_shape : ∀ S S', S.SameGrowthShape S' → side S = side S'
  ceil_shape : ∀ S S', S.SameGrowthShape S' → ceil S = ceil S'
  ceil_band : ∀ S S' j, (∀ t : TransitionRequest m, t.band = j → (t ∈ S.transitions ↔ t ∈ S'.transitions)) →
    ceil S j = ceil S' j

instance : Inhabited (AnalyticContourLimits m n k b) where
  default := ⟨fun _ => 1, fun _ _ => 1, fun _ => zero_lt_one, fun _ _ => zero_lt_one,
    fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- The reply at given operand seeds and with the ordinary room fitted to the terminal coefficients of the operands.
It reads the cutoff seeds and canonical transition terms of the operands, and returns estimates of the output with
its seed's lifts and cutoffs, the canonical truncations, and the background truncations of the frame.
Source: `03-separation.tex:91–112,132–205`; `04-calculus.tex:46–77,95–158,245–313,407–432`. -/
def AnalyticReplyAt (need : PacketRequest m n k b → PacketRequest m n k b) (Y : Fin v → FrameAtom C) (G : Fin v → PacketRequest m n k b → ℝ)
    (Z : FrameAtom C) (g : PacketRequest m n k b → ℝ) {u : ℕ} {W : ListRequest m n k u b} {ι : Type}
    (Af : ControlledPacketTests F b W.controls ι) (S : PacketRequest m n k b)
    (E : ∀ i, PacketFlagEvaluation Z.core ((Af.withItems S).test i))
    (src : ∀ (o : Option (Fin s)) i, PacketFlagEvaluation (Y (o.elim c₀ input)).core ((Af.withItems S).test i)) :
    Prop :=
  ∀ (L : Fin u → FrameAtom C) (BL : OwnEstimates W Af L) (place : Option (Fin s) → Fin u)
    (same : ∀ o, L (place o) = Y (o.elim c₀ input)), CommonFar Af Af.threshold →
    (∀ e e' i, (BL.evaluation e i).lift = (BL.evaluation e' i).lift) →
    (∀ i, (BL.evaluation (place none) i).lift = (E i).lift) →
    ∀ G' : Fin u → PacketRequest m n k b → ℝ, (∀ e Q, Q.Refines (W.member e) →
      PacketLabelGrowth (Af.withItems (W.items e)) (BL.evaluation e) Q (G' e Q)) →
    (∀ o, G' (place o) = G (o.elim c₀ input)) →
    (∀ o : Option (Fin s), (need S).Refines (W.member (place o))) →
    (∀ o i, CutoffSeedAgreement
      (FramePolynomial.evaluationCastCore (congrArg FrameAtom.core (same o)) (BL.evaluation (place o) i))
      (src o i)) →
    (∀ o t ht, ((BL.bounds (place o)).transition t ht).truncation.terms =
      (sourcePrefixTruncation (L (place o)).core.tree t.sign t.band t.prefixValues t.budget).terms) →
    (∀ e sign (α : PacketLabel m) (h : α.1 = Fin.last m),
      PacketRequest.NewLabel (L e).core (PacketRequest.empty W.controls.ordinary)
        { W.member e with ordinaryDomainRequirements := [] } sign α →
      closure W.controls.ordinary.larger ⊆ ((L e).core.coefficient sign (α.terminalExponent h)).domain) →
    ∃ (cut : RateThreshold m) (M : ListMember BL cut Z S g),
      (∀ r : ℝ, 0 < r → r ≤ 1 → (∀ o, r ≤ (BL.bounds (place o)).sourcePrecision) →
        r / 2 ≤ M.bounds.sourcePrecision) ∧
      CommonFar Af cut ∧
      (∀ d ∈ cut.comparisons, ∃ t ∈ Af.threshold.comparisons, d.1 = t.1) ∧
      (∀ i, (M.evaluation i).lift = (E i).lift) ∧ (∀ i, CutoffSeedAgreement (M.evaluation i) (E i)) ∧
      (∀ t ht, (M.bounds.transition t ht).truncation =
        sourcePrefixTruncation Z.core.tree t.sign t.band t.prefixValues t.budget) ∧
      ∀ l sign j t ht ht' matchAt, (M.bounds.background_transition l sign j t ht matchAt).truncation =
        moveCut (sameAtlas (L (place none)) Z)
          ((BL.bounds (place none)).background_transition l sign j t ht' matchAt).truncation

/-- The reply of the output to one finite demand: operand seeds with the lifts of a seed of the output, at which it
replies (`AnalyticReplyAt`). It is the reply of `analyticRule`.
Source: `03-separation.tex:91–112,132–205`; `04-calculus.tex:46–77,95–158,245–313,407–432`. -/
def AnalyticReply (V : ServedChart C) (limits : AnalyticContourLimits m n k b)
    (need : PacketRequest m n k b → PacketRequest m n k b) (Y : Fin v → FrameAtom C)
    (G : Fin v → PacketRequest m n k b → ℝ) (Z : FrameAtom C) (g : PacketRequest m n k b → ℝ) : Prop :=
  ∀ {u : ℕ} {W : ListRequest m n k u b} {ι : Type} (Af : ControlledPacketTests F b W.controls ι),
    Af.InAngularRooms → V.carrier.Carries Af →
    ∀ (S : PacketRequest m n k b), limits.side S ≤ W.controls.minimumSideWeight →
      (∀ t ∈ S.transitions, W.controls.maximumJoinEpsilon t.band ≤ limits.ceil S t.band) →
      ∀ (E : ∀ i, PacketFlagEvaluation Z.core ((Af.withItems S).test i)),
    ∃ src : ∀ (o : Option (Fin s)) i, PacketFlagEvaluation (Y (o.elim c₀ input)).core ((Af.withItems S).test i),
      (∀ o i, (src o i).lift = (E i).lift) ∧ AnalyticReplyAt c₀ input need Y G Z g Af S E src

/-! ### The seeds of the frame and the members -/

section Seeds

variable {Q : PacketRequest m n k b} {T : PacketTest F n b Q}

/-- The seed of the frame read from a seed of the output: the frame data of the output are the frame's, and the cutoffs
of the frame are among those of the output. Source: `04-calculus.tex:90–109,291–313`. -/
def frameSeed (E : PacketFlagEvaluation (core H rm) T) : PacketFlagEvaluation C T where
  lift := E.lift
  root_lifts := E.root_lifts
  background := E.background
  logarithm := E.logarithm
  background_lift := E.background_lift
  logarithm_lift := E.logarithm_lift
  background_identity := E.background_identity
  logarithm_identity := E.logarithm_identity
  cutoffDomain c := E.cutoffDomain (Sum.inl c)
  cutoff c := E.cutoff (Sum.inl c)

/-- A seed of a member read from a seed of the output, with the lifts of the output and the member's cutoffs among
those of the output. Source: `04-calculus.tex:90–109,291–313`. -/
theorem memberSeed_exists (e : Fin s) (E : PacketFlagEvaluation (core H rm) T) :
    ∃ src : PacketFlagEvaluation (A.core e) T, src.lift = E.lift ∧
      ∀ c, src.cutoffDomain c = E.cutoffDomain (Sum.inr ⟨e, c⟩) ∧
        ∀ word z, (src.cutoff c).jet word z = (E.cutoff (Sum.inr ⟨e, c⟩)).jet word z := by
  obtain ⟨src, bands⟩ := Hilbert16.RawPackets.frameAtom_flagSeed_exists
    ⟨A.core e, A.backgroundAtlas e, A.background e, A.logarithm e, A.lift e, A.free_domain e⟩ T (frameSeed H rm E)
  exact ⟨{ src with
    cutoffDomain := fun c => E.cutoffDomain (Sum.inr ⟨e, c⟩)
    cutoff := fun c => E.cutoff (Sum.inr ⟨e, c⟩) }, bands, fun _ => ⟨rfl, fun _ _ => rfl⟩⟩

/-- The seed of a member read from a seed of the output. -/
def memberSeed (e : Fin s) (E : PacketFlagEvaluation (core H rm) T) : PacketFlagEvaluation (A.core e) T :=
  Classical.choose (memberSeed_exists H rm e E)

theorem memberSeed_spec (e : Fin s) (E : PacketFlagEvaluation (core H rm) T) :
    (memberSeed H rm e E).lift = E.lift ∧
      ∀ c, (memberSeed H rm e E).cutoffDomain c = E.cutoffDomain (Sum.inr ⟨e, c⟩) ∧
        ∀ word z, ((memberSeed H rm e E).cutoff c).jet word z = (E.cutoff (Sum.inr ⟨e, c⟩)).jet word z :=
  Classical.choose_spec (memberSeed_exists H rm e E)

theorem flagCastCore_lift {K K' : PacketCore Tag F n b} (h : K = K') (E' : PacketFlagEvaluation K T) :
    (flagCastCore h E').lift = E'.lift := by
  cases h
  rfl

/-- The seeds of the operands of the rule: those of the frame and of the members read from a seed of the output. -/
def operandSeed (isContext : (Y c₀).core = C) (isInput : ∀ e, (Y (input e)).core = A.core e)
    (E : PacketFlagEvaluation (core H rm) T) : ∀ o : Option (Fin s), PacketFlagEvaluation (Y (o.elim c₀ input)).core T
  | none => flagCastCore isContext.symm (frameSeed H rm E)
  | some e => flagCastCore (isInput e).symm (memberSeed H rm e E)

theorem operandSeed_lift (isContext : (Y c₀).core = C) (isInput : ∀ e, (Y (input e)).core = A.core e)
    (E : PacketFlagEvaluation (core H rm) T) (o : Option (Fin s)) :
    (operandSeed H rm c₀ input isContext isInput E o).lift = E.lift := by
  cases o with
  | none => exact flagCastCore_lift _ _
  | some e => exact (flagCastCore_lift _ _).trans (memberSeed_spec H rm e E).1

end Seeds

/-- The analytic reply restricted to the operand seeds obtained from the output seed. -/
def AnalyticReplyAtOperandSeeds (V : ServedChart C) (limits : AnalyticContourLimits m n k b)
    (isContext : (Y c₀).core = C) (isInput : ∀ e, (Y (input e)).core = A.core e)
    (free : rm.free = C.freeDomain) (G : Fin v → PacketRequest m n k b → ℝ)
    (g : PacketRequest m n k b → ℝ) : Prop :=
  ∀ {u : ℕ} {W : ListRequest m n k u b} {ι : Type} (Af : ControlledPacketTests F b W.controls ι),
    Af.InAngularRooms → V.carrier.Carries Af →
    ∀ (S : PacketRequest m n k b), limits.side S ≤ W.controls.minimumSideWeight →
      (∀ t ∈ S.transitions, W.controls.maximumJoinEpsilon t.band ≤ limits.ceil S t.band) →
      ∀ (E : ∀ i, PacketFlagEvaluation (core H rm) ((Af.withItems S).test i)),
        AnalyticReplyAt c₀ input (memberRequest A (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H)) Y G
          (analyticAtom H rm free) g Af S E (fun o i => operandSeed H rm c₀ input isContext isInput (E i) o)

/-- **The reply from the reply at the operand seeds.** The seeds of the frame and the members read from a seed of the
output have its lifts, so a reply at those seeds is a reply of the rule. -/
theorem analyticReply_of_seeds (isContext : (Y c₀).core = C) (isInput : ∀ e, (Y (input e)).core = A.core e)
    (free : rm.free = C.freeDomain) {V : ServedChart C} {limits : AnalyticContourLimits m n k b}
    {G : Fin v → PacketRequest m n k b → ℝ} {g : PacketRequest m n k b → ℝ}
    (member : AnalyticReplyAtOperandSeeds H rm c₀ input V limits isContext isInput free G g) :
    AnalyticReply c₀ input V limits (memberRequest A (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H)) Y G (analyticAtom H rm free) g :=
  fun Af angular carried S hs hc E => ⟨fun o i => operandSeed H rm c₀ input isContext isInput (E i) o,
    fun o i => operandSeed_lift H rm c₀ input isContext isInput (E i) o, member Af angular carried S hs hc E⟩

set_option maxHeartbeats 800000 in
/-- **The analytic operation as a rule.** The output is computed from the frame `c₀` and the members `input` of a list,
each asked the demand `memberRequest`, given its reply.
Source: `03-separation.tex:91–112,132–205`; `04-calculus.tex:46–77,95–158,245–313,407–432`. -/
def analyticRule (isContext : (Y c₀).core = C) (isInput : ∀ e, (Y (input e)).core = A.core e)
    (free : rm.free = C.freeDomain) (ord : C.ordinaryDomain ⊆ rm.ordinary) {V : ServedChart C}
    (limits : AnalyticContourLimits m n k b) (G : Fin v → PacketRequest m n k b → ℝ)
    (g : PacketRequest m n k b → ℝ)
    (reply : AnalyticReply c₀ input V limits (memberRequest A (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H)) Y G (analyticAtom H rm free) g) :
    ListRule V Y G (analyticAtom H rm free) g where
  toDemandClosure := analyticClosure H rm
  Slot := Option (Fin s)
  slots := inferInstance
  operand := fun o => o.elim c₀ input
  top := none
  need := fun _ => memberRequest A (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H)
  backgrounds := some none
  need_pays _ R := memberRequest_pays A _ R
  need_top _ R := PacketRequest.refines_refl _
  need_joins _ _ := rfl
  need_ceilings _ _ := rfl
  need_orders _ _ := ⟨le_rfl, le_rfl⟩
  need_items _ {_ _} h := memberRequest_items A _ h
  need_listItems _ {_ _} h words := ⟨memberRequest_listItems A _ h, memberRequest_words A _ words⟩
  need_before _ {_ _} h := memberRequest_before A _ h
  need_normalizations _ _ := subset_rfl
  need_transitions _ L R := memberRequest_transitions A _ L R
  need_fits o {R S W room} paid _ _ _ fit := by
    rcases o with _ | e
    · exact memberRequest_fits H rm (Or.inl isContext) paid fit
    · exact memberRequest_fits H rm (Or.inr ⟨e, isInput e⟩) paid fit
  need_keeps {_ _ _ _} _ _ _ _ _ inner outer := ⟨inner, outer⟩
  ordinary t read := by
    have h := read none
    change t ∈ (Y c₀).core.ordinaryDomain at h
    rw [isContext] at h
    exact ord h
  side := limits.side
  ceil := limits.ceil
  side_positive := limits.side_positive
  ceil_positive := limits.ceil_positive
  side_shape := limits.side_shape
  ceil_shape := limits.ceil_shape
  ceil_band := limits.ceil_band
  reply := by
    intro u W ι Af angular carried S hs hc E
    obtain ⟨src, lifts, answer⟩ := reply (W := W) Af angular carried S hs hc E
    refine ⟨src, lifts, ?_⟩
    intro L BL place same common liftB liftE G' growth heq paid hseed canonical fits
    obtain ⟨cut, M, _, rest⟩ :=
      answer L BL place same common liftB liftE G' growth heq paid hseed canonical fits
    exact ⟨cut, M, rest⟩

/-- The facts of the output which the law of the longer list asks and which are open: its reply at the seeds of the
frame and the members read from a seed of the output, at every growth of the list (`AnalyticReplyAt`), its marks, its
germs from those of the frame and the members, and its pruning at zero prefixes.
Source: `03-separation.tex:91–112,132–205,1107–1115`; `04-calculus.tex:46–77,90–158,245–313,407–432,494–499`. -/
structure AnalyticLeaves (V : ServedChart C) (isContext : (Y c₀).core = C) (isInput : ∀ e, (Y (input e)).core = A.core e)
    (free : rm.free = C.freeDomain) : Prop where
  reply : ∀ G : Fin v → PacketRequest m n k b → ℝ, (∀ e P Q, P.SameGrowthShape Q → G e P = G e Q) →
    ∃ g : PacketRequest m n k b → ℝ, (∀ P Q, P.SameGrowthShape Q → g P = g Q) ∧
      ∃ limits : AnalyticContourLimits m n k b,
        AnalyticReplyAtOperandSeeds H rm c₀ input V limits isContext isInput free G g
  marks : TerminalMarksFree (core H rm).toPacketAtlas
  germs : ∀ sign j t t' y, FrameAt C sign j t y → SameGerms C sign j t t' y →
    (∀ e, SameGerms (A.core e) sign j t t' y) → SameGerms (core H rm) sign j t t' y
  pruned : ZeroPrefixPruned (core H rm)

end Hilbert16.CleanRoom.PositiveAnalytic

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.AnalyticOperations Hilbert16.CleanRoom.PositiveAnalytic

/-- **The law of a list with the analytic operation of its frame and members appended**, over the same chart,
neighbourhood and number of real jets, on an admitted room whose free room is the frame's and whose ordinary room
contains the frame's, given the open leaves of the output.
Source: `03-separation.tex:78–205,1107–1115,1211–1254`; `04-calculus.tex:34–77,90–158,223–241,245–313,407–432`. -/
theorem FiniteListLaw.appendAnalytic {Tag : Type} {m n k s v : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}
    {V : ServedChart C} {near : Set (ComplexSpace n)} {order : ℕ} {Y : Fin v → FrameAtom C}
    (law : FiniteListLaw V near order Y) (c₀ : Fin v) (isContext : (Y c₀).core = C) (input : Fin s → Fin v)
    (isInput : ∀ e, (Y (input e)).core = A.core e) (H : RegularOperation A B) (rm : Room A H.domain)
    (free : rm.free = C.freeDomain) (ord : C.ordinaryDomain ⊆ rm.ordinary)
    (leaves : AnalyticLeaves H rm c₀ input V isContext isInput free) :
    FiniteListLaw V near order (Fin.snoc (α := fun _ => FrameAtom C) Y (analyticAtom H rm free)) :=
  law.append (analyticAtom H rm free) leaves.marks
    (fun sign j t t' y frame h => leaves.germs sign j t t' y frame (isContext ▸ h c₀) fun e => isInput e ▸ h (input e))
    (coherence_of_injective_lift (analyticAtom H rm free).core Function.injective_id)
    (fun G shape => by
      obtain ⟨g, gshape, limits, reply⟩ := leaves.reply G shape
      exact ⟨g, gshape, ⟨analyticRule H rm c₀ input isContext isInput free ord limits G g
        (analyticReply_of_seeds H rm c₀ input isContext isInput free reply)⟩⟩)
    rm.frame leaves.pruned

end Hilbert16.CleanRoom.JointGrowth

#print axioms Hilbert16.CleanRoom.PositiveAnalytic.memberRequest_fits
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.analyticNext_fits
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.analyticRule
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.analyticReply_of_seeds
#print axioms Hilbert16.CleanRoom.JointGrowth.FiniteListLaw.appendAnalytic
