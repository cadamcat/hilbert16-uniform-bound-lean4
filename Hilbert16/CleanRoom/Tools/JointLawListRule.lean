import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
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
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawFirstVertical
import Hilbert16.CleanRoom.Tools.JointLawListMembers
import Hilbert16.CleanRoom.Tools.JointLawListRateFamily
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawPolynomialSeededReply
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
import Hilbert16.OrdinaryPacketPackages.Pending.FittedSourcePlan
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
/-! # Rules which add one scalar to a list

A scalar over the frame of a list is computed from finitely many members. A finite demand on the scalar is first closed
under the children of its transitions. Each operand is then asked for a prepared demand, fixed before every family. The
prepared demands keep the selected joins and add no transition at a joined band. An ordinary room which fits a later
demand on the scalar fits the prepared demands of the operands. On every family with estimates of the operands at the
prepared demands, the scalar has estimates whose sources, factors and safe columns come from the list, with the given
determinations. One occurrence of the scalar in a list with repetitions has its own occurrences of the operands. So one
reply of the old list replies for the longer one.
Source: `03-separation.tex:91–112,132–205,1107–1115,1146–1162`;
`04-calculus.tex:34–77,95–158,223–241,245–354,356–432`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint

variable {m n k : ℕ} {b : Space n}

/-- The requests have the same labels, selected joins, uses, transitions, normalizations and named domains. The ordinary
rooms, the numerical controls and the derivative words are free.
Source: `03-separation.tex:91–112`; `04-calculus.tex:34–77`. -/
structure PacketRequest.SameListItems (R R' : PacketRequest m n k b) : Prop where
  labels : R'.labels = R.labels
  retainedJoins : R'.retainedJoins = R.retainedJoins
  domainUses : R'.domainUses = R.domainUses
  transitions : R'.transitions = R.transitions
  normalizations : R'.normalizations = R.normalizations
  ordinaryDomainRequirements : R'.ordinaryDomainRequirements = R.ordinaryDomainRequirements

theorem PacketRequest.SameItems.listItems {R R' : PacketRequest m n k b} (h : R.SameItems R') : R.SameListItems R' :=
  ⟨h.labels, h.retainedJoins, h.domainUses, h.transitions, h.normalizations, h.ordinaryDomainRequirements⟩

/-- Members with the same items and controls with the same selected joins have the same items of a list. -/
theorem PacketRequest.withItems_sameListItems {Q Q' S : PacketRequest m n k b} (joins : Q'.retainedJoins = Q.retainedJoins) :
    (Q.withItems S).SameListItems (Q'.withItems S) :=
  ⟨rfl, joins, rfl, rfl, rfl, rfl⟩

end Hilbert16.Blueprint

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.OrdinaryPacketPackages
open Hilbert16.CleanRoom.RateFamilyPreparation
open scoped BigOperators

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- The demands contain the uses of the children of their transitions below the budgets, in the tree of the scalar and
in the background trees. Source: `03-separation.tex:91–98,132–147`; `04-calculus.tex:46–57,141–158`. -/
structure HasChildren (K : PacketCore Tag F n b) (R : PacketRequest m n k b) : Prop where
  main : ∀ t ∈ R.transitions, ∀ a ∈ (sourcePrefixTruncation K.tree t.sign t.band t.prefixValues t.budget).terms,
    ({ sign := t.sign, label := PacketLabel.child t.band t.prefixValues a, backgroundNode := none,
       owner := t.band, region := .fringe } : PacketDomainUse m) ∈ R.domainUses
  background : ∀ l sign j, ∀ t ∈ R.transitions, t.Matches sign j 0 →
    ∀ a ∈ (sourcePrefixTruncation (K.backgroundAtlas l).tree sign j 0 t.budget).terms,
      ({ sign := sign, label := PacketLabel.child j 0 a, backgroundNode := some l, owner := j,
         region := .fringe } : PacketDomainUse m) ∈ R.domainUses

/-- Closed demands contain the children of their transitions. -/
theorem ClosedDemands.children {K : PacketCore Tag F n b} {R : PacketRequest m n k b} (closed : ClosedDemands K R) :
    HasChildren K R where
  main t ht a ha := closed.uses _ ((fittedSourcePlan K R 1 one_pos).child_use t ht a ha)
  background l sign j t ht matchAt a ha :=
    closed.uses _ ((fittedSourcePlan K R 1 one_pos).background_child_use l sign j t ht matchAt a ha)

/-- Demands with the same transitions and more uses keep the children. -/
theorem HasChildren.mono {K : PacketCore Tag F n b} {R R' : PacketRequest m n k b} (h : HasChildren K R)
    (transitions : ∀ t ∈ R'.transitions, t ∈ R.transitions) (uses : ∀ u ∈ R.domainUses, u ∈ R'.domainUses) :
    HasChildren K R' :=
  ⟨fun t ht a ha => uses _ (h.main t (transitions t ht) a ha),
    fun l sign j t ht matchAt a ha => uses _ (h.background l sign j t (transitions t ht) matchAt a ha)⟩

/-- The canonical children contain the uses of every truncation. -/
theorem HasChildren.cutsClosed {K : PacketCore Tag F n b} {R W : PacketRequest m n k b} (h : HasChildren K R)
    (c : WorkingCuts K W) : CutsClosed c R where
  main t ht used a ha := h.main t used a
    (((sourcePrefixTruncation K.tree t.sign t.band t.prefixValues t.budget).exact_terms a).mpr
      ⟨(((c.truncation t ht).exact_terms a).mp ha).1, c.truncation_terms t ht a ha⟩)
  background l sign j t ht matchAt used a ha := h.background l sign j t used matchAt a
    (((sourcePrefixTruncation (K.backgroundAtlas l).tree sign j 0 t.budget).exact_terms a).mpr
      ⟨(((c.backgroundTruncation l sign j t ht matchAt).exact_terms a).mp ha).1,
        c.backgroundTruncation_terms l sign j t ht matchAt a ha⟩)

/-- A truncation of a background tree, read in an equal atlas. -/
def moveCut {P P' : Fin m → PacketAtlas Tag F n b} (h : P = P') {l : Fin m} {sign : Bool} {j : Fin m} {B : ℝ}
    (τ : PrefixTruncation (P l).tree sign j 0 B) : PrefixTruncation (P' l).tree sign j 0 B := h ▸ τ

theorem moveCut_terms {P P' : Fin m → PacketAtlas Tag F n b} (h : P = P') {l : Fin m} {sign : Bool} {j : Fin m} {B : ℝ}
    (τ : PrefixTruncation (P l).tree sign j 0 B) : (moveCut h τ).terms = τ.terms := by
  subst h
  rfl

theorem moveCut_trans {P P' P'' : Fin m → PacketAtlas Tag F n b} (h : P = P') (h' : P' = P'') {l : Fin m} {sign : Bool}
    {j : Fin m} {B : ℝ} (τ : PrefixTruncation (P l).tree sign j 0 B) :
    moveCut h' (moveCut h τ) = moveCut (h.trans h') τ := by
  subst h
  subst h'
  rfl

/-- Two scalars over one frame have the same background atlases. -/
theorem sameAtlas (Y Z : FrameAtom C) : Y.core.backgroundAtlas = Z.core.backgroundAtlas :=
  Y.backgroundAtlas_frame.trans Z.backgroundAtlas_frame.symm

/-- A closure of the demands on a scalar under the children of its transitions. The generated uses read domains which
the demands already list, so that an ordinary room which fits later demands over closed ones fits their closure. The
numerical controls and the derivative words are not read, and the closure asks no higher order and no new word.
Source: `03-separation.tex:91–112,132–147,1146–1162`; `04-calculus.tex:34–77,141–158`. -/
structure DemandClosure (K : PacketCore Tag F n b) where
  next : PacketRequest m n k b → PacketRequest m n k b
  Closed : PacketRequest m n k b → Prop
  next_pays : ∀ R, PaysFiniteRequest R (next R)
  next_transitions : ∀ R, (next R).transitions = R.transitions
  next_normalizations : ∀ R, (next R).normalizations = R.normalizations
  next_ordinary : ∀ R, (next R).ordinary = R.ordinary
  next_joins : ∀ R, (next R).retainedJoins = R.retainedJoins
  next_ceilings : ∀ R, (next R).maximumJoinEpsilon = R.maximumJoinEpsilon
  next_keeps : ∀ R, (next R).derivatives ⊆ R.derivatives ∧ (next R).jetOrder ≤ R.jetOrder ∧
    (next R).taylorOrder ≤ R.taylorOrder
  /-- The closure keeps the words of a request within those of a request with more words. -/
  next_words : ∀ {R K}, R.derivatives ⊆ K.derivatives → (next R).derivatives ⊆ (next K).derivatives
  next_items : ∀ {R R'}, R.SameItems R' → (next R).SameItems (next R')
  /-- The items of the closure do not read the ordinary room. -/
  next_listItems : ∀ {R R'}, R.SameListItems R' → (next R).SameListItems (next R')
  next_before : ∀ {R R'}, R.SameBeforeCeiling R' → (next R).SameBeforeCeiling (next R')
  next_closed : ∀ R room, Closed ((next R).withRoom room)
  children : ∀ {R}, Closed R → HasChildren K R
  next_fits : ∀ {R S} {room : OrdinaryRoom n b}, Closed R → OrdinaryRoomFits K (R.withRoom room) S →
    OrdinaryRoomFits K (R.withRoom room) (next S)

/-- A rule which computes a scalar `Z` from finitely many members of a list. The canonical truncations are those of the
tree of `Z`; the backgrounds have their canonical truncations or those of one operand. The reply is asked on the families
in the angular rooms which the chart of the list carries, whose side weight is at least the rule's and whose angles at the
owning bands of the transitions of the new scalar are at most the rule's ceilings; it reads
estimates of the operands whose truncations keep the children of the canonical ones, and the fit of the ordinary room
to the terminal coefficients of the new labels of every member.
Source: `03-separation.tex:91–112,132–205,1107–1115,1146–1162`;
`04-calculus.tex:34–77,95–158,223–241,245–354,356–432`. -/
structure ListRule (V : ServedChart C) (Y : Fin v → FrameAtom C) (G : Fin v → PacketRequest m n k b → ℝ)
    (Z : FrameAtom C) (g : PacketRequest m n k b → ℝ) extends DemandClosure Z.core where
  Slot : Type
  slots : Fintype Slot
  operand : Slot → Fin v
  top : Slot
  need : Fin v → PacketRequest m n k b → PacketRequest m n k b
  backgrounds : Option Slot
  need_pays : ∀ x R, PaysFiniteRequest R (need x R)
  need_top : ∀ o R, (need (operand o) R).Refines (need (operand top) R)
  need_joins : ∀ x R, (need x R).retainedJoins = R.retainedJoins
  need_ceilings : ∀ x R, (need x R).maximumJoinEpsilon = R.maximumJoinEpsilon
  need_orders : ∀ x R, (need x R).jetOrder ≤ R.jetOrder ∧ (need x R).taylorOrder ≤ R.taylorOrder
  need_items : ∀ x {R R'}, R.SameItems R' → (need x R).SameItems (need x R')
  /-- The items and the words of the prepared demands read, of a request, only its items of a list and its words: not
  the ordinary room and not the numerical controls. -/
  need_listItems : ∀ x {R R'}, R.SameListItems R' → R'.derivatives = R.derivatives →
    (need x R).SameListItems (need x R') ∧ (need x R').derivatives = (need x R).derivatives
  need_before : ∀ x {R R'}, R.SameBeforeCeiling R' → (need x R).SameBeforeCeiling (need x R')
  need_normalizations : ∀ x R, (need x R).normalizations ⊆ R.normalizations
  need_transitions : ∀ x L R, TransitionOrigins L.transitions R.transitions (need x L).transitions (need x R).transitions
  need_fits : ∀ o {R S B} {room : OrdinaryRoom n b}, (need (operand o) R).Refines B → R.Refines S →
    room.smaller ⊆ B.ordinary.smaller → room.larger ⊆ B.ordinary.larger →
    OrdinaryRoomFits Z.core (R.withRoom room) S →
      OrdinaryRoomFits (Y (operand o)).core (B.withRoom room) (need (operand o) S)
  need_keeps : ∀ {R S B} {room : OrdinaryRoom n b}, (need (operand top) R).Refines B → R.Refines S →
    room.smaller ⊆ B.ordinary.smaller → room.larger ⊆ B.ordinary.larger →
    OrdinaryRoomFits Z.core (R.withRoom room) S → room.smaller ⊆ S.ordinary.smaller →
    room.larger ⊆ S.ordinary.larger → room.smaller ⊆ (need (operand top) S).ordinary.smaller ∧
      room.larger ⊆ (need (operand top) S).ordinary.larger
  ordinary : ∀ t, (∀ o, t ∈ (Y (operand o)).core.ordinaryDomain) → t ∈ Z.core.ordinaryDomain
  /-- The side weight and the ceilings of the angles which the reply asks of the family, as functions of the demands of
  the new scalar: positive, and fixed with their labels, uses, transitions and words, before every family. The ceiling
  at a band reads, of the transitions, only those at that band, so it stays at a selected join, where a later request
  keeps the transitions. -/
  side : PacketRequest m n k b → ℝ
  ceil : PacketRequest m n k b → Fin m → ℝ
  side_positive : ∀ S, 0 < side S
  ceil_positive : ∀ S j, 0 < ceil S j
  side_shape : ∀ S S', S.SameGrowthShape S' → side S = side S'
  ceil_shape : ∀ S S', S.SameGrowthShape S' → ceil S = ceil S'
  ceil_band : ∀ S S' (j : Fin m), (∀ t : TransitionRequest m, t.band = j → (t ∈ S.transitions ↔ t ∈ S'.transitions)) →
    ceil S j = ceil S' j
  reply : ∀ {u : ℕ} {W : ListRequest m n k u b} {ι : Type} (A : ControlledPacketTests F b W.controls ι),
      A.InAngularRooms → V.carrier.Carries A →
      ∀ S : PacketRequest m n k b, side S ≤ W.controls.minimumSideWeight →
      (∀ t ∈ S.transitions, W.controls.maximumJoinEpsilon t.band ≤ ceil S t.band) →
      ∀ E : ∀ i, PacketFlagEvaluation Z.core ((A.withItems S).test i),
    ∃ src : ∀ o i, PacketFlagEvaluation (Y (operand o)).core ((A.withItems S).test i),
      (∀ o i, (src o i).lift = (E i).lift) ∧
      ∀ (L : Fin u → FrameAtom C) (B : OwnEstimates W A L) (place : Slot → Fin u)
        (same : ∀ o, L (place o) = Y (operand o)), CommonFar A A.threshold →
        (∀ e e' i, (B.evaluation e i).lift = (B.evaluation e' i).lift) →
        (∀ i, (B.evaluation (place top) i).lift = (E i).lift) →
        ∀ G' : Fin u → PacketRequest m n k b → ℝ, (∀ e Q, Q.Refines (W.member e) →
          PacketLabelGrowth (A.withItems (W.items e)) (B.evaluation e) Q (G' e Q)) →
        (∀ o, G' (place o) = G (operand o)) →
        (∀ o, (need (operand o) S).Refines (W.member (place o))) →
        (∀ o i, CutoffSeedAgreement (evaluationCastCore (congrArg FrameAtom.core (same o)) (B.evaluation (place o) i))
          (src o i)) →
        (∀ o t ht, ((B.bounds (place o)).transition t ht).truncation.terms =
          (sourcePrefixTruncation (L (place o)).core.tree t.sign t.band t.prefixValues t.budget).terms) →
        (∀ e sign (α : PacketLabel m) (h : α.1 = Fin.last m),
          PacketRequest.NewLabel (L e).core (PacketRequest.empty W.controls.ordinary)
            { W.member e with ordinaryDomainRequirements := [] } sign α →
          closure W.controls.ordinary.larger ⊆ ((L e).core.coefficient sign (α.terminalExponent h)).domain) →
        ∃ (cut : RateThreshold m) (M : ListMember B cut Z S g), CommonFar A cut ∧
          (∀ d ∈ cut.comparisons, ∃ t ∈ A.threshold.comparisons, d.1 = t.1) ∧
          (∀ i, (M.evaluation i).lift = (E i).lift) ∧ (∀ i, CutoffSeedAgreement (M.evaluation i) (E i)) ∧
          (∀ t ht, (M.bounds.transition t ht).truncation =
            sourcePrefixTruncation Z.core.tree t.sign t.band t.prefixValues t.budget) ∧
          (match backgrounds with
          | none => ∀ l sign j t ht matchAt, (M.bounds.background_transition l sign j t ht matchAt).truncation =
              sourcePrefixTruncation (Z.core.backgroundAtlas l).tree sign j 0 t.budget
          | some o => ∀ l sign j t ht ht' matchAt, (M.bounds.background_transition l sign j t ht matchAt).truncation =
              moveCut (sameAtlas (L (place o)) Z)
                ((B.bounds (place o)).background_transition l sign j t ht' matchAt).truncation)

/-! ### The longer list -/

/-- A list with one more scalar. -/
def extendedList (Y : Fin v → FrameAtom C) (Z : FrameAtom C) : Option (Fin v) → FrameAtom C
  | none => Z
  | some x => Y x

/-- The growth constants of the longer list. -/
def extendedGrowth (G : Fin v → PacketRequest m n k b → ℝ) (g : PacketRequest m n k b → ℝ) :
    Option (Fin v) → PacketRequest m n k b → ℝ
  | none => g
  | some x => G x

namespace ListRule

variable {Y : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ} {Z : FrameAtom C}
  {g : PacketRequest m n k b → ℝ} {V : ServedChart C} (rule : ListRule V Y G Z g) (S : ListAnswers V Y G)

/-- The members which an occurrence reads: the operands of the new scalar, or the member itself. -/
def member : Option (Fin v) → rule.Slot → Fin v
  | some x, _ => x
  | none, o => rule.operand o

/-- The demands of an occurrence are paid by the answer: the demands of an old member are among its demands in the
answer, and the operands of the new scalar have the prepared demands. Source: `04-calculus.tex:46–77,245–354`. -/
def Paid (a : S.Answer) (items : PacketRequest m n k b) : Option (Fin v) → Prop
  | some x => ((S.working a).controls.withItems items).Refines ((S.working a).member x)
  | none => ∀ o, (rule.need (rule.operand o) items).Refines ((S.working a).member (rule.operand o))

/-- The demands of a member contain the uses of the children which its truncations retain. The room of the answer fits
the demands of the new scalar. Source: `03-separation.tex:91–98,132–147`; `04-calculus.tex:46–57,141–158`. -/
def Fitted (a : S.Answer) : Option (Fin v) → PacketRequest m n k b → Prop
  | some x, R => ∀ h : S.On a {x}, CutsClosed (S.cuts a x h) R
  | none, R => rule.Closed R ∧ FitsAll Z.core (S.working a).controls.ordinary R

/-- The controls of the answer pay what the rule asks of the demands of the new scalar: the side weight at least the
rule's, and the angles at the owning bands of their transitions at most the rule's ceilings.
Source: `04-calculus.tex:299–303,526–532`. -/
def Controlled (a : S.Answer) : Option (Fin v) → PacketRequest m n k b → Prop
  | some _, _ => True
  | none, R => rule.side R ≤ (S.working a).controls.minimumSideWeight ∧
      ∀ t ∈ R.transitions, (S.working a).controls.maximumJoinEpsilon t.band ≤ rule.ceil R t.band

/-- The transitions of the new scalar are among those of each operand. -/
theorem Paid.transition {rule : ListRule V Y G Z g} {S : ListAnswers V Y G} {a : S.Answer} {items : PacketRequest m n k b}
    (paid : rule.Paid S a items none) (o : rule.Slot) {t : TransitionRequest m} (h : t ∈ items.transitions) :
    t ∈ ((S.working a).member (rule.operand o)).transitions :=
  ((rule.need_pays _ _).refines.trans (paid o)).2.2.2.2.2.2.1 t h

/-- The background truncations of the new scalar: the canonical ones, or those of an operand in the answer. -/
def backgroundCut (a : S.Answer) (items : PacketRequest m n k b) (paid : rule.Paid S a items none)
    (on : ∀ o, S.On a {rule.operand o}) (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m)
    (ht : t ∈ items.transitions) (matchAt : t.Matches sign j 0) :
    PrefixTruncation (Z.core.backgroundAtlas l).tree sign j 0 t.budget :=
  match rule.backgrounds with
  | none => sourcePrefixTruncation (Z.core.backgroundAtlas l).tree sign j 0 t.budget
  | some o => moveCut (sameAtlas (Y (rule.operand o)) Z)
      ((S.cuts a (rule.operand o) (on o)).backgroundTruncation l sign j t (paid.transition o ht) matchAt)

theorem backgroundCut_terms (a : S.Answer) (items : PacketRequest m n k b) (paid : rule.Paid S a items none)
    (on : ∀ o, S.On a {rule.operand o}) (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m)
    (ht : t ∈ items.transitions) (matchAt : t.Matches sign j 0) {c : ℝ}
    (hc : c ∈ (rule.backgroundCut S a items paid on l sign j t ht matchAt).terms) :
    c ∈ (sourcePrefixTruncation (Z.core.backgroundAtlas l).tree sign j 0 t.budget).terms := by
  unfold backgroundCut at hc
  split at hc
  · exact hc
  · rename_i o _
    rw [((sourcePrefixTruncation (Z.core.backgroundAtlas l).tree sign j 0 t.budget).exact_terms c)]
    refine ⟨(((moveCut (sameAtlas (Y (rule.operand o)) Z) _).exact_terms c).mp hc).1, ?_⟩
    rw [moveCut_terms] at hc
    exact (S.cuts a (rule.operand o) (on o)).backgroundTruncation_terms l sign j t (paid.transition o ht) matchAt c hc

theorem operand_on {rule : ListRule V Y G Z g} {S : ListAnswers V Y G} {a : S.Answer}
    (on : S.On a {x | ∃ o, rule.member none o = x}) (o : rule.Slot) : S.On a {rule.operand o} := by
  have here : rule.operand o ∈ {x | ∃ o, rule.member none o = x} := ⟨o, rfl⟩
  exact S.on_subset a _ _ (singleton_subset_iff.mpr here) on

/-- The truncations of a member of the longer list. -/
def cuts (a : S.Answer) (R : PacketRequest m n k b) : ∀ q : Option (Fin v),
    S.On a {x | ∃ o, rule.member q o = x} → rule.Paid S a R q → rule.Fitted S a q R →
      WorkingCuts (extendedList Y Z q).core ((S.working a).controls.withItems R)
  | some x, on, paid, fitted =>
      have here : x ∈ {y | ∃ o, rule.member (some x) o = y} := ⟨rule.top, rfl⟩
      (fitted (S.on_subset a _ _ (singleton_subset_iff.mpr here) on)).cuts (fun t h => paid.2.2.2.2.2.2.1 t h)
  | none, on, paid, fitted =>
      have single := operand_on on
      { truncation := fun t _ => sourcePrefixTruncation Z.core.tree t.sign t.band t.prefixValues t.budget
        truncation_terms := fun t _ c hc =>
          (((sourcePrefixTruncation Z.core.tree t.sign t.band t.prefixValues t.budget).exact_terms c).mp hc).2
        child_use := fun t ht c hc => (rule.children fitted.1).main t ht c hc
        backgroundTruncation := rule.backgroundCut S a R paid single
        backgroundTruncation_terms := fun l sign j t ht matchAt c hc =>
          (((sourcePrefixTruncation (Z.core.backgroundAtlas l).tree sign j 0 t.budget).exact_terms c).mp
            (rule.backgroundCut_terms S a R paid single l sign j t ht matchAt hc)).2
        background_child_use := fun l sign j t ht matchAt c hc => (rule.children fitted.1).background l sign j t ht matchAt c
          (rule.backgroundCut_terms S a R paid single l sign j t ht matchAt hc) }

/-- The truncations of a member of the longer list: those of the answer for the old members, and those of the rule for
the new scalar. Source: `03-separation.tex:132–147`; `04-calculus.tex:141–158,291–354`. -/
def Cuts (a : S.Answer) (items : PacketRequest m n k b) :
    ∀ q, WorkingCuts (extendedList Y Z q).core ((S.working a).controls.withItems items) → Prop
  | some x, c => ∀ h : S.On a {x}, (∀ t ht ht', c.truncation t ht = (S.cuts a x h).truncation t ht') ∧
      ∀ l sign j t ht ht' matchAt, c.backgroundTruncation l sign j t ht matchAt =
        (S.cuts a x h).backgroundTruncation l sign j t ht' matchAt
  | none, c => (∀ t ht, c.truncation t ht = sourcePrefixTruncation Z.core.tree t.sign t.band t.prefixValues t.budget) ∧
      match rule.backgrounds with
      | none => ∀ l sign j t ht matchAt, c.backgroundTruncation l sign j t ht matchAt =
          sourcePrefixTruncation (Z.core.backgroundAtlas l).tree sign j 0 t.budget
      | some o => ∀ h : S.On a {rule.operand o}, ∀ l sign j t ht ht' matchAt,
          c.backgroundTruncation l sign j t ht matchAt = moveCut (sameAtlas (Y (rule.operand o)) Z)
            ((S.cuts a (rule.operand o) h).backgroundTruncation l sign j t ht' matchAt)

theorem cuts_chosen (a : S.Answer) (R : PacketRequest m n k b) (q : Option (Fin v))
    (on : S.On a {x | ∃ o, rule.member q o = x}) (paid : rule.Paid S a R q) (fitted : rule.Fitted S a q R) :
    rule.Cuts S a R q (rule.cuts S a R q on paid fitted) := by
  cases q with
  | some x => exact fun h => ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩
  | none =>
    refine ⟨fun _ _ => rfl, ?_⟩
    have read : (rule.cuts S a R none on paid fitted).backgroundTruncation =
        rule.backgroundCut S a R paid (operand_on on) := rfl
    rw [read]
    unfold backgroundCut
    split
    · exact fun _ _ _ _ _ _ => rfl
    · exact fun _ _ _ _ _ _ _ _ => rfl

/-- The truncations of a member of the longer list keep the children of the canonical ones. -/
theorem cuts_canonical (a : S.Answer) (R : PacketRequest m n k b) : ∀ (q : Option (Fin v))
    (on : S.On a {x | ∃ o, rule.member q o = x}) (paid : rule.Paid S a R q) (fitted : rule.Fitted S a q R) t ht,
    ((rule.cuts S a R q on paid fitted).truncation t ht).terms =
      (sourcePrefixTruncation (extendedList Y Z q).core.tree t.sign t.band t.prefixValues t.budget).terms
  | some x, _, _, _, t, _ => S.cuts_canonical a x _ t _
  | none, _, _, _, _, _ => rfl

end ListRule

#print axioms ListRule.cuts_chosen
#print axioms ListRule.cuts_canonical

end Hilbert16.CleanRoom.JointGrowth
