import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagCalculus.SourceMargins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.PacketCalculus.RawProductFunctions
/-!
# Finite original sources for one polynomial request

Source requirements follow the actual polynomial expression through each
finite collision fiber. Source preparations are separate from the output
request, so their auxiliary labels do not create further output demands.
Source: 04-calculus.tex:95–127,245–313.
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

/-- Exact finite source prefixes at the same retained depth. Each product
continues recursively at its own factor prefixes.
Source: 04-calculus.tex:245–268,280–313. -/
def polyRawSourcePrefixes (A : PacketTuple C s) (sign : Bool) :
    PacketPolynomial s → (d : Fin (m + 1)) → Space d.val → Finset (Space d.val)
  | .constant _, _, α => {α}
  | .input _, _, α => {α}
  | .add f g, d, α =>
      polyRawSourcePrefixes A sign f d α ∪ polyRawSourcePrefixes A sign g d α
  | .mul f g, d, α =>
      (rawProductFiberFinset (polyRawFamily A f) (polyRawFamily A g) sign d α).biUnion
        fun q => polyRawSourcePrefixes A sign f d q.1 ∪
          polyRawSourcePrefixes A sign g d q.2

/-- Sources of the output's requested band labels.
Source: 04-calculus.tex:95–127,245–313. -/
def polySourceLabels (A : PacketTuple C s) (p : PacketPolynomial s)
    (R : PacketRequest m n k b) : Finset (Bool × PacketLabel m) :=
  R.labels.biUnion fun a =>
    (polyRawSourcePrefixes A a.1 p a.2.1 a.2.2).image fun β => (a.1, ⟨a.2.1, β⟩)

/-- Each original raw source is required on the consumer's actual region,
retaining its owner, sign and band/collar/fringe designation. Background
uses are already supplied by the original shared evaluation.
Source: 04-calculus.tex:95–127,291–313. -/
def polySourceDomainUses (A : PacketTuple C s) (p : PacketPolynomial s)
    (uses : List (PacketDomainUse m)) : List (PacketDomainUse m) :=
  uses.flatMap fun u => match u.backgroundNode with
    | some _ => []
    | none => (polyRawSourcePrefixes A u.sign p u.label.1 u.label.2).toList.map
        fun β => { u with label := ⟨u.label.1, β⟩ }

/-- The finite raw source occurrences, including terminal fringe uses.
Only these occurrences need source lift agreement.
Source: 04-calculus.tex:95–127,245–313. -/
def polySourceOccurrences (A : PacketTuple C s) (p : PacketPolynomial s)
    (R : PacketRequest m n k b) : Finset (Bool × PacketLabel m) :=
  polySourceLabels A p R ∪
    ((polySourceDomainUses A p R.domainUses).map fun u => (u.sign, u.label)).toFinset

/-- A lower bound of the children of a tree at one prefix (children sets are
left-finite, hence bounded below). -/
def childLowerBound (T : PacketTree m n b) (sign : Bool) (j : Fin m) (β : Space j.val) : ℝ :=
  (rawChildren_bddBelow (T.children_left_finite sign j β)).choose

theorem childLowerBound_le (T : PacketTree m n b) (sign : Bool) (j : Fin m) (β : Space j.val)
    {a : ℝ} (ha : a ∈ T.children sign j β) : childLowerBound T sign j β ≤ a :=
  (rawChildren_bddBelow (T.children_left_finite sign j β)).choose_spec ha

/-- The transitions of the sub-expressions needed for one output transition:
products continue at their factor prefixes, each factor at budget
`max 0 M + 1` lowered by the negative part of the other factor's lowest child
exponent, so that both remainder products and all retained products are paid.
Source: 04-calculus.tex:280–313. -/
def polyTransitionSources (A : PacketTuple C s) (sign : Bool) :
    PacketPolynomial s → (j : Fin m) → Space j.val → ℝ →
      List (PacketPolynomial s × Space j.val × ℝ)
  | .constant c, _, α, M => [(.constant c, α, M)]
  | .input e, _, α, M => [(.input e, α, M)]
  | .add f g, j, α, M =>
      (.add f g, α, M) :: (polyTransitionSources A sign f j α M ++
        polyTransitionSources A sign g j α M)
  | .mul f g, j, α, M =>
      (.mul f g, α, M) ::
        (rawProductFiberFinset (polyRawFamily A f) (polyRawFamily A g) sign j.castSucc α).toList.flatMap
          fun q => polyTransitionSources A sign f j q.1
              (max 0 M - min 0 (childLowerBound (polyRawFamily A g).tree sign j q.2) + 1) ++
            polyTransitionSources A sign g j q.2
              (max 0 M - min 0 (childLowerBound (polyRawFamily A f).tree sign j q.1) + 1)

/-- Input transitions required by the output transitions. -/
def polySourceTransitions (A : PacketTuple C s) (p : PacketPolynomial s)
    (R : PacketRequest m n k b) : List (TransitionRequest m) :=
  R.transitions.flatMap fun t =>
    (polyTransitionSources A t.sign p t.band t.prefixValues t.budget).flatMap fun q =>
      match q.1 with
      | .input _ => [⟨t.sign, t.band, q.2.1, q.2.2⟩]
      | _ => []

open Classical in
/-- Input labels required by the sub-expression transitions: the input source
prefixes of every sub-expression parent and of its children below the cutoff.
Source: 04-calculus.tex:280–313. -/
def polySourceTransitionLabels (A : PacketTuple C s) (p : PacketPolynomial s)
    (R : PacketRequest m n k b) : Finset (Bool × PacketLabel m) :=
  R.transitions.toFinset.biUnion fun t =>
    (polyTransitionSources A t.sign p t.band t.prefixValues t.budget).toFinset.biUnion fun q =>
      ((polyRawSourcePrefixes A t.sign q.1 t.band.castSucc q.2.1).image fun β =>
          (t.sign, (⟨t.band.castSucc, β⟩ : PacketLabel m))) ∪
        (sourcePrefixTruncation (polyRawFamily A q.1).tree t.sign t.band q.2.1 q.2.2).terms.biUnion
          fun a => (polyRawSourcePrefixes A t.sign q.1 ⟨t.band.val + 1, by omega⟩
            (Fin.snoc q.2.1 a)).image fun β =>
              (t.sign, (⟨⟨t.band.val + 1, by omega⟩, β⟩ : PacketLabel m))

/-- At its selected parent, a recursive transition reads only raw prefixes
of the original polynomial at the very same depth. -/
theorem polyTransitionSource_parent_mem (A : PacketTuple C s) (sign : Bool) (p : PacketPolynomial s)
    (j : Fin m) (α : Space j.val) (M : ℝ)
    {q : PacketPolynomial s × Space j.val × ℝ}
    (used : q ∈ polyTransitionSources A sign p j α M) {β : Space j.val}
    (parent : β ∈ polyRawSourcePrefixes A sign q.1 j.castSucc q.2.1) :
    β ∈ polyRawSourcePrefixes A sign p j.castSucc α := by
  classical
  induction p generalizing α M q with
  | constant c =>
    have same := List.mem_singleton.mp used
    subst q
    exact parent
  | input e =>
    have same := List.mem_singleton.mp used
    subst q
    exact parent
  | add f g ihf ihg =>
    change q ∈ (.add f g, α, M) ::
      (polyTransitionSources A sign f j α M ++ polyTransitionSources A sign g j α M) at used
    rcases List.mem_cons.mp used with same | below
    · subst q
      exact parent
    · rcases List.mem_append.mp below with left | right
      · exact Finset.mem_union_left _ (ihf α M left parent)
      · exact Finset.mem_union_right _ (ihg α M right parent)
  | mul f g ihf ihg =>
    unfold polyTransitionSources at used
    rcases List.mem_cons.mp used with same | below
    · subst q
      exact parent
    · obtain ⟨pair, fiber, selected⟩ := List.mem_flatMap.mp below
      apply Finset.mem_biUnion.mpr
      refine ⟨pair, Finset.mem_toList.mp fiber, ?_⟩
      rcases List.mem_append.mp selected with left | right
      · exact Finset.mem_union_left _ (ihf pair.1 _ left parent)
      · exact Finset.mem_union_right _ (ihg pair.2 _ right parent)

/-- The selected sub-expression parents and children evaluated at one
transition. A child uses its parent's fringe at the same transition. -/
def polySourceTransitionUsesAt (A : PacketTuple C s) (p : PacketPolynomial s)
    (t : TransitionRequest m) : List (PacketDomainUse m) :=
  (polyTransitionSources A t.sign p t.band t.prefixValues t.budget).flatMap fun q =>
    ((polyRawSourcePrefixes A t.sign q.1 t.band.castSucc q.2.1).toList.map
      fun β => ⟨t.sign, ⟨t.band.castSucc, β⟩, none, t.band, .band⟩) ++
    (sourcePrefixTruncation (polyRawFamily A q.1).tree t.sign t.band q.2.1 q.2.2).terms.toList.flatMap
      fun a =>
        let α := PacketLabel.child t.band q.2.1 a
        (polyRawSourcePrefixes A t.sign q.1 α.1 α.2).toList.map
          fun β => ⟨t.sign, ⟨α.1, β⟩, none, t.band, .fringe⟩

/-- A raw operand transition remembers the actual output transition and
the input node of its finite expansion. -/
theorem mem_polySourceTransitions (A : PacketTuple C s) (p : PacketPolynomial s)
    (R : PacketRequest m n k b) (u : TransitionRequest m) :
    u ∈ polySourceTransitions A p R ↔
      ∃ t ∈ R.transitions, ∃ (e : Fin s) (β : Space t.band.val) (M : ℝ),
        (PacketPolynomial.input e, β, M) ∈
          polyTransitionSources A t.sign p t.band t.prefixValues t.budget ∧
        u = ⟨t.sign, t.band, β, M⟩ := by
  constructor
  · intro used
    obtain ⟨t, transition, used⟩ := List.mem_flatMap.mp used
    obtain ⟨⟨q, β, M⟩, source, selected⟩ := List.mem_flatMap.mp used
    cases q with
    | constant c => exact (List.not_mem_nil selected).elim
    | input e => exact ⟨t, transition, e, β, M, source, List.mem_singleton.mp selected⟩
    | add f g => exact (List.not_mem_nil selected).elim
    | mul f g => exact (List.not_mem_nil selected).elim
  · rintro ⟨t, transition, e, β, M, source, rfl⟩
    exact List.mem_flatMap.mpr ⟨t, transition,
      List.mem_flatMap.mpr ⟨(.input e, β, M), source, List.mem_singleton_self _⟩⟩

/-- Prepare the input labels of each announced output label, and the
source uses on their actual owner and region. Recursive children are
read on their parent fringe. Source: 04-calculus.tex:95–127,245–313. -/
def polySourceRequest (A : PacketTuple C s) (p : PacketPolynomial s)
    (R : PacketRequest m n k b) : PacketRequest m n k b :=
  { R with
    labels := R.labels ∪ polySourceLabels A p R
    domainUses := R.domainUses ++ polySourceDomainUses A p R.domainUses ++
      polySourceDomainUses A p R.mainBandUses ++
      R.transitions.flatMap (polySourceTransitionUsesAt A p)
    transitions := R.transitions ++ polySourceTransitions A p R }

private theorem polyMainBandUse_paid {R : PacketRequest m n k b}
    (t : TransitionRequest m) (listed : (t.sign, ⟨t.band.castSucc, t.prefixValues⟩) ∈ R.labels) :
    sourceParentUse t ∈ R.mainBandUses := by
  refine List.mem_flatMap.mpr ⟨_, Finset.mem_toList.mpr listed, ?_⟩
  have below : t.band.castSucc.val < m := t.band.isLt
  rw [dite_eq_left below]
  exact List.mem_singleton_self _

/-- Preparing a later polynomial request retains the native finite items
at every held join. A new entering factor transition uses a source prefix
of the already announced output parent. Source: 03-separation.tex:132–147,
191–205; 04-calculus.tex:245–268,280–313. -/
theorem polySourceRequest_heldItemsCovered
    (A : PacketTuple C s) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b} (kept : HeldItemsCovered R Q) :
    HeldItemsCovered (polySourceRequest A p R) (polySourceRequest A p Q) := by
  classical
  have oldLabel {j : Fin m} (hold : j ∈ R.retainedJoins) {u : PacketDomainUse m}
      (used : u ∈ Q.mainBandUses)
      (touch : u.owner ≤ j ∨ u.owner.val = j.val + 1 ∧ u.region = .band) :
      u ∈ R.mainBandUses := by
    obtain ⟨x, announced, mem⟩ := List.mem_flatMap.mp used
    have same : u.owner.val = x.2.1.val := by
      split_ifs at mem
      · obtain rfl := List.mem_singleton.mp mem
        rfl
      · exact (List.not_mem_nil mem).elim
    have before : x.2.1.val ≤ j.val + 1 := by
      rw [← same]
      rcases touch with earlier | ⟨entering, _⟩
      · exact (Fin.le_iff_val_le_val.mp earlier).trans (Nat.le_succ _)
      · exact entering.le
    exact List.mem_flatMap.mpr ⟨x, Finset.mem_toList.mpr
      (kept.labels j hold x (Finset.mem_toList.mp announced) (Or.inl before)), mem⟩
  have mapped {j : Fin m} {us vs : List (PacketDomainUse m)} {u : PacketDomainUse m}
      (pay : ∀ v ∈ vs, v.owner ≤ j ∨ v.owner.val = j.val + 1 ∧ v.region = .band → v ∈ us)
      (used : u ∈ polySourceDomainUses A p vs)
      (touch : u.owner ≤ j ∨ u.owner.val = j.val + 1 ∧ u.region = .band) :
      u ∈ polySourceDomainUses A p us := by
    obtain ⟨v, original, used⟩ := List.mem_flatMap.mp used
    have region : u.owner = v.owner ∧ u.region = v.region := by
      split at used
      · exact (List.not_mem_nil used).elim
      · obtain ⟨β, _, rfl⟩ := List.mem_map.mp used
        exact ⟨rfl, rfl⟩
    rw [region.1, region.2] at touch
    exact List.mem_flatMap.mpr ⟨v, pay v original touch, used⟩
  refine ⟨?_, ?_, kept.normalizations, ?_, ?_⟩
  · intro j hold x used touch
    rcases Finset.mem_union.mp used with original | source
    · exact Finset.mem_union_left _ (kept.labels j hold x original touch)
    · unfold polySourceLabels at source
      obtain ⟨key, listed, raw⟩ := Finset.mem_biUnion.mp source
      obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp raw
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨key, kept.labels j hold key listed touch, Finset.mem_image_of_mem _ hβ⟩)
  · intro j hold u used touch
    rcases List.mem_append.mp used with earlier | transitions
    · apply List.mem_append_left
      rcases List.mem_append.mp earlier with earlier | bands
      · apply List.mem_append_left
        rcases List.mem_append.mp earlier with original | copies
        · exact List.mem_append_left _ (kept.uses j hold u original touch)
        · exact List.mem_append_right _ (mapped (kept.uses j hold) copies touch)
      · exact List.mem_append_right _ (mapped (fun v mem hit => oldLabel hold mem hit) bands touch)
    · obtain ⟨t, transition, member⟩ := List.mem_flatMap.mp transitions
      by_cases was : t ∈ R.transitions
      · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, was, member⟩)
      · obtain ⟨q, qmem, mem⟩ := List.mem_flatMap.mp member
        rcases List.mem_append.mp mem with parent | child
        · obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp parent
          have entering : t.band.val ≤ j.val + 1 := by
            rcases touch with earlier | ⟨entry, _⟩
            · exact (Fin.le_iff_val_le_val.mp earlier).trans (Nat.le_succ _)
            · exact entry.le
          have outputParent := kept.transitions j hold t transition entering was
          have raw := polyTransitionSource_parent_mem A t.sign p t.band t.prefixValues t.budget
            qmem (Finset.mem_toList.mp hβ)
          refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
            ⟨sourceParentUse t, polyMainBandUse_paid t outputParent, ?_⟩))
          exact List.mem_map.mpr ⟨β, Finset.mem_toList.mpr raw, rfl⟩
        · obtain ⟨a, _, branch⟩ := List.mem_flatMap.mp child
          obtain ⟨β, _, rfl⟩ := List.mem_map.mp branch
          have before : t.band ≤ j := touch.resolve_right (fun h => by cases h.2)
          exact (was (kept.earlierTransitions j hold t transition before)).elim
  · intro j hold u used before fresh
    rcases List.mem_append.mp used with original | generated
    · exact Finset.mem_union_left _ (kept.transitions j hold u original before
        (fun was => fresh (List.mem_append_left _ was)))
    · obtain ⟨t, ht, e, β, M, read, rfl⟩ := (mem_polySourceTransitions A p Q u).mp generated
      have new : t ∉ R.transitions := fun old => fresh (List.mem_append_right _
        ((mem_polySourceTransitions A p R _).mpr ⟨t, old, e, β, M, read, rfl⟩))
      have outputParent := kept.transitions j hold t ht before new
      have raw := polyTransitionSource_parent_mem A t.sign p t.band t.prefixValues t.budget
        read (Finset.mem_singleton_self β)
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨(t.sign, ⟨t.band.castSucc, t.prefixValues⟩), outputParent, Finset.mem_image_of_mem _ raw⟩)
  · intro j hold u used before
    rcases List.mem_append.mp used with original | generated
    · exact List.mem_append_left _ (kept.earlierTransitions j hold u original before)
    · obtain ⟨t, ht, e, β, M, read, rfl⟩ := (mem_polySourceTransitions A p Q u).mp generated
      exact List.mem_append_right _ ((mem_polySourceTransitions A p R _).mpr
        ⟨t, kept.earlierTransitions j hold t ht before, e, β, M, read, rfl⟩)

#print axioms polyTransitionSource_parent_mem
#print axioms polySourceRequest_heldItemsCovered

/-- Include the source children of every recursive sub-expression budget,
after taking all finite product fibers at the requested prefixes.
Source: 04-calculus.tex:280–304. -/
def polySourceGaps {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s)
    (R : PacketRequest m n k b) : List ℝ :=
  R.transitions.flatMap fun t =>
    (polyTransitionSources A t.sign p t.band t.prefixValues t.budget).flatMap fun q =>
      transitionSourceGaps (polyRawFamily A q.1).tree
        [⟨t.sign, t.band, q.2.1, q.2.2⟩]

/-- A common positive gap for the finite polynomial source request.
Source: 04-calculus.tex:299–304; 03-separation.tex:142–147. -/
def polySourceMargin {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s)
    (R : PacketRequest m n k b) : ℝ :=
  positiveSourceGapMargin (polySourceGaps A p R)

end Hilbert16.PacketCalculus
