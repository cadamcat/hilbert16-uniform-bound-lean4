import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.GrowthLabels
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.NormalTails
import Hilbert16.OwningSymbols.RequestUnion
import Hilbert16.OwningSymbols.Tails
import Hilbert16.OwningSymbols.WordsItemsKept
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.PacketCalculus.RawProductTree
import Hilbert16.PacketCalculus.SourceRequirements
/-!
# Factor requests of a product of tails

At an output label `⟨d, μ⟩` the raw of a product of two tail atlases is the finite
sum over the raw product fiber: the reachable prefix pairs `(λ, ν)` with
`λ + ν = μ`. A request to the product therefore asks the left factor for the
labels `⟨d, λ⟩` and the right factor for `⟨d, ν⟩` of these fibers, with the same
uses. Transition parents and children are used on the owning fringe. For
each output transition of budget `M`, the factor transitions at the fiber prefixes
with budget `max 0 M + 1` lowered by the negative part of the other factor's lowest
child exponent, so that the remainder products and the retained products are paid
(as for packet polynomials, `polyTransitionSources`).
Source: 04-calculus.tex:245–313.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The raw product fiber of two atlases at an output prefix. -/
abbrev prodFiber (V₁ V₂ : PacketAtlas Tag F n b) (sign : Bool) (d : Fin (m + 1))
    (μ : Space d.val) : Finset (Space d.val × Space d.val) :=
  rawProductFiberFinset V₁.coefficientFamily V₂.coefficientFamily sign d μ

/-- The next level after a band. -/
def nextLevel (j : Fin m) : Fin (m + 1) := ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩

/-- The budget of a factor transition at one fiber pair of an output transition:
one more than the output budget, lowered by the other factor's lowest child.
Source: 04-calculus.tex:288–304. -/
def factorBudget (V₁ V₂ : PacketAtlas Tag F n b) (left : Bool) (t : TransitionRequest m)
    (q : Space t.band.val × Space t.band.val) : ℝ :=
  max 0 t.budget - min 0 (if left then childLowerBound V₂.tree t.sign t.band q.2
    else childLowerBound V₁.tree t.sign t.band q.1) + 1

/-- The children of a factor's source truncation at its transition budget: every
child a factor transition can retain (`truncation_terms`), fixed by the trees before
any family. Source: 04-calculus.tex:288–304. -/
def factorSourceChildren (V₁ V₂ : PacketAtlas Tag F n b) (left : Bool) (t : TransitionRequest m)
    (q : Space t.band.val × Space t.band.val) : Finset ℝ :=
  (sourcePrefixTruncation (if left then V₁.tree else V₂.tree) t.sign t.band
    (if left then q.1 else q.2) (factorBudget V₁ V₂ left t q)).terms

/-- The factor parent is read on the fringe of the output transition. -/
def factorTransitionParentUse (left : Bool) (t : TransitionRequest m)
    (q : Space t.band.val × Space t.band.val) : PacketDomainUse m :=
  ⟨t.sign, ⟨t.band.castSucc, if left then q.1 else q.2⟩, none, t.band, .fringe⟩

/-- The parents of the factor transitions and the children of both cuts are
read on the owning fringe. -/
def factorTransitionUses (V₁ V₂ : PacketAtlas Tag F n b) (left : Bool)
    (R : PacketRequest m n k b) : List (PacketDomainUse m) :=
  (R.transitions.flatMap fun t =>
    (sourcePrefixTruncation (rawProductTree V₁.tree V₂.tree) t.sign t.band t.prefixValues
      t.budget).terms.toList.flatMap fun a =>
      (prodFiber V₁ V₂ t.sign (nextLevel t.band) (Fin.snoc t.prefixValues a)).toList.map fun q =>
        ⟨t.sign, ⟨nextLevel t.band, if left then q.1 else q.2⟩, none, t.band, .fringe⟩) ++
  R.transitions.flatMap fun t =>
    (prodFiber V₁ V₂ t.sign t.band.castSucc t.prefixValues).toList.flatMap fun q =>
      factorTransitionParentUse left t q ::
        (factorSourceChildren V₁ V₂ left t q).toList.map fun a =>
          ⟨t.sign, ⟨nextLevel t.band, Fin.snoc (if left then q.1 else q.2) a⟩, none, t.band, .fringe⟩

open Classical in
/-- Indices for the ordinary room cut at the parents and children on one side. -/
def factorTransitionLabels (V₁ V₂ : PacketAtlas Tag F n b) (left : Bool)
    (R : PacketRequest m n k b) : Finset (Bool × PacketLabel m) :=
  (R.transitions.flatMap fun t =>
    ((prodFiber V₁ V₂ t.sign t.band.castSucc t.prefixValues).toList.map fun q =>
      (t.sign, (⟨t.band.castSucc, if left then q.1 else q.2⟩ : PacketLabel m))) ++
    ((sourcePrefixTruncation (rawProductTree V₁.tree V₂.tree) t.sign t.band t.prefixValues
      t.budget).terms.toList.flatMap fun a =>
      (prodFiber V₁ V₂ t.sign (nextLevel t.band) (Fin.snoc t.prefixValues a)).toList.map fun q =>
        (t.sign, (⟨nextLevel t.band, if left then q.1 else q.2⟩ : PacketLabel m))) ++
    (prodFiber V₁ V₂ t.sign t.band.castSucc t.prefixValues).toList.flatMap fun q =>
      (factorSourceChildren V₁ V₂ left t q).toList.map fun a =>
        (t.sign, (⟨nextLevel t.band, Fin.snoc (if left then q.1 else q.2) a⟩ : PacketLabel m))).toFinset

open Classical in
/-- The factors of the labels explicitly listed in the product request. -/
def factorListedLabels (V₁ V₂ : PacketAtlas Tag F n b) (left : Bool)
    (R : PacketRequest m n k b) : Finset (Bool × PacketLabel m) :=
  R.labels.biUnion fun x =>
    (prodFiber V₁ V₂ x.1 x.2.1 x.2.2).image fun q =>
      (x.1, (⟨x.2.1, if left then q.1 else q.2⟩ : PacketLabel m))

/-- The finite indices used to fit one factor's ordinary room. -/
def factorCutLabels (V₁ V₂ : PacketAtlas Tag F n b) (left : Bool)
    (p : Fin m) (π : Space p.val) (R : PacketRequest m n k b) : Finset (Bool × PacketLabel m) :=
  let indices := factorListedLabels V₁ V₂ left R ∪ factorTransitionLabels V₁ V₂ left R
  (tailRequested p π { R with labels := indices }).labels

open Classical in
/-- The factor request of a product request, on one side. -/
def factorRequest (V₁ V₂ : PacketAtlas Tag F n b) (left : Bool) (R : PacketRequest m n k b) :
    PacketRequest m n k b :=
  { R with
    labels := factorListedLabels V₁ V₂ left R
    domainUses := (R.domainUses.flatMap fun u =>
        match u.backgroundNode with
        | none => (prodFiber V₁ V₂ u.sign u.label.1 u.label.2).toList.map fun q =>
            { u with label := ⟨u.label.1, if left then q.1 else q.2⟩ }
        | some _ => [u]) ++ factorTransitionUses V₁ V₂ left R
    transitions := R.transitions.flatMap fun t =>
      (prodFiber V₁ V₂ t.sign t.band.castSucc t.prefixValues).toList.map fun q =>
        ⟨t.sign, t.band, if left then q.1 else q.2,
          max 0 t.budget - min 0 (if left then childLowerBound V₂.tree t.sign t.band q.2
            else childLowerBound V₁.tree t.sign t.band q.1) + 1⟩ }

/-- Each factor transition reads its parent on the owning fringe.
Source: 03-separation.tex:132–147; 04-calculus.tex:288–304. -/
theorem factorTransitionParentUse_mem (V₁ V₂ : PacketAtlas Tag F n b) (left : Bool)
    {R : PacketRequest m n k b} {t : TransitionRequest m} (ht : t ∈ R.transitions)
    {q : Space t.band.val × Space t.band.val}
    (hq : q ∈ prodFiber V₁ V₂ t.sign t.band.castSucc t.prefixValues) :
    factorTransitionParentUse left t q ∈ (factorRequest V₁ V₂ left R).domainUses := by
  apply List.mem_append_right
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨t, ht,
    List.mem_flatMap.mpr ⟨q, Finset.mem_toList.mpr hq, List.mem_cons_self⟩⟩

/-- Factor demands preserve prior coverage at each held join. A fresh entering
transition uses the factor of an already listed output parent.
Source: 03-separation.tex:132–147; 04-calculus.tex:288–304. -/
theorem factorRequest_heldDemandsKept (V₁ V₂ : PacketAtlas Tag F n b) (left : Bool)
    {R Q : PacketRequest m n k b} (kept : WordsItemsKept R Q) :
    WordsItemsKept (factorRequest V₁ V₂ left R) (factorRequest V₁ V₂ left Q) := by
  classical
  refine ⟨kept.1, ?_, ?_, kept.2.normalizations, ?_, ?_⟩
  · intro j hj l mem touches
    simp only [factorRequest, factorListedLabels, Finset.mem_biUnion, Finset.mem_image] at mem ⊢
    obtain ⟨x, hx, q, hq, rfl⟩ := mem
    exact ⟨x, kept.2.labels j hj x hx touches, q, hq, rfl⟩
  · intro j hj u mem touches
    simp only [factorRequest, List.mem_append] at mem ⊢
    rcases mem with mapped | children
    · obtain ⟨v, hv, mapped⟩ := List.mem_flatMap.mp mapped
      have before : v.owner ≤ j ∨ (v.owner.val = j.val + 1 ∧ v.region = .band) := by
        cases node : v.backgroundNode with
        | none =>
          simp only [node, List.mem_map] at mapped
          obtain ⟨q, _, rfl⟩ := mapped
          exact touches
        | some l =>
          simp only [node, List.mem_singleton] at mapped
          subst u
          exact touches
      exact Or.inl (List.mem_flatMap.mpr ⟨v, kept.2.uses j hj v hv before, mapped⟩)
    · right
      simp only [factorTransitionUses, List.mem_append, List.mem_flatMap, List.mem_map] at children ⊢
      rcases children with ⟨t, ht, a, ha, q, hq, rfl⟩ | ⟨t, ht, q, hq, used⟩
      · have before : t.band ≤ j := by
          rcases touches with earlier | ⟨_, region⟩
          · exact earlier
          · cases region
        exact Or.inl ⟨t, kept.2.earlierTransitions j hj t ht before, a, ha, q, hq, rfl⟩
      · have before : t.band ≤ j := by
          have owner : u.owner = t.band ∧ u.region = .fringe := by
            rcases List.mem_cons.mp used with rfl | child
            · exact ⟨rfl, rfl⟩
            · obtain ⟨a, _, rfl⟩ := List.mem_map.mp child
              exact ⟨rfl, rfl⟩
          rcases touches with earlier | ⟨_, region⟩
          · exact owner.1 ▸ earlier
          · rw [owner.2] at region
            cases region
        exact Or.inr ⟨t, kept.2.earlierTransitions j hj t ht before, q, hq, used⟩
  · intro j hj t mem touches fresh
    simp only [factorRequest, List.mem_flatMap, List.mem_map] at mem fresh
    obtain ⟨old, mem, q, hq, rfl⟩ := mem
    have unpaid : old ∉ R.transitions := fun listed => fresh ⟨old, listed, q, hq, rfl⟩
    simp only [factorRequest, factorListedLabels, Finset.mem_biUnion, Finset.mem_image]
    exact ⟨(old.sign, ⟨old.band.castSucc, old.prefixValues⟩),
      kept.2.transitions j hj old mem touches unpaid, q, Finset.mem_toList.mp hq, rfl⟩
  · intro j hj t mem before
    simp only [factorRequest, List.mem_flatMap, List.mem_map] at mem ⊢
    obtain ⟨old, mem, q, hq, rfl⟩ := mem
    exact ⟨old, kept.2.earlierTransitions j hj old mem before, q, hq, rfl⟩

#print axioms factorRequest_heldDemandsKept

/-- A size bound for the fibers and words of a request: it bounds the logarithm of
the number of Leibniz terms of the product raws at all label occurrences.
Source: 03-separation.tex:91–112 and 04-calculus.tex:101–127,245–313. -/
def prodGrowthExtra (V₁ V₂ : PacketAtlas Tag F n b) (L : PacketRequest m n k b) : ℝ :=
  ((tailGrowthLabels L).sum fun x => ((prodFiber V₁ V₂ x.1 x.2.1 x.2.2).card : ℝ)) +
    ((L.derivatives.sup List.length : ℕ) : ℝ) + 1

end Hilbert16.OwningSymbols
