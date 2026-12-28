import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.SourceMargins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.SolvedBackgroundDomains
import Hilbert16.ExponentialMonomial.Core
import Hilbert16.ExponentialMonomial.DisplayedAtlas
import Hilbert16.ExponentialMonomial.DisplayedTail
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.OrdinaryPacketPackages.Pending.PlannedBackgroundTerms
import Hilbert16.PacketCalculus.CanonicalRoom
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.RoomCut
import Hilbert16.Retest.FormalArray
/-!
# Items of the displayed source request

The base items that the displayed preparation generates from the items of a request (the parents
and children of its transitions, their background children, the zero prefixes, the own-band uses
and the Taylor-factor uses), and the itemwise cut of its room. They read the original packet and
the displayed tree only, so the displayed core can list, item by item, the base domains they use.
Source: 04-calculus.tex:315–354; 03-separation.tex:91–98,1146–1162.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Set

variable {m n k : ℕ} {b : Space n}

section

open Classical

/-- Ordinary domain required by a terminal use: its main-packet or
background-atlas coefficient domain. Nonterminal uses impose no terminal domain. -/
def displayedTerminalUseDomain {Tag : Type} (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (u : PacketDomainUse m) : Set (ComplexSpace n) :=
  match u.backgroundNode with
  | some l =>
      if h : u.label.1.val = m then
        ((C.backgroundAtlas l).coefficient u.sign (castLeaf u.label h)).domain
      else Set.univ
  | none =>
      if h : u.label.1.val = m then
        (displayedCoeff F C γ scaleCoeff scaleRep u.sign (castLeaf u.label h)).domain
      else Set.univ

theorem displayedTerminalUseDomain_open {Tag : Type} (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (u : PacketDomainUse m) :
    IsOpen (displayedTerminalUseDomain F C γ scaleCoeff scaleRep u) := by
  unfold displayedTerminalUseDomain
  cases u.backgroundNode with
  | some l =>
      change IsOpen (if h : u.label.1.val = m then
        ((C.backgroundAtlas l).coefficient u.sign (castLeaf u.label h)).domain else Set.univ)
      by_cases h : u.label.1.val = m
      · rw [dite_eq_left h]
        exact ((C.backgroundAtlas l).coefficient u.sign (castLeaf u.label h)).domain_open
      · rw [dite_eq_right h]
        exact isOpen_univ
  | none =>
      by_cases h : u.label.1.val = m
      · rw [dite_eq_left h]
        exact (displayedCoeff F C γ scaleCoeff scaleRep u.sign (castLeaf u.label h)).domain_open
      · rw [dite_eq_right h]
        exact isOpen_univ

theorem contains_germ_displayedTerminalUseDomain {Tag : Type} (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (u : PacketDomainUse m) :
    (fun j => (b j : ℂ)) ∈ displayedTerminalUseDomain F C γ scaleCoeff scaleRep u := by
  unfold displayedTerminalUseDomain
  cases u.backgroundNode with
  | some l =>
      change (fun j => (b j : ℂ)) ∈ (if h : u.label.1.val = m then
        ((C.backgroundAtlas l).coefficient u.sign (castLeaf u.label h)).domain else Set.univ)
      by_cases h : u.label.1.val = m
      · rw [dite_eq_left h]
        exact ((C.backgroundAtlas l).coefficient u.sign (castLeaf u.label h)).contains_germ
      · rw [dite_eq_right h]
        exact Set.mem_univ _
  | none =>
      by_cases h : u.label.1.val = m
      · rw [dite_eq_left h]
        exact (displayedCoeff F C γ scaleCoeff scaleRep u.sign (castLeaf u.label h)).contains_germ
      · rw [dite_eq_right h]
        exact Set.mem_univ _

/-- Finite intersection of ordinary terminal domains across a list of domain uses. -/
def displayedTerminalUsesDomain {Tag : Type} (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i)) :
    List (PacketDomainUse m) → Set (ComplexSpace n)
  | [] => Set.univ
  | u :: us =>
      displayedTerminalUseDomain F C γ scaleCoeff scaleRep u ∩
        displayedTerminalUsesDomain F C γ scaleCoeff scaleRep us

theorem displayedTerminalUsesDomain_open {Tag : Type} (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (us : List (PacketDomainUse m)) :
    IsOpen (displayedTerminalUsesDomain F C γ scaleCoeff scaleRep us) := by
  induction us with
  | nil => exact isOpen_univ
  | cons u us ih =>
      exact (displayedTerminalUseDomain_open F C γ scaleCoeff scaleRep u).inter ih

theorem contains_germ_displayedTerminalUsesDomain {Tag : Type} (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (us : List (PacketDomainUse m)) :
    (fun j => (b j : ℂ)) ∈ displayedTerminalUsesDomain F C γ scaleCoeff scaleRep us := by
  induction us with
  | nil => exact Set.mem_univ _
  | cons u us ih =>
      exact ⟨contains_germ_displayedTerminalUseDomain F C γ scaleCoeff scaleRep u, ih⟩

theorem displayedTerminalUsesDomain_subset_of_mem {Tag : Type} (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {u : PacketDomainUse m} {us : List (PacketDomainUse m)} (hu : u ∈ us) :
    displayedTerminalUsesDomain F C γ scaleCoeff scaleRep us ⊆
      displayedTerminalUseDomain F C γ scaleCoeff scaleRep u := by
  induction us with
  | nil => cases hu
  | cons v vs ih =>
      rcases List.mem_cons.mp hu with rfl | hmem
      · exact Set.inter_subset_left
      · exact Set.Subset.trans Set.inter_subset_right (ih hmem)

/-- The parent and the truncation children of one requested transition. -/
def transitionUses {Tag : Type} (F : FlagSignature m k) (C : PacketCore Tag F n b)
    (γ : Space m) (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (t : TransitionRequest m) : List (PacketDomainUse m) :=
  PacketDomainUse.mk (t.sign) (⟨t.band.castSucc, t.prefixValues⟩) (none) (t.band) (PacketRegion.band) ::
  (sourcePrefixTruncation (displayedPacketTree F C γ scaleCoeff) t.sign t.band t.prefixValues
      t.budget).terms.toList.map fun a =>
    PacketDomainUse.mk (t.sign) (PacketLabel.child t.band t.prefixValues a) (none) (t.band) (PacketRegion.fringe)

/-- The zero-prefix background children and actual Taylor-factor children
read on this transition's fringe. Source: 04-calculus.tex:292–306,315–354. -/
def backgroundTransitionUses {Tag : Type} {F : FlagSignature m k} (C : PacketCore Tag F n b)
    (γ : Space m) (t : TransitionRequest m) : List (PacketDomainUse m) :=
  ((List.finRange m).flatMap fun l =>
      (sourcePrefixTruncation (C.backgroundAtlas l).tree t.sign t.band 0 t.budget).terms.toList.map
        fun a => ⟨t.sign, PacketLabel.child t.band 0 a, some l, t.band, .fringe⟩) ++
  (termFactors (displayedTerms C γ t.sign t.band t.prefixValues)).toList.flatMap fun f =>
    (sourcePrefixTruncation (C.backgroundAtlas f.1).tree t.sign t.band f.2 t.budget).terms.toList.map
      fun a => ⟨t.sign, PacketLabel.child t.band f.2 a, some f.1, t.band, .fringe⟩

/-- The fixed room domains of the terminal zero coefficients of the atlas. -/
def terminalBackgroundUses {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) : List (PacketDomainUse m) :=
  (List.finRange m).flatMap fun l => [true, false].map fun sign =>
    ⟨sign, PacketLabel.leaf m 0, some l, C.firstBand, .band⟩

/-- How much deeper than a requested transition the base data are needed: two
more than the largest child-cutoff shift of the displayed terms at its prefix.
A term whose exponents can be negative keeps its background-atlas children
beyond the child cutoff (`coreKidShift`), so the base expansions of its
factors and background increments must reach that depth.
Source: 04-calculus.tex:292–303 ("choose the finite truncations deep enough"). -/
def displayedTransitionDepth {Tag : Type} {F : FlagSignature m k} (C : PacketCore Tag F n b)
    (γ : Space m) (t : TransitionRequest m) : ℝ :=
  2 + ((displayedTerms C γ t.sign t.band t.prefixValues).map
    (coreKidShift C t.sign t.band.val t.band.isLt)).foldr max 0

/-- The current backgrounds and the actual Taylor factors require the
same deep budget at their own prefixes. These transitions are added once
for the original parent, after its finite factor list has been fixed.
Source: 03-separation.tex:132–147 and 04-calculus.tex:141–158,291–306,315–346. -/
def displayedFactorTransitions {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (γ : Space m) (t : TransitionRequest m) :
    List (TransitionRequest m) :=
  let budget := max 0 t.budget + displayedTransitionDepth C γ t
  ⟨t.sign, t.band, 0, budget⟩ ::
    (termFactors (displayedTerms C γ t.sign t.band t.prefixValues)).toList.map
      fun f => ⟨t.sign, t.band, f.2, budget⟩

/-- The requested transitions, each also at its deepened budget
`max 0 budget + displayedTransitionDepth`. -/
def displayedSourceTransitions {Tag : Type} {F : FlagSignature m k} (C : PacketCore Tag F n b)
    (γ : Space m) (R : PacketRequest m n k b) : List (TransitionRequest m) :=
  R.transitions ++ R.transitions.map fun t =>
    { t with budget := max 0 t.budget + displayedTransitionDepth C γ t }

theorem displayedSourceTransitions_mono {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (γ : Space m) {L R : PacketRequest m n k b}
    (h : ∀ t ∈ L.transitions, t ∈ R.transitions) :
    ∀ t ∈ displayedSourceTransitions C γ L, t ∈ displayedSourceTransitions C γ R := by
  intro t ht
  rcases List.mem_append.mp ht with ht | ht
  · exact List.mem_append_left _ (h t ht)
  · obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
    exact List.mem_append_right _ (List.mem_map.mpr ⟨t₀, h t₀ ht₀, rfl⟩)

/-- The zero prefixes of every band. -/
def zeroPrefixUses (m : ℕ) : List (PacketDomainUse m) :=
  [true, false].flatMap fun sign => (List.finRange m).map fun j =>
    PacketDomainUse.mk (sign) (⟨j.castSucc, 0⟩) (none) (j) (PacketRegion.band)

/-- The uses demanded directly by a request. -/
def displayedBaseUses {Tag : Type} (F : FlagSignature m k) (C : PacketCore Tag F n b)
    (γ : Space m) (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (R : PacketRequest m n k b) : List (PacketDomainUse m) :=
  R.domainUses ++ R.transitions.flatMap (transitionUses F C γ scaleCoeff) ++
    (displayedSourceTransitions C γ R).flatMap (backgroundTransitionUses C γ) ++ zeroPrefixUses m

/-- The same use on its own band room. -/
def ownBandUses (us : List (PacketDomainUse m)) : List (PacketDomainUse m) :=
  us.flatMap fun u => if h : u.label.1.val < m then
    [PacketDomainUse.mk (u.sign) (u.label) (u.backgroundNode) (⟨u.label.1.val, h⟩) (PacketRegion.band)] else []

/-- Base uses together with the own-band uses of the announced labels. -/
def displayedMainUses {Tag : Type} (F : FlagSignature m k) (C : PacketCore Tag F n b)
    (γ : Space m) (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (R : PacketRequest m n k b) : List (PacketDomainUse m) :=
  displayedBaseUses F C γ scaleCoeff R ++ R.mainBandUses

/-- Announced labels, the zero prefixes and the parents of the source transitions. -/
def displayedOutputLabels {Tag : Type} (F : FlagSignature m k) (C : PacketCore Tag F n b)
    (γ : Space m) (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (R : PacketRequest m n k b) : Finset (Bool × PacketLabel m) :=
  R.labels ∪ ((zeroPrefixUses m).map fun u => (u.sign, u.label)).toFinset ∪
    (R.transitions.map fun t => (t.sign, ⟨t.band.castSucc, t.prefixValues⟩)).toFinset

/-- Each displayed output label has a fixed list of native factor prefixes
on its own band. -/
def displayedNativeFactorLabels {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (γ : Space m) (x : Bool × PacketLabel m) : Finset (Bool × PacketLabel m) := by
  classical
  exact if h : x.2.1.val < m then
    (termFactors (displayedTerms C γ x.1 ⟨x.2.1.val, h⟩ x.2.2)).image
      (fun f => (x.1, ⟨x.2.1, f.2⟩))
  else ∅

theorem displayedNativeFactorLabels_sameBand {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (γ : Space m) {x y : Bool × PacketLabel m}
    (used : y ∈ displayedNativeFactorLabels C γ x) :
    y.1 = x.1 ∧ y.2.1 = x.2.1 := by
  classical
  unfold displayedNativeFactorLabels at used
  split_ifs at used
  · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp used
    exact ⟨rfl, rfl⟩
  · exact (Finset.notMem_empty _ used).elim

/-- The native source also lists the actual factor prefixes of each displayed
output label on the same band. Source: 03-separation.tex:132–147;
04-calculus.tex:141–158,291–306,315–346. -/
def displayedSourceLabels {Tag : Type} (F : FlagSignature m k) (C : PacketCore Tag F n b)
    (γ : Space m) (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (R : PacketRequest m n k b) : Finset (Bool × PacketLabel m) :=
  displayedOutputLabels F C γ scaleCoeff R ∪
    (displayedOutputLabels F C γ scaleCoeff R).biUnion (displayedNativeFactorLabels C γ)

/-- Every announced output label is also announced in the native source. -/
theorem displayedOutputLabels_subset_sourceLabels {Tag : Type} (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (R : PacketRequest m n k b) :
    displayedOutputLabels F C γ scaleCoeff R ⊆ displayedSourceLabels F C γ scaleCoeff R :=
  Finset.subset_union_left

section NativeFactorLabels

variable {Tag : Type} {F : FlagSignature m k}
  (C : PacketCore Tag F n b) (γ : Space m)
  (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
  {R : PacketRequest m n k b}

/-- Listing a displayed transition parent also lists each actual factor parent
at the same band, independently of the transition budget. -/
theorem displayedNativeFactorLabel_mem {sign : Bool} {j : Fin m} {α : Space j.val}
    (parent : (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) ∈ displayedOutputLabels F C γ scaleCoeff R)
    {f : Fin m × Space j.val}
    (factor : f ∈ termFactors (displayedTerms C γ sign j α)) :
    (sign, ⟨j.castSucc, f.2⟩) ∈ displayedSourceLabels F C γ scaleCoeff R := by
  classical
  apply Finset.mem_union_right
  refine Finset.mem_biUnion.mpr ⟨_, parent, ?_⟩
  unfold displayedNativeFactorLabels
  rw [dite_eq_left (show j.castSucc.val < m from j.isLt)]
  exact Finset.mem_image.mpr ⟨f, factor, rfl⟩

#print axioms displayedNativeFactorLabel_mem

end NativeFactorLabels

/-- Background-atlas uses of the Taylor factors of one label, and of every
current background, on the label's own band room. -/
def taylorFactorUses {Tag : Type} {F : FlagSignature m k} (C : PacketCore Tag F n b)
    (γ : Space m) (p : Bool × PacketLabel m) : List (PacketDomainUse m) :=
  if h : p.2.1.val < m then
    (termFactors (labelTerms C γ p.1 p.2.1.val h.le p.2.2)).toList.map (fun f =>
      PacketDomainUse.mk (p.1) (⟨p.2.1, f.2⟩) (some f.1) (⟨p.2.1.val, h⟩) (PacketRegion.band)) ++
    (List.finRange m).map fun l =>
      PacketDomainUse.mk (p.1) (⟨p.2.1, 0⟩) (some l) (⟨p.2.1.val, h⟩) (PacketRegion.band)
  else []

theorem taylorFactorUses_own {Tag : Type} {F : FlagSignature m k} (C : PacketCore Tag F n b)
    (γ : Space m) (p : Bool × PacketLabel m) {u : PacketDomainUse m}
    (hu : u ∈ taylorFactorUses C γ p) :
    u.owner.val = u.label.1.val ∧ u.region = .band := by
  unfold taylorFactorUses at hu
  split_ifs at hu with h
  · rcases List.mem_append.mp hu with hu | hu
    · obtain ⟨f, _, rfl⟩ := List.mem_map.mp hu
      exact ⟨rfl, rfl⟩
    · obtain ⟨l, _, rfl⟩ := List.mem_map.mp hu
      exact ⟨rfl, rfl⟩
  · cases hu

theorem taylorFactorUses_background {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (γ : Space m) (p : Bool × PacketLabel m) {u : PacketDomainUse m}
    (hu : u ∈ taylorFactorUses C γ p) : u.backgroundNode ≠ none := by
  unfold taylorFactorUses at hu
  split_ifs at hu with h
  · rcases List.mem_append.mp hu with hu | hu
    · obtain ⟨f, _, rfl⟩ := List.mem_map.mp hu
      simp
    · obtain ⟨l, _, rfl⟩ := List.mem_map.mp hu
      simp
  · cases hu

/-- The Taylor factors needed by a finite list of labels and occurrences.
A main occurrence contributes its signed label even if not separately listed.
Source: 03-separation.tex:91–147 and 04-calculus.tex:95–109,245–313,315–354. -/
def displayedFactorKeys (labels : Finset (Bool × PacketLabel m))
    (uses : List (PacketDomainUse m)) : List (Bool × PacketLabel m) :=
  labels.toList ++ ((uses.filter fun u => decide (u.backgroundNode = none)).map
    fun u => (u.sign, u.label))

/-- The finite list includes the label of every requested main occurrence.
Source: 03-separation.tex:91–147 and 04-calculus.tex:95–109. -/
theorem mem_displayedFactorKeys {L : PacketRequest m n k b}
    {sign : Bool} {α : PacketLabel m} (h : L.RequestedMainLabel sign α) :
    (sign, α) ∈ displayedFactorKeys L.labels L.domainUses := by
  rcases h with hl | ⟨v, hv, hb, rfl, rfl, _⟩
  · exact List.mem_append_left _ (Finset.mem_toList.mpr hl)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨v,
      List.mem_filter.mpr ⟨hv, by simpa using hb⟩, rfl⟩)

/-- A Taylor-factor read keeps the region and owner of the main occurrence. -/
def taylorFactorUsesAt {Tag : Type} {F : FlagSignature m k} (C : PacketCore Tag F n b)
    (γ : Space m) (v : PacketDomainUse m) : List (PacketDomainUse m) :=
  if v.backgroundNode = none then
    (taylorFactorUses C γ (v.sign, v.label)).map fun u =>
      { u with owner := v.owner, region := v.region }
  else []

/-- The factor keeps the actual owner and region of its source occurrence. -/
theorem taylorFactorUsesAt_sameOwner {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (γ : Space m) (v : PacketDomainUse m) {u : PacketDomainUse m}
    (mem : u ∈ taylorFactorUsesAt C γ v) :
    u.owner = v.owner ∧ u.region = v.region ∧ u.backgroundNode ≠ none := by
  unfold taylorFactorUsesAt at mem
  split_ifs at mem
  · obtain ⟨w, used, rfl⟩ := List.mem_map.mp mem
    exact ⟨rfl, rfl, taylorFactorUses_background C γ _ (u := w) used⟩
  · exact (List.not_mem_nil mem).elim

/-- The selected labels pay the factors read on their own band. -/
def taylorFactorSources {Tag : Type} (F : FlagSignature m k) (C : PacketCore Tag F n b)
    (γ : Space m) (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (R : PacketRequest m n k b) : List (Bool × PacketLabel m) :=
  (displayedOutputLabels F C γ scaleCoeff R).toList

/-- The announced labels pay the factors on their own bands. Each further
occurrence pays its factors on the region and owner where it is read. -/
def displayedSourceUses {Tag : Type} (F : FlagSignature m k) (C : PacketCore Tag F n b)
    (γ : Space m) (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (R : PacketRequest m n k b) : List (PacketDomainUse m) :=
  displayedMainUses F C γ scaleCoeff R ++
    ((taylorFactorSources F C γ scaleCoeff R).flatMap (taylorFactorUses C γ) ++
      (displayedMainUses F C γ scaleCoeff R).flatMap (taylorFactorUsesAt C γ) ++
      terminalBackgroundUses C)

theorem displayedTerminalUsesDomain_append_left {Tag : Type} (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (us vs : List (PacketDomainUse m)) :
    displayedTerminalUsesDomain F C γ scaleCoeff scaleRep (us ++ vs) ⊆
      displayedTerminalUsesDomain F C γ scaleCoeff scaleRep us := by
  induction us with
  | nil => exact fun _ _ => Set.mem_univ _
  | cons u us ih => exact fun z hz => ⟨hz.1, ih hz.2⟩

/-- A requested label read as a band use without background node, so that a
requested leaf label contributes its coefficient domain to the room. -/
def displayedLabelUse {Tag : Type} {F : FlagSignature m k} (C : PacketCore Tag F n b)
    (x : Bool × PacketLabel m) : PacketDomainUse m :=
  { sign := x.1, label := x.2, backgroundNode := none, owner := C.firstBand, region := .band }

/-- The source uses and the source labels of a request, for the ordinary room. -/
def displayedRoomUses {Tag : Type} (F : FlagSignature m k) (C : PacketCore Tag F n b)
    (γ : Space m) (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (R : PacketRequest m n k b) : List (PacketDomainUse m) :=
  displayedSourceUses F C γ scaleCoeff R ++
    (displayedOutputLabels F C γ scaleCoeff R).toList.map (displayedLabelUse C)

/-- The fixed original-domain neighbourhood used by every displayed room cut. -/
def displayedFixedRoomSet {Tag : Type} {F : FlagSignature m k} (C : PacketCore Tag F n b) :
    Set (ComplexSpace n) :=
  ((fun z : ComplexSpace n => fun j => (z j).re) ⁻¹' C.ordinaryDomain) ∩
    Metric.ball (fun j => (b j : ℂ)) 1

/-- A fixed radius for one generated terminal-use domain, independent of requests. -/
def displayedUseRadius {Tag : Type} (F : FlagSignature m k) (C : PacketCore Tag F n b)
    (γ : Space m) (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (u : PacketDomainUse m) : ℝ :=
  canonicalRadius b (displayedTerminalUseDomain F C γ scaleCoeff scaleRep u) / 4

/-- The minimum of the fixed original-domain radius and the generated-use radii. -/
def displayedRequestRadius {Tag : Type} (F : FlagSignature m k) (C : PacketCore Tag F n b)
    (γ : Space m) (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (R : PacketRequest m n k b) : ℝ :=
  ((displayedRoomUses F C γ scaleCoeff R).map
    (displayedUseRadius F C γ scaleCoeff scaleRep)).foldr min
      (canonicalRadius b (displayedFixedRoomSet C) / 4)

/-- Every factor in the finite minimum is positive, since its domain is an open
neighbourhood of the germ. Induct on the generated-use list, using
`canonicalRadius_pos` for its members and the fixed original-domain set.
Source: 03-separation.tex:91–98; 04-calculus.tex:46–77. -/
theorem displayedRequestRadius_pos {Tag : Type} (F : FlagSignature m k) (C : PacketCore Tag F n b)
    (γ : Space m) (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (R : PacketRequest m n k b) :
    0 < displayedRequestRadius F C γ scaleCoeff scaleRep R := by
  have hfixed : 0 < canonicalRadius b (displayedFixedRoomSet C) / 4 := by
    apply div_pos ?_ (by norm_num)
    apply canonicalRadius_pos
    · unfold displayedFixedRoomSet
      exact (C.ordinaryDomain_open.preimage
        (continuous_pi fun j => Complex.continuous_re.comp (continuous_apply j))).inter
        Metric.isOpen_ball
    · unfold displayedFixedRoomSet
      constructor
      · change (fun j => ((b j : ℂ).re)) ∈ C.ordinaryDomain
        convert C.ordinary_contains using 1
      · exact Metric.mem_ball_self one_pos
  have huse : ∀ u : PacketDomainUse m,
      0 < displayedUseRadius F C γ scaleCoeff scaleRep u := by
    intro u
    unfold displayedUseRadius
    apply div_pos
    · exact canonicalRadius_pos
        (displayedTerminalUseDomain_open F C γ scaleCoeff scaleRep u)
        (contains_germ_displayedTerminalUseDomain F C γ scaleCoeff scaleRep u)
    · norm_num
  have hfold : ∀ us : List (PacketDomainUse m),
      0 < (us.map (displayedUseRadius F C γ scaleCoeff scaleRep)).foldr min
        (canonicalRadius b (displayedFixedRoomSet C) / 4) := by
    intro us
    induction us with
    | nil => simpa using hfixed
    | cons u us ih =>
        simp only [List.map_cons, List.foldr_cons]
        exact lt_min (huse u) ih
  unfold displayedRequestRadius
  exact hfold (displayedRoomUses F C γ scaleCoeff R)

/-- The open set holding the displayed ordinary room: the real original
domain, the unit ball about the germ point, the terminal coefficient domains of
all source uses, and the larger room of the request. -/
def displayedRoomSet {Tag : Type} (F : FlagSignature m k) (C : PacketCore Tag F n b)
    (γ : Space m) (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (R : PacketRequest m n k b) : Set (ComplexSpace n) :=
  ((fun z : ComplexSpace n => fun j => (z j).re) ⁻¹' C.ordinaryDomain) ∩
    Metric.ball (fun j => (b j : ℂ)) 1 ∩
    displayedTerminalUsesDomain F C γ scaleCoeff scaleRep (displayedRoomUses F C γ scaleCoeff R) ∩
    R.ordinary.larger

theorem displayedRoomSet_open {Tag : Type} (F : FlagSignature m k) (C : PacketCore Tag F n b)
    (γ : Space m) (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (R : PacketRequest m n k b) : IsOpen (displayedRoomSet F C γ scaleCoeff scaleRep R) := by
  have hreal : Continuous (fun z : ComplexSpace n => fun j => (z j).re) :=
    continuous_pi fun j => Complex.continuous_re.comp (continuous_apply j)
  exact (((C.ordinaryDomain_open.preimage hreal).inter Metric.isOpen_ball).inter
    (displayedTerminalUsesDomain_open F C γ scaleCoeff scaleRep _)).inter R.ordinary.larger_open

theorem germ_mem_displayedRoomSet {Tag : Type} (F : FlagSignature m k) (C : PacketCore Tag F n b)
    (γ : Space m) (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (R : PacketRequest m n k b) :
    (fun j => (b j : ℂ)) ∈ displayedRoomSet F C γ scaleCoeff scaleRep R := by
  refine ⟨⟨⟨?_, Metric.mem_ball_self one_pos⟩,
    contains_germ_displayedTerminalUsesDomain F C γ scaleCoeff scaleRep _⟩,
    (Set.Subset.trans subset_closure R.ordinary.closure_inside) R.ordinary.contains_germ⟩
  simpa only [Set.mem_preimage, Complex.ofReal_re] using C.ordinary_contains

/-- The request room cut by fixed per-generated-use radii. -/
def displayedSourceRoom {Tag : Type} (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (R : PacketRequest m n k b) : OrdinaryRoom n b :=
  ordinaryRoomCut R.ordinary (displayedRequestRadius F C γ scaleCoeff scaleRep R)
    (displayedRequestRadius_pos F C γ scaleCoeff scaleRep R)

private theorem displayedMin_le_init {α : Type} (f : α → ℝ) (a : ℝ) :
    ∀ l : List α, (l.map f).foldr min a ≤ a
  | [] => le_rfl
  | u :: l => by
      rw [List.map_cons, List.foldr_cons]
      exact (min_le_right _ _).trans (displayedMin_le_init f a l)

/-- The finite minimum of a list of radii lies below each radius of the list. -/
private theorem displayedMin_le_mem {α : Type} (f : α → ℝ) (a : ℝ) (x : α) :
    ∀ l : List α, x ∈ l → (l.map f).foldr min a ≤ f x
  | [], hx => by cases hx
  | u :: l, hx => by
      rw [List.map_cons, List.foldr_cons]
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (displayedMin_le_mem f a x l hmem)

/-- The request radius is at most the quarter canonical radius of the fixed set. -/
private theorem displayedRequestRadius_le_fixed {Tag : Type} (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (R : PacketRequest m n k b) :
    displayedRequestRadius F C γ scaleCoeff scaleRep R ≤
      canonicalRadius b (displayedFixedRoomSet C) / 4 := by
  unfold displayedRequestRadius
  exact displayedMin_le_init _ _ _

/-- The request radius is at most the radius of each generated use. -/
private theorem displayedRequestRadius_le_use {Tag : Type} (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (R : PacketRequest m n k b) {u : PacketDomainUse m}
    (hu : u ∈ displayedRoomUses F C γ scaleCoeff R) :
    displayedRequestRadius F C γ scaleCoeff scaleRep R ≤
      displayedUseRadius F C γ scaleCoeff scaleRep u := by
  unfold displayedRequestRadius
  exact displayedMin_le_mem (displayedUseRadius F C γ scaleCoeff scaleRep) _ u _ hu

/-- A ball of radius `2 * ρ`, with `ρ` at most a quarter of the canonical radius
of an open set `S` about its germ point, lies in `S`. -/
private theorem ball_two_mul_subset_of_le_quarter {S : Set (ComplexSpace n)} (hS : IsOpen S)
    (hb : (fun j => (b j : ℂ)) ∈ S) {ρ : ℝ} (hρ : ρ ≤ canonicalRadius b S / 4) :
    Metric.ball (fun j => (b j : ℂ)) (2 * ρ) ⊆ S := by
  have hle : 2 * ρ ≤ canonicalRadius b S / 2 := by linarith
  exact (Metric.ball_subset_ball hle).trans (ball_half_canonicalRadius_subset hS hb)

/-- A point lying in every terminal use domain of a list lies in their intersection. -/
private theorem mem_displayedTerminalUsesDomain_of_forall {Tag : Type} (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (z : ComplexSpace n) (us : List (PacketDomainUse m)) :
    (∀ u ∈ us, z ∈ displayedTerminalUseDomain F C γ scaleCoeff scaleRep u) →
      z ∈ displayedTerminalUsesDomain F C γ scaleCoeff scaleRep us := by
  induction us with
  | nil => intro _; exact Set.mem_univ _
  | cons u us ih =>
      intro h
      exact ⟨h u (List.mem_cons.mpr (Or.inl rfl)),
        ih fun v hv => h v (List.mem_cons.mpr (Or.inr hv))⟩

/-- The fixed original-domain neighbourhood is open. -/
private theorem displayedFixedRoomSet_isOpen {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) : IsOpen (displayedFixedRoomSet C) := by
  have hreal : Continuous (fun z : ComplexSpace n => fun j => (z j).re) :=
    continuous_pi fun j => Complex.continuous_re.comp (continuous_apply j)
  exact (C.ordinaryDomain_open.preimage hreal).inter Metric.isOpen_ball

/-- The germ point lies in the fixed original-domain neighbourhood. -/
private theorem germ_mem_displayedFixedRoomSet {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) : (fun j => (b j : ℂ)) ∈ displayedFixedRoomSet C :=
  ⟨by simpa only [Set.mem_preimage, Complex.ofReal_re] using C.ordinary_contains,
    Metric.mem_ball_self one_pos⟩

theorem displayedSourceRoom_larger_subset {Tag : Type} (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (R : PacketRequest m n k b) :
    (displayedSourceRoom F C γ scaleCoeff scaleRep R).larger ⊆
      displayedRoomSet F C γ scaleCoeff scaleRep R := by
  intro z hz
  have hz' : z ∈ R.ordinary.larger ∩
      Metric.ball (fun j => (b j : ℂ)) (2 * displayedRequestRadius F C γ scaleCoeff scaleRep R) :=
    hz
  obtain ⟨hzR, hzball⟩ := hz'
  have hfixed : z ∈ displayedFixedRoomSet C :=
    ball_two_mul_subset_of_le_quarter (displayedFixedRoomSet_isOpen C)
      (germ_mem_displayedFixedRoomSet C)
      (displayedRequestRadius_le_fixed F C γ scaleCoeff scaleRep R) hzball
  have hTUD : z ∈ displayedTerminalUsesDomain F C γ scaleCoeff scaleRep
      (displayedRoomUses F C γ scaleCoeff R) := by
    refine mem_displayedTerminalUsesDomain_of_forall F C γ scaleCoeff scaleRep z _ ?_
    intro u hu
    exact ball_two_mul_subset_of_le_quarter
      (displayedTerminalUseDomain_open F C γ scaleCoeff scaleRep u)
      (contains_germ_displayedTerminalUseDomain F C γ scaleCoeff scaleRep u)
      (displayedRequestRadius_le_use F C γ scaleCoeff scaleRep R hu) hzball
  exact ⟨⟨⟨hfixed.1, hfixed.2⟩, hTUD⟩, hzR⟩

/-- A closed ball about the germ point of radius `3ρ` lies in every open set that
contains the germ point and whose canonical radius is at least `4ρ`: some
admissible radius exceeds three quarters of the canonical radius. -/

private theorem displayedClosedBall_subset_of_radius_le {S : Set (ComplexSpace n)}
    (hS : IsOpen S) (hb : (fun j => (b j : ℂ)) ∈ S) {ρ : ℝ}
    (hρ : ρ ≤ canonicalRadius b S / 4) :
    Metric.closedBall (fun j => (b j : ℂ)) (3 * ρ) ⊆ S := by
  have hpos := canonicalRadius_pos hS hb
  obtain ⟨r, hr, hlt⟩ := exists_lt_of_lt_csSup (admissibleRadii_nonempty hS hb)
    (show canonicalRadius b S * (3 / 4) < canonicalRadius b S by linarith)
  exact (Metric.closedBall_subset_ball (by linarith)).trans hr.2.2

/-- The minimum of a list of radii, with a base value, lies below the base value. -/
private theorem displayedRadius_foldr_min_le_base {α : Type} (f : α → ℝ) (base : ℝ) :
    ∀ L : List α, (L.map f).foldr min base ≤ base
  | [] => by simp
  | x :: L => by
      simp only [List.map_cons, List.foldr_cons]
      exact (min_le_right _ _).trans (displayedRadius_foldr_min_le_base f base L)

/-- The minimum of a list of radii, with a base value, lies below each listed radius. -/
private theorem displayedRadius_foldr_min_le_of_mem {α : Type} (f : α → ℝ) (base : ℝ)
    (a : α) : ∀ L : List α, a ∈ L → (L.map f).foldr min base ≤ f a
  | [], h => by cases h
  | x :: L, h => by
      simp only [List.map_cons, List.foldr_cons]
      rcases List.mem_cons.mp h with rfl | hL
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (displayedRadius_foldr_min_le_of_mem f base a L hL)

/-- The fixed original-domain set is open. -/
private theorem displayedFixedRoomSet_isOpen_compact {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) : IsOpen (displayedFixedRoomSet C) := by
  have hreal : Continuous (fun z : ComplexSpace n => fun j => (z j).re) :=
    continuous_pi fun j => Complex.continuous_re.comp (continuous_apply j)
  unfold displayedFixedRoomSet
  exact (C.ordinaryDomain_open.preimage hreal).inter Metric.isOpen_ball

/-- The germ point lies in the fixed original-domain set. -/
private theorem germ_mem_displayedFixedRoomSet_compact {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) : (fun j => (b j : ℂ)) ∈ displayedFixedRoomSet C := by
  unfold displayedFixedRoomSet
  refine ⟨?_, Metric.mem_ball_self one_pos⟩
  simpa only [Set.mem_preimage, Complex.ofReal_re] using C.ordinary_contains

/-- A set lying in every listed terminal-use domain lies in their finite intersection. -/
private theorem subset_displayedTerminalUsesDomain_of_forall {Tag : Type}
    (F : FlagSignature m k) (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (K : Set (ComplexSpace n)) (us : List (PacketDomainUse m)) :
    (∀ u ∈ us, K ⊆ displayedTerminalUseDomain F C γ scaleCoeff scaleRep u) →
      K ⊆ displayedTerminalUsesDomain F C γ scaleCoeff scaleRep us := by
  induction us with
  | nil => intro _ z _; exact Set.mem_univ _
  | cons u us ih =>
      intro h z hz
      exact ⟨h u (List.mem_cons.mpr (Or.inl rfl)) hz,
        ih (fun v hv => h v (List.mem_cons.mpr (Or.inr hv))) hz⟩

/-- The request radius lies below the fixed original-domain radius. -/
private theorem displayedRequestRadius_le_fixed_compact {Tag : Type} (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (R : PacketRequest m n k b) :
    displayedRequestRadius F C γ scaleCoeff scaleRep R ≤
      canonicalRadius b (displayedFixedRoomSet C) / 4 := by
  unfold displayedRequestRadius
  exact displayedRadius_foldr_min_le_base _ _ _

/-- The request radius lies below the radius of each listed generated use. -/
private theorem displayedRequestRadius_le_use_compact {Tag : Type} (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (R : PacketRequest m n k b) {u : PacketDomainUse m}
    (hu : u ∈ displayedRoomUses F C γ scaleCoeff R) :
    displayedRequestRadius F C γ scaleCoeff scaleRep R ≤
      canonicalRadius b (displayedTerminalUseDomain F C γ scaleCoeff scaleRep u) / 4 := by
  unfold displayedRequestRadius
  exact displayedRadius_foldr_min_le_of_mem _ _ u _ hu

/-- A compact set in all fixed and generated coefficient domains contains the
larger cut box. Use the closed ball of radius three times the request radius;
it need not lie in the request's larger box.
Source: 03-separation.tex:62–98; 04-calculus.tex:46–77,315–354. -/
theorem displayedSourceRoom_larger_subset_compact {Tag : Type} (F : FlagSignature m k) (C : PacketCore Tag F n b)
    (γ : Space m) (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (R : PacketRequest m n k b) :
    ∃ K : Set (ComplexSpace n), IsCompact K ∧
      K ⊆ displayedFixedRoomSet C ∩
        displayedTerminalUsesDomain F C γ scaleCoeff scaleRep
          (displayedRoomUses F C γ scaleCoeff R) ∧
      (displayedSourceRoom F C γ scaleCoeff scaleRep R).larger ⊆ K := by
  refine ⟨Metric.closedBall (fun j => (b j : ℂ))
      (3 * displayedRequestRadius F C γ scaleCoeff scaleRep R), isCompact_closedBall _ _, ?_, ?_⟩
  · refine Set.subset_inter
      (displayedClosedBall_subset_of_radius_le (displayedFixedRoomSet_isOpen_compact C)
        (germ_mem_displayedFixedRoomSet_compact C)
        (displayedRequestRadius_le_fixed_compact F C γ scaleCoeff scaleRep R)) ?_
    refine subset_displayedTerminalUsesDomain_of_forall F C γ scaleCoeff scaleRep _ _ ?_
    intro u hu
    exact displayedClosedBall_subset_of_radius_le
      (displayedTerminalUseDomain_open F C γ scaleCoeff scaleRep u)
      (contains_germ_displayedTerminalUseDomain F C γ scaleCoeff scaleRep u)
      (displayedRequestRadius_le_use_compact F C γ scaleCoeff scaleRep R hu)
  · intro z hz
    have hz' : z ∈ R.ordinary.larger ∩
        Metric.ball (fun j => (b j : ℂ)) (2 * displayedRequestRadius F C γ scaleCoeff scaleRep R) :=
      hz
    have hball : dist z (fun j => (b j : ℂ)) <
        2 * displayedRequestRadius F C γ scaleCoeff scaleRep R := hz'.2
    have h0 : 0 ≤ dist z (fun j => (b j : ℂ)) := dist_nonneg
    rw [Metric.mem_closedBall]
    linarith

theorem displayedSourceRoom_larger_subset_terminal {Tag : Type} (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (R : PacketRequest m n k b) :
    (displayedSourceRoom F C γ scaleCoeff scaleRep R).larger ⊆
      displayedTerminalUsesDomain F C γ scaleCoeff scaleRep
        (displayedSourceUses F C γ scaleCoeff R) :=
  fun _ hz => displayedTerminalUsesDomain_append_left F C γ scaleCoeff scaleRep _ _
    (displayedSourceRoom_larger_subset F C γ scaleCoeff scaleRep R hz).1.2


/-! ### Item lists of the displayed core

For each item of a request, the base domains that the displayed preparation uses through the base
items it generates from that item: for a base transition its window domains and the base core's
list, for a base label pair or use its terminal coefficient domain and the base core's list, for a
generated room use the ball of its fixed cut radius. The zero prefixes are generated by every
request, so they are never new.
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,315–354. -/

/-- A transition at its deepened budget, as `displayedSourceTransitions` requests it. -/
def displayedDeepened {Tag : Type} {F : FlagSignature m k} (C : PacketCore Tag F n b)
    (γ : Space m) (t : TransitionRequest m) : TransitionRequest m :=
  { t with budget := max 0 t.budget + displayedTransitionDepth C γ t }

/-- The main uses that the displayed preparation generates from one transition: its parent and
truncation children on the displayed tree and the background children at its budget and at its
deepened budget. -/
def displayedTransitionMainUses {Tag : Type} (F : FlagSignature m k) (C : PacketCore Tag F n b)
    (γ : Space m) (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (t : TransitionRequest m) : List (PacketDomainUse m) :=
  transitionUses F C γ scaleCoeff t ++ backgroundTransitionUses C γ t ++
    backgroundTransitionUses C γ (displayedDeepened C γ t)

/-- The ball of the fixed cut radius of one room use. -/
def displayedUseBall {Tag : Type} (F : FlagSignature m k) (C : PacketCore Tag F n b)
    (γ : Space m) (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (u : PacketDomainUse m) : Set (ComplexSpace n) :=
  Metric.ball (fun j => (b j : ℂ)) (displayedUseRadius F C γ scaleCoeff scaleRep u)

/-- The base domains of one Taylor-factor use: its base domains and the ball of its cut. -/
def displayedFactorUseDomains {Tag : Type} (F : FlagSignature m k) (C : PacketCore Tag F n b)
    (γ : Space m) (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (w : PacketDomainUse m) : List (Set (ComplexSpace n)) :=
  ItemDomainLists.baseUse C ItemDomainLists.empty w ++ [displayedUseBall F C γ scaleCoeff scaleRep w]

/-- The base domains and the Taylor-factor domains on the region of a use. -/
def displayedMainUseDomains {Tag : Type} (F : FlagSignature m k) (C : PacketCore Tag F n b)
    (γ : Space m) (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (v : PacketDomainUse m) : List (Set (ComplexSpace n)) :=
  displayedFactorUseDomains F C γ scaleCoeff scaleRep v ++
    ((taylorFactorUsesAt C γ v).flatMap (displayedFactorUseDomains F C γ scaleCoeff scaleRep) ++
      if v.backgroundNode = none then ItemDomainLists.baseLabel C ItemDomainLists.empty (v.sign, v.label)
      else [])

section GeneratedLabelDomains

variable {Tag : Type} {F : FlagSignature m k}
  (C : PacketCore Tag F n b) (γ : Space m)
  (scale : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
  (rep : ∀ sign j i, OrdinaryCoefficient n b (scale sign j i))

/-- The factor labels and the main band occurrence depend on the announced
label alone. Their base domains and room guards are all finite lists. -/
def displayedGeneratedLabelDomains (x : Bool × PacketLabel m) : List (Set (ComplexSpace n)) :=
  (displayedNativeFactorLabels C γ x).toList.flatMap C.labelDomains ++
    (ownBandUses [displayedLabelUse C x]).flatMap (displayedMainUseDomains F C γ scale rep)

/-- A fixed native factor contributes its listed base domains. -/
theorem displayedGeneratedLabelDomains_of_factor {x y : Bool × PacketLabel m}
    (factor : y ∈ displayedNativeFactorLabels C γ x) {U : Set (ComplexSpace n)}
    (listed : U ∈ C.labelDomains y) : U ∈ displayedGeneratedLabelDomains C γ scale rep x :=
  List.mem_append_left _ (List.mem_flatMap.mpr ⟨y, Finset.mem_toList.mpr factor, listed⟩)

/-- The announced main band use pays the domains associated with its occurrence. -/
theorem displayedGeneratedLabelDomains_of_use {x : Bool × PacketLabel m} {u : PacketDomainUse m}
    (used : u ∈ ownBandUses [displayedLabelUse C x]) {U : Set (ComplexSpace n)}
    (listed : U ∈ displayedMainUseDomains F C γ scale rep u) :
    U ∈ displayedGeneratedLabelDomains C γ scale rep x :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨u, used, listed⟩)

end GeneratedLabelDomains

/-- The base domains of one source label pair: its base domains, those of its Taylor-factor uses,
the ball of its cut as a label use, and the domains of the fixed items it generates. -/
def displayedLabelLists {Tag : Type} (F : FlagSignature m k) (C : PacketCore Tag F n b)
    (γ : Space m) (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (x : Bool × PacketLabel m) : List (Set (ComplexSpace n)) :=
  ItemDomainLists.baseLabel C ItemDomainLists.empty x ++
    (taylorFactorUses C γ x).flatMap (displayedFactorUseDomains F C γ scaleCoeff scaleRep) ++
    [displayedUseBall F C γ scaleCoeff scaleRep (displayedLabelUse C x)] ++
    displayedGeneratedLabelDomains C γ scaleCoeff scaleRep x

/-- Main terminal coefficient domains charged by the room guard for the
background children of this one fixed deepened transition.
Source: 03-separation.tex:91–98; 04-calculus.tex:299–306. -/
def displayedDeepBackgroundTerminalDomains {Tag : Type} (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (t : TransitionRequest m) : List (Set (ComplexSpace n)) :=
  (backgroundTransitionUses C γ (displayedDeepened C γ t)).flatMap fun u =>
    if h : u.label.1 = Fin.last m then
      [(displayedCoeff F C γ scaleCoeff scaleRep u.sign (u.label.terminalExponent h)).domain]
    else []

/-- The native background windows generated by one caller transition. -/
def displayedNativeTransitionBackgroundDomains {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (γ : Space m) (t : TransitionRequest m) : List (Set (ComplexSpace n)) :=
  Hilbert16.CleanRoom.Series.backgroundChildDomains C t ++
    Hilbert16.CleanRoom.Series.backgroundChildDomains C (displayedDeepened C γ t) ++
    (displayedFactorTransitions C γ t).flatMap (Hilbert16.CleanRoom.Series.backgroundChildDomains C)

/-- The list of a transition of the displayed core: the base lists of the transition and
its deepened copy, the lists of the main uses it generates, and the terminal coefficient domains
required by its deepened background children. Each factor prefix has its
own base transition domains at the same deep budget. The generated windows also list
terminal coefficient domains of their background atlases.
Source: 03-separation.tex:91–147,1146–1162 and 04-calculus.tex:291–306,315–346. -/
def displayedTransitionLists {Tag : Type} (F : FlagSignature m k) (C : PacketCore Tag F n b)
    (γ : Space m) (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (t : TransitionRequest m) : List (Set (ComplexSpace n)) :=
  ItemDomainLists.baseTransition C ItemDomainLists.empty t ++
    ItemDomainLists.baseTransition C ItemDomainLists.empty (displayedDeepened C γ t) ++
    (displayedTransitionMainUses F C γ scaleCoeff t).flatMap
      (displayedMainUseDomains F C γ scaleCoeff scaleRep) ++
    (displayedDeepBackgroundTerminalDomains F C γ scaleCoeff scaleRep t ++
      (displayedFactorTransitions C γ t).flatMap (ItemDomainLists.baseTransition C ItemDomainLists.empty) ++
      displayedNativeTransitionBackgroundDomains C γ t) ++
    displayedLabelLists F C γ scaleCoeff scaleRep (t.sign, ⟨t.band.castSucc, t.prefixValues⟩)

/-- The fixed room domains of a displayed source occurrence. -/
def displayedUseLists {Tag : Type} (F : FlagSignature m k) (C : PacketCore Tag F n b)
    (γ : Space m) (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (u : PacketDomainUse m) : List (Set (ComplexSpace n)) :=
  displayedMainUseDomains F C γ scaleCoeff scaleRep u

#print axioms taylorFactorUsesAt_sameOwner

end

end Hilbert16.ExponentialMonomial
