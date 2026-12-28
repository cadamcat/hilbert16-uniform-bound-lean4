import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.EvalSpec
import Hilbert16.IndependentDerivatives.RootPreparation
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.DerivTails
import Hilbert16.OwningSymbols.Pending.DerivRequests
import Hilbert16.OwningSymbols.Pending.TailBoundsRestrict
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.Tails
import Hilbert16.OwningSymbols.WordsItemsKept
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Root tails whose evaluations cover the owning fringes of the transitions

Source: 04-calculus.tex:93–109,101–127,356–402.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus
open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

open Classical in
private def fringeRequest (V : PacketAtlas Tag F n b) (R : PacketRequest m n k b) :
    PacketRequest m n k b :=
  { R with
    labels := R.labels ∪ (R.transitions.flatMap (transitionLabels V)).toFinset
    domainUses := R.domainUses ++ R.transitions.flatMap (transitionChildUses V) }

/-- The fringe request of requests of the same shape have the same shape. Source: 03-separation.tex:93–103; 04-calculus.tex:101–127,245–313. -/
private theorem fringeRequest_sameShape (V : PacketAtlas Tag F n b) {L L' : PacketRequest m n k b}
    (h : L.SameGrowthShape L') : (fringeRequest V L).SameGrowthShape (fringeRequest V L') := by
  rcases h with ⟨hl, hu, ht, hder⟩
  unfold fringeRequest PacketRequest.SameGrowthShape
  refine ⟨?_, ?_, ht, hder⟩
  · rw [hl, ht]
  · rw [hu, ht]

private theorem flatMap_mem_mono {α β : Type} {xs ys : List α}
    (hxy : ∀ x ∈ xs, x ∈ ys) (f : α → List β) :
    ∀ y ∈ xs.flatMap f, y ∈ ys.flatMap f := by
  intro y hy
  rcases List.mem_flatMap.mp hy with ⟨x, hx, hy⟩
  exact List.mem_flatMap.mpr ⟨x, hxy x hx, hy⟩

private theorem fringeRequest_transitionLabels_parent (V : PacketAtlas Tag F n b)
    (R : PacketRequest m n k b) {t : TransitionRequest m} (ht : t ∈ R.transitions) :
    (t.sign, (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m)) ∈
      (fringeRequest V R).labels := by
  classical
  unfold fringeRequest
  apply Finset.mem_union_right
  apply List.mem_toFinset.mpr
  apply List.mem_flatMap.mpr
  exact ⟨t, ht, by simp [transitionLabels]⟩

private theorem fringeRequest_transitionChildUse (V : PacketAtlas Tag F n b)
    (R : PacketRequest m n k b) {t : TransitionRequest m} (ht : t ∈ R.transitions)
    {a : ℝ} (ha : a ∈ (sourcePrefixTruncation V.tree t.sign t.band t.prefixValues t.budget).terms) :
    (⟨t.sign, PacketLabel.child t.band t.prefixValues a, none, t.band, .fringe⟩ :
      PacketDomainUse m) ∈ (fringeRequest V R).domainUses := by
  unfold fringeRequest
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨t, ht, ?_⟩
  rw [transitionChildUses]
  apply List.mem_map.mpr
  refine ⟨a, Finset.mem_toList.mpr ha, ?_⟩
  simp [PacketLabel.child, nextLevel]

private theorem transitionChildUse_guarded (V : PacketAtlas Tag F n b)
    {t : TransitionRequest m} {u : PacketDomainUse m} (hu : u ∈ transitionChildUses V t) :
    u.owner.val + 1 = u.label.1.val ∧ u.region = .fringe := by
  rw [transitionChildUses] at hu
  obtain ⟨_a, _, rfl⟩ := List.mem_map.mp hu
  exact ⟨rfl, rfl⟩

/-- The selected fringe preparation retains the parent of a new entering
transition. A nonterminal child paid at a held join has an earlier transition.
Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:291–313,356–402. -/
private theorem fringeRequest_heldItems (V : PacketAtlas Tag F n b)
    {L R : PacketRequest m n k b} (kept : HeldItemsCovered L R) :
    HeldItemsCovered (fringeRequest V L) (fringeRequest V R) := by
  classical
  refine ⟨?_, ?_, kept.normalizations, ?_, kept.earlierTransitions⟩
  · intro j joined x listed touches
    rcases Finset.mem_union.mp listed with asked | generated
    · exact Finset.mem_union_left _ (kept.labels j joined x asked touches)
    · obtain ⟨t, transition, label⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp generated)
      rcases (mem_transitionLabels V t x).mp label with rfl | ⟨a, _, nonterminal, rfl⟩
      · by_cases old : t ∈ L.transitions
        · exact fringeRequest_transitionLabels_parent V L old
        · have near : t.band.val ≤ j.val + 1 :=
            touches.resolve_right (Nat.ne_of_lt t.band.isLt)
          exact Finset.mem_union_left _ (kept.transitions j joined t transition near old)
      · have near : t.band.val + 1 ≤ j.val + 1 :=
          touches.resolve_right (Nat.ne_of_lt nonterminal)
        have old := kept.earlierTransitions j joined t transition
          (Fin.le_iff_val_le_val.mpr (Nat.le_of_succ_le_succ near))
        exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨t, old, label⟩))
  · intro j joined u used touches
    rcases List.mem_append.mp used with asked | generated
    · exact List.mem_append_left _ (kept.uses j joined u asked touches)
    · obtain ⟨t, transition, use⟩ := List.mem_flatMap.mp generated
      have earlier : t.band ≤ j := by
        unfold transitionChildUses at use
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp use
        exact touches.resolve_right (fun h => by cases h.2)
      exact List.mem_append_right _
        (List.mem_flatMap.mpr ⟨t, kept.earlierTransitions j joined t transition earlier, use⟩)
  · intro j joined t transition near fresh
    exact Finset.mem_union_left _ (kept.transitions j joined t transition near fresh)

private theorem fringeRequest_growthExtension {L R : PacketRequest m n k b}
    (V : PacketAtlas Tag F n b) (h : L.GrowthExtension R) :
    (fringeRequest V L).GrowthExtension (fringeRequest V R) := by
  classical
  rcases h.refines with ⟨hlab, hjoin, hder, huse, hside, heps, htrans, hnorm, hjet, htay,
    hback, hsmaller, hlarger⟩
  refine {
    refines := ?_
    retainedJoins := h.retainedJoins
    derivatives := h.derivatives
    maximumJoinEpsilon := h.maximumJoinEpsilon
    normalizations := h.normalizations
    jetOrder := h.jetOrder
    taylorOrder := h.taylorOrder
    backstep := h.backstep
    angularBufferPowers := h.angularBufferPowers
    safeIntervalLength := h.safeIntervalLength
    collarWindowConstant := h.collarWindowConstant }
  refine ⟨Finset.union_subset_union hlab ?_, hjoin, hder, ?_, hside, heps, ?_, hnorm,
    hjet, htay, hback, hsmaller, hlarger⟩
  · intro α hα
    rcases List.mem_toFinset.mp hα with hα
    exact List.mem_toFinset.mpr
      (flatMap_mem_mono htrans (fun t => transitionLabels V t) α hα)
  · intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact List.mem_append_left _ (huse u hu)
    · exact List.mem_append_right _ (flatMap_mem_mono htrans (transitionChildUses V) u hu)
  · exact htrans

/- Proof sketch. The `refines` part of `fringeRequest_growthExtension` just above, verbatim, from
`h : L.Refines R` in place of `h.refines` (fourteen conjuncts: the last, the requirement lists, is `h`'s, as
`fringeRequest` copies them). Source: 04-calculus.tex:101–127,157–158. -/
/-- The fringe request is monotone in the request. Source: 04-calculus.tex:101–127,157–158. -/
private theorem fringeRequest_mono {L R : PacketRequest m n k b}
    (V : PacketAtlas Tag F n b) (h : L.Refines R) :
    (fringeRequest V L).Refines (fringeRequest V R) := by
  classical
  rcases h with ⟨hlab, hjoin, hder, huse, hside, heps, htrans, hnorm, hjet, htay, hback, hsmaller,
    hlarger⟩
  refine ⟨Finset.union_subset_union hlab ?_, hjoin, hder, ?_, hside, heps, ?_, hnorm,
    hjet, htay, hback, hsmaller, hlarger⟩
  · intro α hα
    rcases List.mem_toFinset.mp hα with hα
    exact List.mem_toFinset.mpr
      (flatMap_mem_mono htrans (fun t => transitionLabels V t) α hα)
  · intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact List.mem_append_left _ (huse u hu)
    · exact List.mem_append_right _ (flatMap_mem_mono htrans (transitionChildUses V) u hu)
  · exact htrans

private theorem fringe_sourceTruncation_terms_mono (tree : PacketTree m n b)
    (sign : Bool) (band : Fin m) (α : Space band.val) {M M' : ℝ} (hMM' : M ≤ M') :
    (sourcePrefixTruncation tree sign band α M).terms ⊆
      (sourcePrefixTruncation tree sign band α M').terms := by
  intro a ha
  rw [(sourcePrefixTruncation tree sign band α M).exact_terms] at ha
  rw [(sourcePrefixTruncation tree sign band α M').exact_terms]
  refine ⟨ha.1, ?_⟩
  have hcut : (sourcePrefixTruncation tree sign band α M).cutoff ≤
      (sourcePrefixTruncation tree sign band α M').cutoff := by
    change max 0 M + 1 ≤ max 0 M' + 1
    gcongr
  exact lt_of_lt_of_le ha.2 hcut

private theorem transitionLabels_budget_mono (V : PacketAtlas Tag F n b)
    {t : TransitionRequest m} {B : ℝ} (hB : t.budget ≤ B) {x : Bool × PacketLabel m}
    (hx : x ∈ transitionLabels V t) : x ∈ transitionLabels V { t with budget := B } := by
  apply (mem_transitionLabels V { t with budget := B } x).mpr
  rcases (mem_transitionLabels V t x).mp hx with rfl | ⟨a, mem, below, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨a, fringe_sourceTruncation_terms_mono V.tree t.sign t.band t.prefixValues hB mem, below, rfl⟩

private theorem transitionChildUses_budget_mono (V : PacketAtlas Tag F n b)
    {t : TransitionRequest m} {B : ℝ} (hB : t.budget ≤ B) {u : PacketDomainUse m}
    (hu : u ∈ transitionChildUses V t) : u ∈ transitionChildUses V { t with budget := B } := by
  unfold transitionChildUses at hu ⊢
  rcases List.mem_map.mp hu with ⟨a, ha, rfl⟩
  apply List.mem_map.mpr
  refine ⟨a, ?_, rfl⟩
  exact Finset.mem_toList.mpr
    (fringe_sourceTruncation_terms_mono V.tree t.sign t.band t.prefixValues hB
      (Finset.mem_toList.mp ha))

private theorem labelTerminalDomains_nhds (C : PacketCore Tag F n b)
    (x : Bool × PacketLabel m) (U : Set (ComplexSpace n))
    (hU : U ∈ PacketRequest.labelTerminalDomains C x) :
    U ∈ 𝓝 (fun j => (b j : ℂ)) := by
  classical
  by_cases h : x.2.1 = Fin.last m
  · simp [PacketRequest.labelTerminalDomains, h] at hU
    rcases hU with rfl
    exact (C.coefficient x.1 (x.2.terminalExponent h)).domain_open.mem_nhds
      (C.coefficient x.1 (x.2.terminalExponent h)).contains_germ
  · simp [PacketRequest.labelTerminalDomains, h] at hU

private theorem transitionWindowDomains_nhds (C : PacketCore Tag F n b)
    (t : TransitionRequest m) (U : Set (ComplexSpace n))
    (hU : U ∈ PacketRequest.transitionWindowDomains C t) :
    U ∈ 𝓝 (fun j => (b j : ℂ)) := by
  classical
  unfold PacketRequest.transitionWindowDomains at hU
  split at hU
  · rename_i hfinite
    have hmem : U ∈ hfinite.toFinset := Finset.mem_toList.mp hU
    simp only [Set.Finite.mem_toFinset] at hmem
    rcases hmem with ⟨sign, α, hα, a, ha, hchild, rfl⟩
    exact (C.coefficient sign (α.terminalExponent hα)).domain_open.mem_nhds
      (C.coefficient sign (α.terminalExponent hα)).contains_germ
  · simp at hU

private theorem itemLists_baseTransition_nhds (C : PacketCore Tag F n b)
    (X : ItemDomainLists m n b) (t : TransitionRequest m) (U : Set (ComplexSpace n))
    (hU : U ∈ X.baseTransition C t) : U ∈ 𝓝 (fun j => (b j : ℂ)) := by
  unfold ItemDomainLists.baseTransition at hU
  rcases List.mem_append.mp hU with hU | hU
  · rcases List.mem_append.mp hU with hU | hU
    · exact transitionWindowDomains_nhds C t U hU
    · exact C.transitionDomains_nhds t U hU
  · exact X.transition_nhds t U hU

private theorem itemLists_baseLabel_nhds (C : PacketCore Tag F n b)
    (X : ItemDomainLists m n b) (x : Bool × PacketLabel m) (U : Set (ComplexSpace n))
    (hU : U ∈ X.baseLabel C x) : U ∈ 𝓝 (fun j => (b j : ℂ)) := by
  unfold ItemDomainLists.baseLabel at hU
  rcases List.mem_append.mp hU with hU | hU
  · rcases List.mem_append.mp hU with hU | hU
    · exact labelTerminalDomains_nhds C x U hU
    · exact C.labelDomains_nhds x U hU
  · exact X.label_nhds x U hU

private theorem itemLists_baseUse_nhds (C : PacketCore Tag F n b)
    (X : ItemDomainLists m n b) (u : PacketDomainUse m) (U : Set (ComplexSpace n))
    (hU : U ∈ X.baseUse C u) : U ∈ 𝓝 (fun j => (b j : ℂ)) := by
  unfold ItemDomainLists.baseUse at hU
  rcases List.mem_append.mp hU with hU | hU
  · rcases List.mem_append.mp hU with hU | hU
    · exact labelTerminalDomains_nhds C (u.sign, u.label) U hU
    · exact C.useDomains_nhds u U hU
  · exact X.use_nhds u U hU

private def fringeItemLists (C : PacketCore Tag F n b) (V : PacketAtlas Tag F n b)
    (X : ItemDomainLists m n b) : ItemDomainLists m n b where
  transition t := X.transition t ++
    ((transitionLabels V t).flatMap (X.baseLabel C) ++
      (transitionChildUses V t).flatMap (X.baseUse C))
  label := X.label
  use := X.use
  transition_nhds := by
    intro t U hU
    change U ∈ X.transition t ++
      ((transitionLabels V t).flatMap (X.baseLabel C) ++
        (transitionChildUses V t).flatMap (X.baseUse C)) at hU
    rcases List.mem_append.mp hU with hU | hU
    · exact X.transition_nhds t U hU
    · rcases List.mem_append.mp hU with hU | hU
      · rcases List.mem_flatMap.mp hU with ⟨x, hx, hU⟩
        exact itemLists_baseLabel_nhds C X x U hU
      · rcases List.mem_flatMap.mp hU with ⟨u, hu, hU⟩
        exact itemLists_baseUse_nhds C X u U hU
  label_nhds := X.label_nhds
  use_nhds := X.use_nhds
  transition_open := by
    intro t U hU
    change U ∈ X.transition t ++
      ((transitionLabels V t).flatMap (X.baseLabel C) ++
        (transitionChildUses V t).flatMap (X.baseUse C)) at hU
    simp only [List.mem_append, List.mem_flatMap] at hU
    rcases hU with h | ⟨x, -, h⟩ | ⟨u, -, h⟩
    · exact X.transition_open t U h
    · exact ItemDomainLists.baseLabel_open C X x U h
    · exact ItemDomainLists.baseUse_open C X u U h
  label_open := X.label_open
  use_open := X.use_open
  transition_budget := by
    intro t B U hB hU
    change U ∈ X.transition t ++
      ((transitionLabels V t).flatMap (X.baseLabel C) ++
        (transitionChildUses V t).flatMap (X.baseUse C)) at hU
    rcases List.mem_append.mp hU with hU | hU
    · exact List.mem_append_left _ (X.transition_budget t B U hB hU)
    · rcases List.mem_append.mp hU with hU | hU
      · rcases List.mem_flatMap.mp hU with ⟨x, hx, hUx⟩
        exact List.mem_append_right _ (List.mem_append_left _
          (List.mem_flatMap.mpr ⟨x, transitionLabels_budget_mono V hB hx, hUx⟩))
      · rcases List.mem_flatMap.mp hU with ⟨u, hu, hU⟩
        exact List.mem_append_right _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨u, transitionChildUses_budget_mono V hB hu, hU⟩))

private theorem itemLists_baseTransition_mono (C : PacketCore Tag F n b)
    (V : PacketAtlas Tag F n b) (X : ItemDomainLists m n b)
    (t : TransitionRequest m) (U : Set (ComplexSpace n))
    (hU : U ∈ X.baseTransition C t) :
    U ∈ (fringeItemLists C V X).baseTransition C t := by
  unfold ItemDomainLists.baseTransition at hU
  change U ∈ (PacketRequest.transitionWindowDomains C t ++ C.transitionDomains t) ++
    X.transition t at hU
  change U ∈ (PacketRequest.transitionWindowDomains C t ++ C.transitionDomains t) ++
    (X.transition t ++ ((transitionLabels V t).flatMap (X.baseLabel C) ++
      (transitionChildUses V t).flatMap (X.baseUse C)))
  rcases List.mem_append.mp hU with hU | hU
  · rcases List.mem_append.mp hU with hU | hU
    · exact List.mem_append_left _ (List.mem_append_left _ hU)
    · exact List.mem_append_left _ (List.mem_append_right _ hU)
  · exact List.mem_append_right _ (List.mem_append_left _ hU)

private theorem itemLists_baseTransition_of_label (C : PacketCore Tag F n b)
    (V : PacketAtlas Tag F n b) (X : ItemDomainLists m n b)
    (t : TransitionRequest m) (x : Bool × PacketLabel m) (U : Set (ComplexSpace n))
    (hx : x ∈ transitionLabels V t) (hU : U ∈ X.baseLabel C x) :
    U ∈ (fringeItemLists C V X).baseTransition C t := by
  change U ∈ (PacketRequest.transitionWindowDomains C t ++ C.transitionDomains t) ++
    (X.transition t ++ ((transitionLabels V t).flatMap (X.baseLabel C) ++
      (transitionChildUses V t).flatMap (X.baseUse C)))
  apply List.mem_append_right
  apply List.mem_append_right
  apply List.mem_append_left
  exact List.mem_flatMap.mpr ⟨x, hx, hU⟩

private theorem itemLists_baseTransition_of_use (C : PacketCore Tag F n b)
    (V : PacketAtlas Tag F n b) (X : ItemDomainLists m n b)
    (t : TransitionRequest m) (u : PacketDomainUse m) (U : Set (ComplexSpace n))
    (hu : u ∈ transitionChildUses V t) (hU : U ∈ X.baseUse C u) :
    U ∈ (fringeItemLists C V X).baseTransition C t := by
  change U ∈ (PacketRequest.transitionWindowDomains C t ++ C.transitionDomains t) ++
    (X.transition t ++ ((transitionLabels V t).flatMap (X.baseLabel C) ++
      (transitionChildUses V t).flatMap (X.baseUse C)))
  apply List.mem_append_right
  apply List.mem_append_right
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨u, hu, hU⟩

private theorem fringeRequest_newBaseItemDomain (C : PacketCore Tag F n b)
    (V : PacketAtlas Tag F n b) (X : ItemDomainLists m n b)
    {L R : PacketRequest m n k b} {U : Set (ComplexSpace n)}
    (hU : PacketRequest.NewBaseItemDomain C X (fringeRequest V L) (fringeRequest V R) U) :
    PacketRequest.NewBaseItemDomain C (fringeItemLists C V X) L R U := by
  classical
  rcases hU with ⟨t, htR, htL, hbase⟩ | ⟨x, hxR, hxL, hbase⟩ |
      ⟨u, huR, huL, hbase⟩
  · left
    refine ⟨t, ?_, ?_, ?_⟩
    · simpa [fringeRequest] using htR
    · simpa [fringeRequest] using htL
    · exact itemLists_baseTransition_mono C V X t U hbase
  · have hxR' : x ∈ R.labels ∪ (R.transitions.flatMap (transitionLabels V)).toFinset := by
      simpa [fringeRequest] using hxR
    have hxL' : x ∉ L.labels ∪ (L.transitions.flatMap (transitionLabels V)).toFinset := by
      simpa [fringeRequest] using hxL
    rcases Finset.mem_union.mp hxR' with hxR | hxadded
    · right
      left
      refine ⟨x, hxR, ?_, ?_⟩
      · intro hxL
        exact hxL' (Finset.mem_union_left _ hxL)
      · exact hbase
    · rcases List.mem_toFinset.mp hxadded with hxadded
      rcases List.mem_flatMap.mp hxadded with ⟨t, htR, hxt⟩
      left
      refine ⟨t, htR, ?_, ?_⟩
      · intro htL
        apply hxL'
        apply Finset.mem_union_right
        apply List.mem_toFinset.mpr
        exact List.mem_flatMap.mpr ⟨t, htL, hxt⟩
      · exact itemLists_baseTransition_of_label C V X t x U hxt hbase
  · have huR' : u ∈ R.domainUses ++ R.transitions.flatMap (transitionChildUses V) := by
      simpa [fringeRequest] using huR
    have huL' : u ∉ L.domainUses ++ L.transitions.flatMap (transitionChildUses V) := by
      simpa [fringeRequest] using huL
    rcases List.mem_append.mp huR' with huR | huadded
    · right
      right
      refine ⟨u, huR, ?_, ?_⟩
      · intro huL
        exact huL' (List.mem_append_left _ huL)
      · exact hbase
    · rcases List.mem_flatMap.mp huadded with ⟨t, htR, hut⟩
      left
      refine ⟨t, htR, ?_, ?_⟩
      · intro htL
        apply huL'
        apply List.mem_append_right
        exact List.mem_flatMap.mpr ⟨t, htL, hut⟩
      · exact itemLists_baseTransition_of_use C V X t u U hut hbase

private theorem fringeTail_itemFits_core (hm : 0 < m) {C : PacketCore Tag F n b} {D : PacketData C}
    {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D ⟨0, hm⟩ 0 g) :
    ∃ X : ItemDomainLists m n b, ∀ L R : PacketRequest m n k b, L.Refines R →
      DemandItemFits C X L R (T.demand (fringeRequest T.atlas L) (rootTailRequest hm _))
        (T.demand (fringeRequest T.atlas R) (rootTailRequest hm _)) := by
  classical
  obtain ⟨X₀, hX₀⟩ := T.demand_itemFits
  refine ⟨fringeItemLists C T.atlas X₀, ?_⟩
  intro L R hLR
  let Lf := fringeRequest T.atlas L
  let Rf := fringeRequest T.atlas R
  have hLRf : Lf.Refines Rf := fringeRequest_mono T.atlas hLR
  have hfits := hX₀ Lf Rf (rootTailRequest hm _) (rootTailRequest hm _) hLRf
  rcases hfits with ⟨h₁, h₂, h₃, h₄⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro sign α hα hnew
    exact fringeRequest_newBaseItemDomain C T.atlas X₀ (h₁ sign α hα hnew)
  · intro U hU hnotP hnotR
    apply fringeRequest_newBaseItemDomain C T.atlas X₀
    exact h₂ U hU hnotP (by simpa [Rf, fringeRequest] using hnotR)
  · intro U hnew
    exact fringeRequest_newBaseItemDomain C T.atlas X₀ (h₃ U hnew)
  · intro V W hV hW hWV hclosure
    apply h₄ V W
    · simpa [Rf, fringeRequest] using hV
    · simpa [Rf, fringeRequest] using hW
    · exact hWV
    · intro U hU
      exact hclosure U (fringeRequest_newBaseItemDomain C T.atlas X₀ hU)

/- Proof sketch. `fringeRequest V R` adds, per transition `t` of `R`, the labels `transitionLabels V t` and the fringe
uses `transitionChildUses V t` (children of its source truncation below its budget: item-local, finite, growing with
the budget); room and requirements are `R`'s. Take `X` from `T.demand_itemFits`. Lists of a transition `t`: `X`'s of
`t` and the base lists (`ItemDomainLists.baseLabel`, `baseUse` of `C` and `X`) of the labels and uses it adds; of a label
or use: `X`'s. A new item of `fringeRequest V R` over `fringeRequest V L` is a new item of `R` or one added by a new
transition (an old transition adds the same items); so `T`'s parts 1–3 at the fringe requests give parts 1–3, and the
hypothesis of part 4 at `L`, `R` gives `T`'s at the fringe requests, whose rooms are `L`'s and `R`'s.
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,95–127,280–313. -/
/-- The demand of a tail at the fringe request fits item by item on lists chosen once.
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,95–127,280–313. -/
private theorem fringeTail_itemFits (hm : 0 < m) {C : PacketCore Tag F n b} {D : PacketData C}
    {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D ⟨0, hm⟩ 0 g) :
    ∃ X : ItemDomainLists m n b, ∀ L R : PacketRequest m n k b, L.Refines R →
      DemandItemFits C X L R (T.demand (fringeRequest T.atlas L) (rootTailRequest hm _))
        (T.demand (fringeRequest T.atlas R) (rootTailRequest hm _)) := by
  exact fringeTail_itemFits_core hm T

open Classical in
/-- A request without transitions is its own fringe request: the fringe adds labels and domain
uses only through the transitions. -/
private theorem fringeRequest_eq_self (V : PacketAtlas Tag F n b) (R : PacketRequest m n k b)
    (hR : R.transitions = []) : fringeRequest V R = R := by
  have hl : R.labels ∪ (R.transitions.flatMap (transitionLabels V)).toFinset = R.labels := by
    rw [hR]
    simp
  have hd : R.domainUses ++ R.transitions.flatMap (transitionChildUses V) = R.domainUses := by
    rw [hR]
    simp
  unfold fringeRequest
  rw [hl, hd]

/- Proof sketch. An item-free `E` has no transitions, so `fringeRequest T.atlas E` has
the items of `E` (labels `E.labels ∪ ∅`, uses `E.domainUses ++ []`) and its room: it is item-free over
the roots `⟨0, 0⟩`. `T.demand_floor` at it gives the list; `NewLabel`, `NewItemDomain` and the room
premises read the same items and room for `E` and `fringeRequest T.atlas E`.
Source: 03-separation.tex:91–98; 04-calculus.tex:46–54. -/
/-- The fringe-tail demand of an item-free request adds only domains of one fixed list. -/
private theorem fringeTail_floor (hm : 0 < m) {C : PacketCore Tag F n b} {D : PacketData C}
    {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D ⟨0, hm⟩ 0 g) :
    ∃ Lst : List (Set (ComplexSpace n)), (∀ U ∈ Lst, U ∈ nhds (fun j => (b j : ℂ))) ∧
      (∀ U ∈ Lst, IsOpen U) ∧
      ∀ E : PacketRequest m n k b, E.ItemFree (PacketRequest.rootPair ⟨0, hm⟩ 0) →
        DemandFloor C Lst E (T.demand (fringeRequest T.atlas E) (rootTailRequest hm _)) := by
  obtain ⟨Lst, hLst, hOpen, h⟩ := T.demand_floor
  refine ⟨Lst, hLst, hOpen, fun E hE => ?_⟩
  have hfr : fringeRequest T.atlas E = E := fringeRequest_eq_self T.atlas E hE.2.2.1
  have hfl := h (fringeRequest T.atlas E) (rootTailRequest hm _) (by rw [hfr]; exact hE)
  rw [hfr] at hfl ⊢
  exact hfl

private theorem fringeRequest_guarded {R : PacketRequest m n k b}
    (V : PacketAtlas Tag F n b) (hG : TailUsesGuarded R) :
    TailUsesGuarded (fringeRequest V R) := by
  intro u hu hnone
  rcases List.mem_append.mp hu with hu | hu
  · exact hG u hu hnone
  · rcases List.mem_flatMap.mp hu with ⟨t, ht, hu⟩
    exact Or.inr (Or.inl (transitionChildUse_guarded V hu))

private theorem fringeRequest_loose (V : PacketAtlas Tag F n b) (R : PacketRequest m n k b) :
    RequestControlsLoose (fringeRequest V R) R where
  retainedJoins := rfl
  derivatives := subset_rfl
  minimumSideWeight := rfl
  maximumJoinEpsilon := rfl
  normalizations := rfl
  jetOrder := le_rfl
  taylorOrder := le_rfl
  backstep := rfl
  angularBufferPowers := rfl
  safeIntervalLength := rfl
  collarWindowConstant := rfl

private theorem fringeRequest_raiseSideWeight (V : PacketAtlas Tag F n b)
    (R : PacketRequest m n k b) (W : ℝ) :
    fringeRequest V (R.raiseSideWeight W) = (fringeRequest V R).raiseSideWeight W := rfl

private theorem request_fringeGrowthExtension (V : PacketAtlas Tag F n b)
    (R : PacketRequest m n k b) : R.GrowthExtension (fringeRequest V R) := by
  refine {
    refines := ?_
    retainedJoins := rfl
    derivatives := subset_rfl
    maximumJoinEpsilon := rfl
    normalizations := rfl
    jetOrder := rfl
    taylorOrder := rfl
    backstep := rfl
    angularBufferPowers := rfl
    safeIntervalLength := rfl
    collarWindowConstant := rfl }
  refine ⟨Finset.subset_union_left, subset_rfl, subset_rfl, ?_, le_rfl,
    (fun _ => le_rfl), (fun _ ht => ht), subset_rfl, le_rfl, le_rfl, le_rfl,
    subset_rfl, subset_rfl, fun _ h => h⟩
  intro u hu
  exact List.mem_append_left _ hu

private theorem tailRequested_fringe_refines (hm : 0 < m) (V : PacketAtlas Tag F n b)
    (R : PacketRequest m n k b) :
    (tailRequested ⟨0, hm⟩ 0 R).Refines
      (tailRequested ⟨0, hm⟩ 0 (fringeRequest V R)) := by
  rcases (request_fringeGrowthExtension V R).refines with
    ⟨hlab, hjoin, hder, huse, hside, heps, htrans, hnorm, hjet, htay, hback, hsmaller, hlarger⟩
  exact ⟨Finset.union_subset_union hlab subset_rfl, hjoin, hder, huse, hside, heps, htrans,
    hnorm, hjet, htay, hback, hsmaller, hlarger⟩

/-- The complete finite request used to cover source transition fringes.
Source: 04-calculus.tex:95–127,356–402. -/
def fringeTailSourceRequest (V : PacketAtlas Tag F n b) (R : PacketRequest m n k b) :
    PacketRequest m n k b :=
  fringeRequest V R

/-- The literal fringe request preserves the paid finite items. -/
theorem fringeTailSourceRequest_heldItems (V : PacketAtlas Tag F n b)
    {L R : PacketRequest m n k b} (kept : HeldItemsCovered L R) :
    HeldItemsCovered (fringeTailSourceRequest V L) (fringeTailSourceRequest V R) :=
  fringeRequest_heldItems V kept

/-- The selected fringe preparation changes finite occurrences only. -/
theorem fringeTailSourceRequest_heldDemandsKept (V : PacketAtlas Tag F n b)
    {L R : PacketRequest m n k b} (kept : WordsItemsKept L R) :
    WordsItemsKept (fringeTailSourceRequest V L) (fringeTailSourceRequest V R) :=
  ⟨kept.1, fringeTailSourceRequest_heldItems V kept.2⟩

/-- The fringe extension adds only uses of the main tail at their owning
transitions. -/
theorem fringeTailSourceRequest_onlyMain (V : PacketAtlas Tag F n b) {R : PacketRequest m n k b}
    (main : ∀ u ∈ R.domainUses, u.backgroundNode = none) :
    ∀ u ∈ (fringeTailSourceRequest V R).domainUses, u.backgroundNode = none := by
  intro u used
  rcases List.mem_append.mp used with listed | generated
  · exact main u listed
  · obtain ⟨t, _, use⟩ := List.mem_flatMap.mp generated
    unfold transitionChildUses at use
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp use
    rfl

/-- No additional terminal coefficient is promoted to a listed label by
the fringe extension. -/
theorem fringeTailSourceRequest_terminal (V : PacketAtlas Tag F n b) (R : PacketRequest m n k b)
    {x : Bool × PacketLabel m} (asked : x ∈ (fringeTailSourceRequest V R).labels)
    (terminal : x.2.1.val = m) : x ∈ R.labels := by
  classical
  rcases Finset.mem_union.mp asked with listed | generated
  · exact listed
  · obtain ⟨t, _, label⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp generated)
    rcases (mem_transitionLabels V t x).mp label with rfl | ⟨_, _, below, rfl⟩
    · exact (Nat.ne_of_lt t.band.isLt terminal).elim
    · exact (Nat.ne_of_lt below terminal).elim

#print axioms fringeTailSourceRequest_heldItems

/-- The complete fringe demand preserves the original request controls.
Source: 04-calculus.tex:95–127,356–402. -/
theorem fringeTailSourceRequest_growthExtension (V : PacketAtlas Tag F n b)
    (R : PacketRequest m n k b) : R.GrowthExtension (fringeTailSourceRequest V R) :=
  request_fringeGrowthExtension V R

/-- Guarded uses remain guarded when transition fringes are requested.
Source: 04-calculus.tex:95–127,356–402. -/
theorem fringeTailSourceRequest_guarded (V : PacketAtlas Tag F n b)
    {R : PacketRequest m n k b} (hG : TailUsesGuarded R) :
    TailUsesGuarded (fringeTailSourceRequest V R) :=
  fringeRequest_guarded V hG

/-- The original root labels are among the complete fringe demand.
Source: 04-calculus.tex:95–127,356–402. -/
theorem fringeTailSourceRequest_refines (hm : 0 < m) (V : PacketAtlas Tag F n b)
    (R : PacketRequest m n k b) :
    (tailRequested (⟨0, hm⟩ : Fin m) 0 R).Refines
      (tailRequested ⟨0, hm⟩ 0 (fringeTailSourceRequest V R)) :=
  tailRequested_fringe_refines hm V R

/-- Restrict the actual bounds and their literal source decompositions.
Source: 03-separation.tex:174–204; 04-calculus.tex:356–402,407–452. -/
def fringeTailBoundsRestrict {S S' : PacketRequest m n k b}
    {V : PacketAtlas Tag F n b} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {ι : Type} {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {B : DifferentiatedPacketBounds A E} {L : ∀ i, TailEvalOn S V (E i)}
    (hl : S'.labels ⊆ S.labels) (hu : ∀ u ∈ S'.domainUses, u ∈ S.domainUses)
    (hb : S'.backstep ≤ S.backstep)
    (hd : S'.derivatives ⊆ S.derivatives) (ht : ∀ t ∈ S'.transitions, t ∈ S.transitions)
    (TB : Hilbert16.OwningSymbols.TailBoundsOn S V A E B L) :
    Hilbert16.OwningSymbols.TailBoundsOn S' V A E B (fun i => (L i).restrict hl hu hb) :=
  TB.restrictData hl hu hb hd ht

/-- The selected fringe-tail core, before any family bounds are requested.
Source: 04-calculus.tex:95–127,356–402. -/
def fringeTailCoreOf {C : PacketCore Tag F n b} {D : PacketData C} (hm : 0 < m)
    {g : Bool → LiftedFunction Tag (n + k)} (T' : PacketTailCore C D ⟨0, hm⟩ 0 g) :
    PacketTailCore C D ⟨0, hm⟩ 0 g :=
  {
    atlas := T'.atlas
    root_eq := T'.root_eq
    prefix_support := T'.prefix_support
    formula := T'.formula
    demand := fun R _ => T'.demand (fringeRequest T'.atlas R) (rootTailRequest hm _)
    demand_refines := by
      intro R hR
      exact (tailRequested_fringe_refines hm T'.atlas R).trans
        (T'.demand_refines (fringeRequest T'.atlas R) (rootTailRequest hm _))
    demand_guarded := by
      intro R hR hG
      exact T'.demand_guarded (fringeRequest T'.atlas R) (rootTailRequest hm _)
        (fringeRequest_guarded T'.atlas hG)
    demand_loose := by
      intro R hR
      exact (T'.demand_loose (fringeRequest T'.atlas R) (rootTailRequest hm _)).trans
        (fringeRequest_loose T'.atlas R)
    demand_raiseSideWeight := by
      intro R hR W
      rw [fringeRequest_raiseSideWeight]
      exact T'.demand_raiseSideWeight (fringeRequest T'.atlas R) (rootTailRequest hm _) W
    demand_transitions := fun L R _ _ =>
      T'.demand_transitions (fringeRequest T'.atlas L) (fringeRequest T'.atlas R)
        (rootTailRequest hm _) (rootTailRequest hm _)
    demand_growthExtension := by
      intro L R hL hR hLR
      exact T'.demand_growthExtension (fringeRequest T'.atlas L) (fringeRequest T'.atlas R)
        (rootTailRequest hm _) (rootTailRequest hm _)
        (fringeRequest_growthExtension T'.atlas hLR)
    demand_mono := by
      intro L R hL hR hLR
      exact T'.demand_mono (fringeRequest T'.atlas L) (fringeRequest T'.atlas R)
        (rootTailRequest hm _) (rootTailRequest hm _) (fringeRequest_mono T'.atlas hLR)
    demand_itemFits := (fringeTail_itemFits hm T').elim fun X hX => ⟨X, fun L R _ _ h => hX L R h⟩
    demand_floor := (fringeTail_floor hm T').elim fun Lst h =>
      ⟨Lst, h.1, h.2.1, fun E _ hE => h.2.2 E hE⟩
    evaluate := by
      intro R hR W hW T E
      exact (T'.evaluate (fringeRequest T'.atlas R) (rootTailRequest hm _) W hW T E).restrict
        (tailRequested_fringe_refines hm T'.atlas R).1
        (by
          intro u hu
          change u ∈ R.domainUses at hu
          exact List.mem_append_left _ hu) le_rfl
    evaluate_weaken := by
      intro R hR W W' hW hW' h hB T E
      exact T'.evaluate_weaken (fringeRequest T'.atlas R) (rootTailRequest hm _) W W' hW hW' h hB T E
    demand_sameShape := fun _ _ _ _ h => T'.demand_sameShape _ _ _ _ (fringeRequest_sameShape T'.atlas h)
    growth_sameShape := fun L L' h K => T'.growth_sameShape _ _ (fringeRequest_sameShape T'.atlas h) K
    growth := fun L K => T'.growth (fringeRequest T'.atlas L) K
    growth_raiseSideWeight := by
      intro L W K
      rw [fringeRequest_raiseSideWeight, T'.growth_raiseSideWeight]
    growthOfBase := by
      intro R hR W hW ι A E L hL K hLR hgrowth
      have hg := T'.growthOfBase (fringeRequest T'.atlas R) (rootTailRequest hm _) W hW
        ι A E (fringeRequest T'.atlas L) (rootTailRequest hm _) K
        (fringeRequest_growthExtension T'.atlas hLR) hgrowth
      rcases hg with ⟨H, hH, hbelow, hfringe⟩
      refine ⟨H, hH, ?_, ?_⟩
      · intro i sign j α word hw z hz
        exact hbelow i sign j α word hw z ⟨hz.1,
          tail_demand_inclusion (S' := L) (S := fringeRequest T'.atlas L)
            Finset.subset_union_left (fun _ hu => List.mem_append_left _ hu) hz.2⟩
      · intro i sign j α word hw z hz used
        exact hfringe i sign j α word hw z hz
          (tail_demand_inclusion (T := A.test i) (S' := L) (S := fringeRequest T'.atlas L)
            Finset.subset_union_left (fun _ hu => List.mem_append_left _ hu) used)
    sideNeed := fun R K => T'.sideNeed (fringeRequest T'.atlas R) K
    sideNeed_raiseSideWeight := by
      intro R W K
      rw [fringeRequest_raiseSideWeight, T'.sideNeed_raiseSideWeight]
    bounds := by
      intro R hR hG W hW ι A E B K hgrowth hside
      obtain ⟨TB⟩ := T'.bounds (fringeRequest T'.atlas R) (rootTailRequest hm _)
        (fringeRequest_guarded T'.atlas hG) W hW ι A E B K hgrowth hside
      apply Nonempty.intro
      exact fringeTailBoundsRestrict
        (tailRequested_fringe_refines hm T'.atlas R).1
        (by intro u hu; change u ∈ R.domainUses at hu; exact List.mem_append_left _ hu)
        le_rfl subset_rfl (fun t ht => ht) TB
  }

/- Proof sketch. Write `fr R` for `R` with the labels `R.transitions.flatMap (transitionLabels T'.atlas)`
added and the uses `R.transitions.flatMap (transitionChildUses T'.atlas)` appended
(OwningSymbols/DerivDefs.lean:126–138: the parent of every transition and the fringe uses of the
children of its source truncation, `⟨nextLevel t.band, Fin.snoc t.prefixValues a⟩ = PacketLabel.child
t.band t.prefixValues a`). `fr` keeps transitions, words and every control, commutes with
`raiseSideWeight` (`rfl`), is monotone for `GrowthExtension`, and the added uses are guarded (owner
`t.band`, label one level lower, region `.fringe`). Then `T''`: `atlas`, `root_eq`, `prefix_support`,
`formula` from `T'`; `demand R _ := T'.demand (fr R) (rootTailRequest hm _)` (refines: `tailRequested R`
refines `tailRequested (fr R)`, then `T'.demand_refines`; guarded, loose, raised side weight, growth
extension through `fr`); `evaluate R _ W hW T E := (T'.evaluate (fr R) _ W hW T E).restrict …`;
`evaluate_weaken` from `T'.evaluate_weaken` at `fr R`; `growth L := T'.growth (fr L)` with
`growthOfBase` from `T'.growthOfBase` at `fr R`, `fr L` (a growth statement for `fr L` gives one for
`L`: more labels, same words) and `TailLabelGrowth.restrict`; `sideNeed R := T'.sideNeed (fr R)`
(`fr` keeps `minimumSideWeight`). Restriction preserves the source truncations. The
label threshold of the enlarged request covers the parent below its side and the
source children on the fringe named by the corresponding uses. -/
/-- Every root tail with source truncations has a companion tail with the same atlas whose
evaluations contain, at every requested transition, the admitted fringe in the domains of the
parent and of every source-truncation child. Source: 04-calculus.tex:93–109,101–127,356–402. -/
theorem fringeTailCoreOf_spec {C : PacketCore Tag F n b} {D : PacketData C} (hm : 0 < m)
    {g : Bool → LiftedFunction Tag (n + k)} (T' : PacketTailCore C D ⟨0, hm⟩ 0 g)
    (hsrc : T'.SourceTruncated) :
    (fringeTailCoreOf hm T').SourceTruncated ∧ FringeCovered hm (fringeTailCoreOf hm T') := by
  let T'' := fringeTailCoreOf hm T'
  refine ⟨?_, ?_⟩
  · intro R hR hG W hW ι A E B K hgrowth hside
    obtain ⟨TB, htr⟩ := hsrc (fringeRequest T'.atlas R) (rootTailRequest hm _)
      (fringeRequest_guarded T'.atlas hG) W hW ι A E B K hgrowth hside
    let TB' := fringeTailBoundsRestrict
      (tailRequested_fringe_refines hm T'.atlas R).1
      (by intro u hu; change u ∈ R.domainUses at hu; exact List.mem_append_left _ hu)
      le_rfl subset_rfl (fun t ht => ht) TB
    refine ⟨TB', ?_⟩
    intro t ht
    exact htr t ht
  · intro R hR hG W hW ι A E B K hgrowth hside
    obtain ⟨TB, _⟩ := hsrc (fringeRequest T'.atlas R) (rootTailRequest hm _)
      (fringeRequest_guarded T'.atlas hG) W hW ι A E B K hgrowth hside
    refine ⟨TB.threshold, TB.threshold_expressions, ?_⟩
    intro i t ht _L z hz
    have fringe := (A.test i).ownerRegion_onTail_subset _L.room t.sign t.band .fringe hz.1
    constructor
    · have hlabel := fringeRequest_transitionLabels_parent T'.atlas R ht
      exact TB.coverage i t.sign ⟨t.band.castSucc, t.prefixValues⟩ z hz.2
        (Or.inl ⟨t.band, t.prefixValues, rfl, Finset.mem_union_left _ hlabel,
          BandRoom.fringe_subset_belowSide _ fringe⟩)
    · intro a ha
      let u : PacketDomainUse m :=
        ⟨t.sign, PacketLabel.child t.band t.prefixValues a, none, t.band, .fringe⟩
      have hu : u ∈ (fringeRequest T'.atlas R).domainUses :=
        fringeRequest_transitionChildUse T'.atlas R ht ha
      exact TB.coverage i t.sign (PacketLabel.child t.band t.prefixValues a) z hz.2
        (Or.inr ⟨u, hu, rfl, rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩), fringe⟩)

/-- The source-truncated root tail has a fringe-covered companion on the same atlas.
Source: 04-calculus.tex:95–127,356–402. -/
theorem fringeTail_exists {C : PacketCore Tag F n b} {D : PacketData C} (hm : 0 < m)
    {g : Bool → LiftedFunction Tag (n + k)} (T' : PacketTailCore C D ⟨0, hm⟩ 0 g)
    (hsrc : T'.SourceTruncated) :
    ∃ T'' : PacketTailCore C D ⟨0, hm⟩ 0 g, T''.atlas = T'.atlas ∧ T''.SourceTruncated ∧
      FringeCovered hm T'' := by
  exact ⟨fringeTailCoreOf hm T', rfl, (fringeTailCoreOf_spec hm T' hsrc).1,
    (fringeTailCoreOf_spec hm T' hsrc).2⟩

end Hilbert16.IndependentDerivatives
