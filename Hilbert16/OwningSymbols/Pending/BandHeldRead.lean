import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.AncestorsAnnounced
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.ChildAncestorProjectionCheck
import Hilbert16.OwningSymbols.Pending.BandTailCore
import Hilbert16.OwningSymbols.Tails
import Hilbert16.OwningSymbols.WordsItemsKept
/-! # Held labels and transitions of a band demand

Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:291–304.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint
open private joinReqs demandParts childDemand bandDemand_loose
  joinReqs_mem_labels joinReqs_mem_transitions joinReqs_mem_uses joinReqs_refines_base joinReqs_refines_part
  bandDemand_transitions childReq_isPrefix bandChildKeys_mem_iff transInChild from Hilbert16.OwningSymbols.Pending.BandTailCore

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
  {hi : i.val + 1 < m} {π : Space i.val} {g : Bool → LiftedFunction Tag (n + k)}
  {BD : BandData C D i hi π g}

/-- A fresh child cannot add a listed terminal output if every such output
uses a terminal label of its input. For an already selected child, use the
held coverage of its two actual preparations. -/
theorem bandDemand_keepsTerminalLabels (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    {L R : PacketRequest m n k b} (hL : PrefixTailRequest i π L) (hR : PrefixTailRequest i π R)
    (kept : HeldItemsCovered L R)
    (keptChild : ∀ a ∈ bandChildKeys i L, a ∈ bandChildKeys i R →
      HeldItemsCovered (childDemand BD a L) (childDemand BD a R))
    (terminalInput : ∀ a ∈ bandChildKeys i R, a ∉ bandChildKeys i L →
      (∃ l ∈ (childDemand BD a R).labels, l.2.1.val = m) →
        ∃ l ∈ (childReq i π a R).labels, l.2.1.val = m)
    (j : Fin m) (joined : j ∈ L.retainedJoins)
    (l : Bool × PacketLabel m) (mem : l ∈ (bandDemand BA RE R hR).labels)
    (terminal : l.2.1.val = m) :
    l ∈ (bandDemand BA RE L hL).labels := by
  classical
  unfold bandDemand at mem ⊢
  rcases (joinReqs_mem_labels _ _ _).mp mem with root | ⟨P, part, inP⟩
  · apply (joinReqs_mem_labels _ _ _).mpr
    left
    rcases Finset.mem_union.mp root with asked | fixed
    · exact Finset.mem_union_left _ (kept.labels j joined l asked (Or.inr terminal))
    · exact Finset.mem_union_right _ fixed
  simp only [demandParts, List.mem_cons, List.mem_map] at part
  rcases part with rfl | ⟨a, active, rfl⟩
  · have level := (RE.demand_only R hR).1 l.1 l.2 inP
    exact (i.isLt.ne (level.symm.trans terminal)).elim
  · by_cases old : a ∈ bandChildKeys i L
    · have hJ : j ∈ (childDemand BD a L).retainedJoins := by
        unfold childDemand
        rw [((BD.tail a).demand_loose _ _).retainedJoins]
        exact joined
      have prior := (keptChild a old active).labels j hJ l inP (Or.inr terminal)
      exact (joinReqs_mem_labels _ _ _).mpr
        (Or.inr ⟨childDemand BD a L, List.mem_cons_of_mem _ (List.mem_map_of_mem old), prior⟩)
    · obtain ⟨origin, input, atLeaf⟩ := terminalInput a active old ⟨l, inP, terminal⟩
      exact (childReq_noListedTerminal_of_newKey joined kept old atLeaf input).elim

/-- Origin tracking alone keeps all transitions at and before a held join. -/
theorem bandDemand_keepsEarlierTransitions (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    {L R : PacketRequest m n k b} (hL : PrefixTailRequest i π L) (hR : PrefixTailRequest i π R)
    (kept : HeldItemsCovered L R) (j : Fin m) (joined : j ∈ L.retainedJoins)
    (t : TransitionRequest m) (mem : t ∈ (bandDemand BA RE R hR).transitions)
    (earlier : t.band ≤ j) :
    t ∈ (bandDemand BA RE L hL).transitions := by
  obtain ⟨origin, requested, band, transfer⟩ := bandDemand_transitions BA RE R L hR hL t mem
  exact transfer (kept.earlierTransitions j joined origin requested (band.symm ▸ earlier))

/-- The selected child's input cannot contain any use paid at a held join
when the earlier request did not select that child. -/
theorem childReq_noHeldUse_of_newKey
    {L R : PacketRequest m n k b} {i j : Fin m} {π : Space i.val} {a : ℝ}
    (join : j ∈ L.retainedJoins) (kept : HeldItemsCovered L R) (fresh : a ∉ bandChildKeys i L)
    {u : PacketDomainUse m}
    (touches : u.owner ≤ j ∨ (u.owner.val = j.val + 1 ∧ u.region = .band)) :
    u ∉ (childReq i π a R).domainUses := by
  classical
  intro mem
  obtain ⟨selected, child⟩ := List.mem_filter.mp mem
  obtain ⟨main, depth, _, coord⟩ :=
    (of_decide_eq_true child : u.backgroundNode = none ∧ InChild i π a u.label)
  apply fresh
  exact (bandChildKeys_mem_iff _ _ _).mpr
    (Or.inr (Or.inr ⟨u, kept.uses j join u selected touches, main, depth, coord⟩))

/-- The held part of a band demand is preserved by the same root and the
previously selected children. A newly selected child only contributes later
proper labels, and its terminal labels and held uses come from its input.
Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:291–304. -/
theorem bandDemand_heldItemsCovered_of_keys (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    {L R : PacketRequest m n k b} (hL : PrefixTailRequest i π L) (hR : PrefixTailRequest i π R)
    (kept : HeldItemsCovered L R)
    (keys : ∀ j ∈ L.retainedJoins, i ≤ j → ∀ a ∈ bandChildKeys i R, a ∈ bandChildKeys i L)
    (keptRoot : HeldItemsCovered (RE.demand L hL) (RE.demand R hR))
    (keptChild : ∀ a ∈ bandChildKeys i L, a ∈ bandChildKeys i R →
      HeldItemsCovered (childDemand BD a L) (childDemand BD a R))
    (proper : ∀ a ∈ bandChildKeys i R, a ∉ bandChildKeys i L →
      ∀ l ∈ (childDemand BD a R).labels, l.2.1.val ≠ m → i.val < l.2.1.val)
    (terminalInput : ∀ a ∈ bandChildKeys i R, a ∉ bandChildKeys i L →
      (∃ l ∈ (childDemand BD a R).labels, l.2.1.val = m) →
        ∃ l ∈ (childReq i π a R).labels, l.2.1.val = m)
    (useInput : ∀ a ∈ bandChildKeys i R, a ∉ bandChildKeys i L →
      ∀ j ∈ L.retainedJoins,
      (∃ u ∈ (childDemand BD a R).domainUses,
        u.owner ≤ j ∨ (u.owner.val = j.val + 1 ∧ u.region = .band)) →
      ∃ u ∈ (childReq i π a R).domainUses,
        u.owner ≤ j ∨ (u.owner.val = j.val + 1 ∧ u.region = .band)) :
    HeldItemsCovered (bandDemand BA RE L hL) (bandDemand BA RE R hR) := by
  classical
  have join (j : Fin m) (hj : j ∈ (bandDemand BA RE L hL).retainedJoins) :
      j ∈ L.retainedJoins := (bandDemand_loose BA RE L hL).retainedJoins ▸ hj
  have baseL := joinReqs_refines_base (tailRequested i π L) (demandParts BA RE L hL)
  have partRoot := joinReqs_refines_part (tailRequested i π L) (demandParts BA RE L hL)
    (show RE.demand L hL ∈ demandParts BA RE L hL from List.mem_cons_self)
  have partChild (a : ℝ) (old : a ∈ bandChildKeys i L) :=
    joinReqs_refines_part (tailRequested i π L) (demandParts BA RE L hL)
      (show childDemand BD a L ∈ demandParts BA RE L hL from
        List.mem_cons_of_mem _ (List.mem_map_of_mem old))
  have rootJoin (j : Fin m) (hj : j ∈ L.retainedJoins) :
      j ∈ (RE.demand L hL).retainedJoins := (RE.demand_loose L hL).retainedJoins.symm ▸ hj
  have childJoin (a : ℝ) (j : Fin m) (hj : j ∈ L.retainedJoins) :
      j ∈ (childDemand BD a L).retainedJoins := by
    unfold childDemand
    rw [((BD.tail a).demand_loose _ _).retainedJoins]
    exact hj
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j hj l mem touches
    have held := join j hj
    rcases touches with near | leaf
    · rcases (joinReqs_mem_labels _ _ _).mp mem with root | ⟨P, part, inP⟩
      · rcases Finset.mem_union.mp root with asked | fixed
        · exact baseL.1 (Finset.mem_union_left _ (kept.labels j held l asked (Or.inl near)))
        · exact baseL.1 (Finset.mem_union_right _ fixed)
      simp only [demandParts, List.mem_cons, List.mem_map] at part
      rcases part with rfl | ⟨a, active, rfl⟩
      · exact partRoot.1 (keptRoot.labels j (rootJoin j held) l inP (Or.inl near))
      · by_cases old : a ∈ bandChildKeys i L
        · exact (partChild a old).1 ((keptChild a old active).labels
            j (childJoin a j held) l inP (Or.inl near))
        · have before : j.val + 1 ≤ i.val :=
            lt_of_not_ge (fun atOrAfter => old (keys j held atOrAfter a active))
          by_cases terminal : l.2.1.val = m
          · exact bandDemand_keepsTerminalLabels BA RE hL hR kept keptChild terminalInput
              j held l mem terminal
          · exact (not_lt_of_ge (near.trans before) (proper a active old l inP terminal)).elim
    · exact bandDemand_keepsTerminalLabels BA RE hL hR kept keptChild terminalInput
        j held l mem leaf
  · intro j hj u mem touches
    have held := join j hj
    rcases (joinReqs_mem_uses _ _ _).mp mem with root | ⟨P, part, inP⟩
    · exact baseL.2.2.2.1 u (kept.uses j held u root touches)
    simp only [demandParts, List.mem_cons, List.mem_map] at part
    rcases part with rfl | ⟨a, active, rfl⟩
    · exact partRoot.2.2.2.1 u (keptRoot.uses j (rootJoin j held) u inP touches)
    · by_cases old : a ∈ bandChildKeys i L
      · exact (partChild a old).2.2.2.1 u ((keptChild a old active).uses
          j (childJoin a j held) u inP touches)
      · obtain ⟨origin, input, covered⟩ := useInput a active old j held ⟨u, inP, touches⟩
        exact (childReq_noHeldUse_of_newKey held kept old covered input).elim
  · intro j hj r mem
    rw [(bandDemand_loose BA RE R hR).normalizations] at mem
    rw [(bandDemand_loose BA RE L hL).normalizations]
    exact kept.normalizations j (join j hj) r mem
  · intro j hj t mem near fresh
    have held := join j hj
    rcases (joinReqs_mem_transitions _ _ _).mp mem with root | ⟨P, part, inP⟩
    · exact baseL.1 (Finset.mem_union_left _ (kept.transitions j held t root near
        (fun old => fresh (baseL.2.2.2.2.2.2.1 t old))))
    simp only [demandParts, List.mem_cons, List.mem_map] at part
    rcases part with rfl | ⟨a, active, rfl⟩
    · exact partRoot.1 (keptRoot.transitions j (rootJoin j held) t inP near
        (fun old => fresh (partRoot.2.2.2.2.2.2.1 t old)))
    · by_cases old : a ∈ bandChildKeys i L
      · exact (partChild a old).1 ((keptChild a old active).transitions
          j (childJoin a j held) t inP near
          (fun prior => fresh ((partChild a old).2.2.2.2.2.2.1 t prior)))
      · have before : j.val + 1 ≤ i.val :=
            lt_of_not_ge (fun atOrAfter => old (keys j held atOrAfter a active))
        obtain ⟨origin, input, band, _⟩ := (BD.tail a).demand_transitions
          (childReq i π a R) (childReq i π a L)
          (childReq_isPrefix i hi π a R) (childReq_isPrefix i hi π a L) t inP
        have beyond := ((childReq_isPrefix i hi π a R).2 origin input).1
        exact (not_lt_of_ge (near.trans before)
          (show i.val < t.band.val from band ▸
            (show i.val < origin.band.val from Fin.le_iff_val_le_val.mp beyond))).elim
  · intro j hj t mem earlier
    exact bandDemand_keepsEarlierTransitions BA RE hL hR kept j (join j hj) t mem earlier

/-- The announced prefixes ensure the needed child selection at every
held join at or beyond this band. -/
theorem bandDemand_heldItemsCovered (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    {L R : PacketRequest m n k b} (hL : PrefixTailRequest i π L) (hR : PrefixTailRequest i π R)
    (kept : HeldItemsCovered L R) (announced : HeldMainEntryPrefixes L R)
    (keptRoot : HeldItemsCovered (RE.demand L hL) (RE.demand R hR))
    (keptChild : ∀ a ∈ bandChildKeys i L, a ∈ bandChildKeys i R →
      HeldItemsCovered (childDemand BD a L) (childDemand BD a R))
    (proper : ∀ a ∈ bandChildKeys i R, a ∉ bandChildKeys i L →
      ∀ l ∈ (childDemand BD a R).labels, l.2.1.val ≠ m → i.val < l.2.1.val)
    (terminalInput : ∀ a ∈ bandChildKeys i R, a ∉ bandChildKeys i L →
      (∃ l ∈ (childDemand BD a R).labels, l.2.1.val = m) →
        ∃ l ∈ (childReq i π a R).labels, l.2.1.val = m)
    (useInput : ∀ a ∈ bandChildKeys i R, a ∉ bandChildKeys i L →
      ∀ j ∈ L.retainedJoins,
      (∃ u ∈ (childDemand BD a R).domainUses,
        u.owner ≤ j ∨ (u.owner.val = j.val + 1 ∧ u.region = .band)) →
      ∃ u ∈ (childReq i π a R).domainUses,
        u.owner ≤ j ∨ (u.owner.val = j.val + 1 ∧ u.region = .band)) :
    HeldItemsCovered (bandDemand BA RE L hL) (bandDemand BA RE R hR) :=
  bandDemand_heldItemsCovered_of_keys BA RE hL hR kept
    (fun _ held atOrAfter _ active => bandChildKeys_kept held atOrAfter kept announced active)
    keptRoot keptChild proper terminalInput useInput

/-- The announced prefixes needed at one particular join. -/
def HeldMainEntryPrefixesAt (j : Fin m) (L R : PacketRequest m n k b) : Prop :=
  HeldMainEntryPrefixes { L with retainedJoins := {j} } R

private theorem HeldMainEntryPrefixes.atJoin {j : Fin m} {L R : PacketRequest m n k b}
    (h : HeldMainEntryPrefixes L R) (hj : j ∈ L.retainedJoins) : HeldMainEntryPrefixesAt j L R := by
  intro j' mem
  have eq : j' = j := Finset.mem_singleton.mp mem
  subst j'
  exact h j hj

private theorem HeldMainEntryPrefixesAt.monoEarlier {j : Fin m} {L L' R : PacketRequest m n k b}
    (h : HeldMainEntryPrefixesAt j L R) (refines : L.Refines L') : HeldMainEntryPrefixesAt j L' R := by
  intro j' hj
  obtain ⟨labels, uses, transitions⟩ := h j' hj
  refine ⟨?_, ?_, ?_⟩
  · intro l mem new depth
    exact refines.1 (labels l mem (fun old => new (refines.1 old)) depth)
  · intro u mem new main owner
    exact refines.1 (uses u mem (fun old => new (refines.2.2.2.1 u old)) main owner)
  · intro t mem new depth
    exact refines.1 (transitions t mem (fun old => new (refines.2.2.2.2.2.2.1 t old)) depth)

private theorem heldEntryPrefixesAt_joinReqs {j : Fin m} {L base : PacketRequest m n k b}
    {parts : List (PacketRequest m n k b)}
    (baseCovered : HeldMainEntryPrefixesAt j L base)
    (partsCovered : ∀ p ∈ parts, HeldMainEntryPrefixesAt j L p) :
    HeldMainEntryPrefixesAt j L (joinReqs base parts) := by
  intro j' hj
  obtain ⟨labels, uses, transitions⟩ := baseCovered j' hj
  refine ⟨?_, ?_, ?_⟩
  · intro l mem fresh deeper
    rcases (joinReqs_mem_labels _ _ _).mp mem with root | ⟨part, included, inPart⟩
    · exact labels l root fresh deeper
    · exact (partsCovered part included j' hj).1 l inPart fresh deeper
  · intro u mem fresh main owner
    rcases (joinReqs_mem_uses _ _ _).mp mem with root | ⟨part, included, inPart⟩
    · exact uses u root fresh main owner
    · exact (partsCovered part included j' hj).2.1 u inPart fresh main owner
  · intro t mem fresh deeper
    rcases (joinReqs_mem_transitions _ _ _).mp mem with root | ⟨part, included, inPart⟩
    · exact transitions t root fresh deeper
    · exact (partsCovered part included j' hj).2.2 t inPart fresh deeper

/-- A request with an earlier held join cannot add items to a child
strictly below the entering band of that join. -/
theorem childDemand_included_beforeEntry (BD : BandData C D i hi π g)
    {L R : PacketRequest m n k b} (hL : PrefixTailRequest i π L)
    (kept : WordsItemsKept L R) (announced : HeldMainEntryPrefixes L R)
    {j : Fin m} (join : j ∈ L.retainedJoins) (earlier : j.val + 1 < i.val) (a : ℝ) :
    (childDemand BD a R).labels ⊆ (childDemand BD a L).labels ∧
    (childDemand BD a R).domainUses ⊆ (childDemand BD a L).domainUses ∧
    (childDemand BD a R).transitions ⊆ (childDemand BD a L).transitions := by
  classical
  let old := childReq i π a L
  let new := childReq i π a R
  obtain ⟨labels, uses, transitions⟩ := announced j join
  have keptLabel : new.labels ⊆ old.labels := by
    intro l mem
    obtain ⟨selected, inside⟩ := Finset.mem_filter.mp mem
    refine Finset.mem_filter.mpr ⟨?_, inside⟩
    by_contra fresh
    have ancestor := labels l selected fresh (earlier.trans inside.choose)
    exact (not_le_of_gt earlier) (hL.1 _ _ ancestor)
  have keptUse : new.domainUses ⊆ old.domainUses := by
    intro u mem
    obtain ⟨selected, inside⟩ := List.mem_filter.mp mem
    refine List.mem_filter.mpr ⟨?_, inside⟩
    by_contra fresh
    have main : u.backgroundNode = none :=
      ((of_decide_eq_true inside) : u.backgroundNode = none ∧ InChild i π a u.label).1
    have owner : j < u.owner :=
      lt_of_not_ge (fun oldOwner => fresh (kept.2.uses j join u selected (Or.inl oldOwner)))
    have ancestor := uses u selected fresh main owner
    exact (not_le_of_gt earlier) ((hL.1 _ _ ancestor).trans (min_le_right _ _))
  have keptTransition : new.transitions ⊆ old.transitions := by
    intro t mem
    obtain ⟨selected, inside⟩ := List.mem_filter.mp mem
    refine List.mem_filter.mpr ⟨?_, inside⟩
    by_contra fresh
    have depth : i.val < t.band.val :=
      (show transInChild i π a t from of_decide_eq_true inside).choose
    have ancestor := transitions t selected fresh (earlier.trans depth)
    exact (not_le_of_gt earlier) (hL.1 _ _ ancestor)
  let comparison : PacketRequest m n k b :=
    { new with
      labels := old.labels
      derivatives := old.derivatives
      derivatives_sublist := old.derivatives_sublist
      domainUses := old.domainUses
      transitions := old.transitions }
  have refines : new.Refines comparison :=
    ⟨keptLabel, subset_rfl, kept.1 ⟨j, join⟩, fun _ mem => keptUse mem, le_rfl,
      fun _ => le_rfl, fun _ mem => keptTransition mem, subset_rfl, le_rfl, le_rfl, le_rfl,
      Set.Subset.rfl, Set.Subset.rfl, fun _ mem => mem⟩
  have hNew := childReq_isPrefix i hi π a R
  have hOld := childReq_isPrefix i hi π a L
  have hCompare : PrefixTailRequest ⟨i.val + 1, hi⟩ (Fin.snoc π a) comparison := hOld
  have prepared := (BD.tail a).demand_mono new comparison hNew hCompare refines
  have shape := (BD.tail a).demand_sameShape comparison old hCompare hOld ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro l mem
    exact shape.1 ▸ prepared.1 mem
  · intro u mem
    exact shape.2.1 ▸ prepared.2.2.2.1 u mem
  · intro t mem
    exact shape.2.2.1 ▸ prepared.2.2.2.2.2.2.1 t mem

/-- Above its own parent a child uses the ambient prefix context. At all
other held joins it can pass the required prefix receipts through its
own already selected request. -/
theorem bandDemand_keepsHeldEntryPrefixes (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    {L R : PacketRequest m n k b} (hL : PrefixTailRequest i π L) (hR : PrefixTailRequest i π R)
    (kept : WordsItemsKept L R) (announced : HeldMainEntryPrefixes L R)
    (rootPrefixes : HeldMainEntryPrefixes (RE.demand L hL) (RE.demand R hR))
    (childPrefixes : ∀ a ∈ bandChildKeys i L, a ∈ bandChildKeys i R →
      ∀ j ∈ L.retainedJoins, i ≤ j →
      HeldMainEntryPrefixesAt j (childReq i π a L) (childReq i π a R) →
        HeldMainEntryPrefixesAt j (childDemand BD a L) (childDemand BD a R))
    (ambientPrefixes : ∀ a ∈ bandChildKeys i R, ∀ j ∈ L.retainedJoins, i.val = j.val + 1 →
      HeldMainEntryPrefixesAt j (bandDemand BA RE L hL) (childDemand BD a R)) :
    HeldMainEntryPrefixes (bandDemand BA RE L hL) (bandDemand BA RE R hR) := by
  intro j hj
  have joined : j ∈ L.retainedJoins := (bandDemand_loose BA RE L hL).retainedJoins ▸ hj
  have baseL := joinReqs_refines_base (tailRequested i π L) (demandParts BA RE L hL)
  have covers : HeldMainEntryPrefixesAt j (bandDemand BA RE L hL) (bandDemand BA RE R hR) := by
    have base := HeldMainEntryPrefixes.atJoin (tailRequested_keepsHeldEntryPrefixes i π announced) joined
    refine heldEntryPrefixesAt_joinReqs (base.monoEarlier baseL) ?_
    intro P part
    simp only [demandParts, List.mem_cons, List.mem_map] at part
    rcases part with rfl | ⟨a, active, rfl⟩
    · have rootJoin : j ∈ (RE.demand L hL).retainedJoins :=
        (RE.demand_loose L hL).retainedJoins.symm ▸ joined
      have prior : RE.demand L hL ∈ demandParts BA RE L hL := List.mem_cons_self
      exact (HeldMainEntryPrefixes.atJoin rootPrefixes rootJoin).monoEarlier
        (joinReqs_refines_part _ _ prior)
    · by_cases before : i ≤ j
      · have old := bandChildKeys_kept joined before kept.2 announced active
        have prior : childDemand BD a L ∈ demandParts BA RE L hL :=
          List.mem_cons_of_mem _ (List.mem_map_of_mem old)
        have restricted : HeldMainEntryPrefixesAt j (childReq i π a L) (childReq i π a R) := by
          intro j' hj'
          have eq : j' = j := Finset.mem_singleton.mp hj'
          subst j'
          exact childReq_keepsHeldEntryPrefixesAt announced i π a joined before
        exact (childPrefixes a old active j joined before restricted).monoEarlier
          (joinReqs_refines_part _ _ prior)
      · have previous : j.val + 1 ≤ i.val := lt_of_not_ge before
        rcases lt_or_eq_of_le previous with earlier | atEntry
        · have old := bandChildKeys_kept_belowEntry hL joined earlier kept.2 announced active
          have prior : childDemand BD a L ∈ demandParts BA RE L hL :=
            List.mem_cons_of_mem _ (List.mem_map_of_mem old)
          have partRefines := joinReqs_refines_part (tailRequested i π L) _ prior
          obtain ⟨subsetLabels, subsetUses, subsetTransitions⟩ :=
            childDemand_included_beforeEntry BD hL kept announced joined earlier a
          intro j' hj'
          refine ⟨?_, ?_, ?_⟩
          · intro l mem fresh _
            exact (fresh (partRefines.1 (subsetLabels mem))).elim
          · intro u mem fresh _ _
            exact (fresh (partRefines.2.2.2.1 u (subsetUses mem))).elim
          · intro t mem fresh _
            exact (fresh (partRefines.2.2.2.2.2.2.1 t (subsetTransitions mem))).elim
        · exact ambientPrefixes a active j joined atEntry.symm
  exact covers j (Finset.mem_singleton_self _)

#print axioms bandDemand_keepsTerminalLabels
#print axioms bandDemand_keepsEarlierTransitions
#print axioms bandDemand_heldItemsCovered_of_keys
#print axioms bandDemand_heldItemsCovered
#print axioms childDemand_included_beforeEntry
#print axioms bandDemand_keepsHeldEntryPrefixes

end Hilbert16.OwningSymbols
