import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.AncestorsAnnounced
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.Pending.BandTailCore
import Hilbert16.OwningSymbols.Tails
set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint
open private bandChildKeys_mem_iff childDemand demandParts joinReqs_refines_part joinReqs_refines_base
  joinReqs_cons joinReqs_nil unionReq_labels transInChild bandFitKeyUse from Hilbert16.OwningSymbols.Pending.BandTailCore

variable {m n k : ℕ} {b : Space n}

/-- Restrict a label to a specified prefix depth. -/
def labelAtDepth (α : PacketLabel m) (d : ℕ) (bound : d ≤ α.1.val) : PacketLabel m :=
  ⟨⟨d, bound.trans_lt α.1.isLt⟩, fun h => α.2 ⟨h.val, h.isLt.trans_le bound⟩⟩

/-- The selected prefix at every held join, allowing the use of an entering fringe. -/
def HeldMainEntryPrefixes (R Q : PacketRequest m n k b) : Prop :=
  ∀ j ∈ R.retainedJoins,
    (∀ x ∈ Q.labels, x ∉ R.labels → ∀ deeper : j.val + 1 < x.2.1.val,
      (x.1, enteringPrefix j x.2 deeper) ∈ R.labels) ∧
    (∀ u ∈ Q.domainUses, u ∉ R.domainUses → u.backgroundNode = none → j < u.owner →
      (u.sign, labelAtDepth u.label (min u.label.1.val (j.val + 1)) (min_le_left _ _)) ∈
        R.labels) ∧
    (∀ t ∈ Q.transitions, t ∉ R.transitions → ∀ deeper : j.val + 1 < t.band.val,
      (t.sign, enteringPrefix j ⟨t.band.castSucc, t.prefixValues⟩ deeper) ∈ R.labels)

/-- At or before a held join, an activated main child is already selected. -/
theorem bandChildKeys_kept {L R : PacketRequest m n k b} {i j : Fin m} {a : ℝ}
    (join : j ∈ L.retainedJoins) (before : i ≤ j) (kept : HeldItemsCovered L R)
    (announced : HeldMainEntryPrefixes L R) (active : a ∈ bandChildKeys i R) :
    a ∈ bandChildKeys i L := by
  rw [bandChildKeys_mem_iff] at active ⊢
  obtain ⟨labels, uses, transitions⟩ := announced j join
  have within : i.val < j.val + 1 := Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp before)
  rcases active with ⟨sign, α, mem, depth, coord⟩ | ⟨t, mem, depth, coord⟩ |
    ⟨u, mem, main, depth, coord⟩
  · by_cases old : (sign, α) ∈ L.labels
    · exact Or.inl ⟨sign, α, old, depth, coord⟩
    · have deeper : j.val + 1 < α.1.val :=
        lt_of_not_ge (fun h => old (kept.labels j join (sign, α) mem (Or.inl h)))
      exact Or.inl ⟨sign, enteringPrefix j α deeper, labels (sign, α) mem old deeper, within, coord⟩
  · by_cases old : t ∈ L.transitions
    · exact Or.inr (Or.inl ⟨t, old, depth, coord⟩)
    · by_cases atEntry : t.band.val ≤ j.val + 1
      · exact Or.inl ⟨t.sign, ⟨t.band.castSucc, t.prefixValues⟩,
          kept.transitions j join t mem atEntry old, depth, coord⟩
      · have deeper : j.val + 1 < t.band.val := lt_of_not_ge atEntry
        exact Or.inl ⟨t.sign, enteringPrefix j ⟨t.band.castSucc, t.prefixValues⟩ deeper,
          transitions t mem old deeper, within, coord⟩
  · by_cases old : u ∈ L.domainUses
    · exact Or.inr (Or.inr ⟨u, old, main, depth, coord⟩)
    · have later : j < u.owner :=
        lt_of_not_ge (fun earlier => old (kept.uses j join u mem (Or.inl earlier)))
      have announcedLabel := uses u mem old main later
      exact Or.inl ⟨u.sign, labelAtDepth u.label (min u.label.1.val (j.val + 1)) (min_le_left _ _),
        announcedLabel, Nat.lt_min.mpr ⟨depth, within⟩, coord⟩

/-- A request below an entering band cannot newly activate a child from
a shallower announced prefix outside that request. -/
theorem bandChildKeys_kept_belowEntry {L R : PacketRequest m n k b}
    {i j : Fin m} {π : Space i.val} {a : ℝ} (hL : PrefixTailRequest i π L)
    (join : j ∈ L.retainedJoins) (earlier : j.val + 1 < i.val)
    (kept : HeldItemsCovered L R) (announced : HeldMainEntryPrefixes L R)
    (active : a ∈ bandChildKeys i R) : a ∈ bandChildKeys i L := by
  rw [bandChildKeys_mem_iff] at active ⊢
  obtain ⟨labels, uses, transitions⟩ := announced j join
  rcases active with ⟨sign, α, mem, depth, coord⟩ | ⟨t, mem, depth, coord⟩ |
    ⟨u, mem, main, depth, coord⟩
  · have old : (sign, α) ∈ L.labels := by
      by_contra new
      have parent := labels (sign, α) mem new (earlier.trans depth)
      exact (not_le_of_gt earlier) (hL.1 _ _ parent)
    exact Or.inl ⟨sign, α, old, depth, coord⟩
  · have old : t ∈ L.transitions := by
      by_contra new
      have parent := transitions t mem new (earlier.trans depth)
      exact (not_le_of_gt earlier) (hL.1 _ _ parent)
    exact Or.inr (Or.inl ⟨t, old, depth, coord⟩)
  · have old : u ∈ L.domainUses := by
      by_contra new
      have later : j < u.owner :=
        lt_of_not_ge (fun h => new (kept.uses j join u mem (Or.inl h)))
      have parent := uses u mem new main later
      exact (not_le_of_gt earlier) ((hL.1 _ _ parent).trans (min_le_right _ _))
    exact Or.inr (Or.inr ⟨u, old, main, depth, coord⟩)

/-- A new child under an already held join can first occur only at the
entering band of that join. -/
theorem bandChildKeys_new_atEntry {L R : PacketRequest m n k b}
    {i j : Fin m} {π : Space i.val} {a : ℝ} (hL : PrefixTailRequest i π L)
    (join : j ∈ L.retainedJoins) (kept : HeldItemsCovered L R)
    (announced : HeldMainEntryPrefixes L R) (active : a ∈ bandChildKeys i R)
    (fresh : a ∉ bandChildKeys i L) : i.val = j.val + 1 := by
  have above : j < i :=
    lt_of_not_ge (fun h => fresh (bandChildKeys_kept join h kept announced active))
  have below : i.val ≤ j.val + 1 :=
    le_of_not_gt (fun h => fresh (bandChildKeys_kept_belowEntry hL join h kept announced active))
  exact Nat.le_antisymm below (show j.val + 1 ≤ i.val from above)

/-- Adding the two fixed root labels carries the announced prefixes along. -/
theorem tailRequested_keepsHeldEntryPrefixes (p : Fin m) (π : Space p.val)
    {L R : PacketRequest m n k b} (announced : HeldMainEntryPrefixes L R) :
    HeldMainEntryPrefixes (tailRequested p π L) (tailRequested p π R) := by
  intro j hj
  obtain ⟨labels, uses, transitions⟩ := announced j hj
  refine ⟨?_, ?_, ?_⟩
  · intro l mem new depth
    rcases Finset.mem_union.mp mem with selected | root
    · exact Finset.mem_union_left _ (labels l selected
        (fun old => new (Finset.mem_union_left _ old)) depth)
    · exact (new (Finset.mem_union_right _ root)).elim
  · intro u mem new main owner
    exact Finset.mem_union_left _ (uses u mem new main owner)
  · intro t mem new depth
    exact Finset.mem_union_left _ (transitions t mem new depth)

private theorem inChild_atDepth {i : Fin m} {π : Space i.val} {a : ℝ} {α : PacketLabel m}
    (inside : InChild i π a α) {d : ℕ} (depth : i.val < d) (bound : d ≤ α.1.val) :
    InChild i π a (labelAtDepth α d bound) := by
  obtain ⟨level, coordinates, coord⟩ := inside
  exact ⟨depth, coordinates, coord⟩

/-- A child selection keeps the announced prefixes at joins at or beyond
the parent band. -/
theorem childReq_keepsHeldEntryPrefixesAt {L R : PacketRequest m n k b}
    (announced : HeldMainEntryPrefixes L R) (i : Fin m) (π : Space i.val) (a : ℝ)
    {j : Fin m} (join : j ∈ L.retainedJoins) (before : i ≤ j) :
    let L' := childReq i π a L
    let R' := childReq i π a R
    (∀ x ∈ R'.labels, x ∉ L'.labels → ∀ deeper : j.val + 1 < x.2.1.val,
      (x.1, enteringPrefix j x.2 deeper) ∈ L'.labels) ∧
    (∀ u ∈ R'.domainUses, u ∉ L'.domainUses → u.backgroundNode = none → j < u.owner →
      (u.sign, labelAtDepth u.label (min u.label.1.val (j.val + 1)) (min_le_left _ _)) ∈
        L'.labels) ∧
    (∀ t ∈ R'.transitions, t ∉ L'.transitions → ∀ deeper : j.val + 1 < t.band.val,
      (t.sign, enteringPrefix j ⟨t.band.castSucc, t.prefixValues⟩ deeper) ∈ L'.labels) := by
  classical
  obtain ⟨labels, uses, transitions⟩ := announced j join
  have within : i.val < j.val + 1 := Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp before)
  refine ⟨?_, ?_, ?_⟩
  · intro l mem new depth
    obtain ⟨selected, inside⟩ := Finset.mem_filter.mp mem
    have old : l ∉ L.labels := fun h => new (Finset.mem_filter.mpr ⟨h, inside⟩)
    exact Finset.mem_filter.mpr
      ⟨labels l selected old depth, inChild_atDepth inside within depth.le⟩
  · intro u mem new main owner
    obtain ⟨selected, inside⟩ := List.mem_filter.mp mem
    have old : u ∉ L.domainUses := fun h => new (List.mem_filter.mpr ⟨h, inside⟩)
    have inChild : InChild i π a u.label :=
      ((of_decide_eq_true inside) : u.backgroundNode = none ∧ InChild i π a u.label).2
    exact Finset.mem_filter.mpr ⟨uses u selected old main owner,
      inChild_atDepth inChild (Nat.lt_min.mpr ⟨inChild.choose, within⟩) (min_le_left _ _)⟩
  · intro t mem new depth
    obtain ⟨selected, inside⟩ := List.mem_filter.mp mem
    have old : t ∉ L.transitions := fun h => new (List.mem_filter.mpr ⟨h, inside⟩)
    have inChild : InChild i π a ⟨t.band.castSucc, t.prefixValues⟩ :=
      show transInChild i π a t from of_decide_eq_true inside
    exact Finset.mem_filter.mpr
      ⟨transitions t selected old depth, inChild_atDepth inChild within depth.le⟩

/-- A new child never receives a terminal label at a held join. Such a label
in the parent request would already have selected that child. -/
theorem childReq_noListedTerminal_of_newKey {L R : PacketRequest m n k b}
    {i j : Fin m} {π : Space i.val} {a : ℝ} (join : j ∈ L.retainedJoins)
    (kept : HeldItemsCovered L R) (fresh : a ∉ bandChildKeys i L)
    {label : Bool × PacketLabel m} (terminal : label.2.1.val = m) :
    label ∉ (childReq i π a R).labels := by
  classical
  intro mem
  obtain ⟨selected, depth, _, coord⟩ := Finset.mem_filter.mp mem
  have old := kept.labels j join label selected (Or.inr terminal)
  apply fresh
  rw [bandChildKeys_mem_iff]
  exact Or.inl ⟨label.1, label.2, old, depth, coord⟩

private def parent : Bool × PacketLabel 3 := (true, ⟨1, 0⟩)
private def child : Bool × PacketLabel 3 := (true, ⟨2, 0⟩)

open Classical in
private def earlier (base : PacketRequest 3 n k b) : PacketRequest 3 n k b :=
  { base with labels := {parent}, domainUses := [], transitions := [], retainedJoins := {0} }

open Classical in
private def later (base : PacketRequest 3 n k b) : PacketRequest 3 n k b :=
  { earlier base with labels := {child, parent} }

private theorem keepsItems (base : PacketRequest 3 n k b) :
    HeldItemsCovered (earlier base) (later base) := by
  classical
  refine ⟨?_, ?_, fun _ _ _ mem => Or.inl mem, ?_, ?_⟩
  · intro j hj l mem touches
    have j0 : j = 0 := Finset.mem_singleton.mp hj
    subst j
    rcases Finset.mem_insert.mp mem with rfl | old
    · exact ((show ¬ (child.2.1.val ≤ (0 : Fin 3).val + 1 ∨ child.2.1.val = 3)
        by decide) touches).elim
    · exact old
  · intro _ _ u mem
    exact (List.not_mem_nil mem).elim
  · intro _ _ t mem
    exact (List.not_mem_nil mem).elim
  · intro _ _ t mem
    exact (List.not_mem_nil mem).elim

private theorem keepsPrefixes (base : PacketRequest 3 n k b) :
    HeldMainEntryPrefixes (earlier base) (later base) := by
  classical
  intro j hj
  have j0 : j = 0 := Finset.mem_singleton.mp hj
  subst j
  refine ⟨?_, ?_, ?_⟩
  · intro l mem new depth
    rcases Finset.mem_insert.mp mem with rfl | old
    · change parent ∈ (earlier base).labels
      exact Finset.mem_singleton_self _
    · exact (new old).elim
  · intro u mem
    exact (List.not_mem_nil mem).elim
  · intro t mem
    exact (List.not_mem_nil mem).elim

/-- Restricting to the child removes an announced prefix above that child. -/
theorem childReq_losesHeldEntryPrefix (base : PacketRequest 3 n k b) :
    HeldItemsCovered (earlier base) (later base) ∧
      HeldMainEntryPrefixes (earlier base) (later base) ∧
      ¬ HeldMainEntryPrefixes (childReq (1 : Fin 3) 0 0 (earlier base))
        (childReq (1 : Fin 3) 0 0 (later base)) := by
  classical
  refine ⟨keepsItems base, keepsPrefixes base, ?_⟩
  let L := childReq (1 : Fin 3) 0 0 (earlier base)
  let R := childReq (1 : Fin 3) 0 0 (later base)
  have oldParent : parent ∉ L.labels := by
    intro mem
    have child := (Finset.mem_filter.mp mem).2
    exact (show ¬ (1 : Fin 3).val < parent.2.1.val by decide) child.choose
  have fresh : child ∉ L.labels := by
    intro mem
    have before := (Finset.mem_filter.mp mem).1
    have eq : child = parent := Finset.mem_singleton.mp before
    exact (show (2 : ℕ) ≠ 1 by decide) (congrArg (fun x : Bool × PacketLabel 3 => x.2.1.val) eq)
  have present : child ∈ R.labels :=
    Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, ⟨by decide, fun _ => rfl, rfl⟩⟩
  intro preserved
  have announced := (preserved 0 (Finset.mem_singleton_self _)).1
    child present fresh (by decide)
  exact oldParent announced

private theorem earlier_isPrefix (base : PacketRequest 3 n k b) :
    PrefixTailRequest (1 : Fin 3) 0 (earlier base) := by
  refine ⟨?_, fun _ mem => (List.not_mem_nil mem).elim⟩
  intro sign α mem
  have eq : (sign, α) = parent := Finset.mem_singleton.mp mem
  have rank := congrArg (fun x : Bool × PacketLabel 3 => x.2.1.val) eq
  exact rank.symm ▸ (by decide : (1 : Fin 3).val ≤ parent.2.1.val)

private theorem later_isPrefix (base : PacketRequest 3 n k b) :
    PrefixTailRequest (1 : Fin 3) 0 (later base) := by
  refine ⟨?_, fun _ mem => (List.not_mem_nil mem).elim⟩
  intro sign α mem
  rcases Finset.mem_insert.mp mem with eq | old
  · have rank := congrArg (fun x : Bool × PacketLabel 3 => x.2.1.val) eq
    exact rank.symm ▸ (by decide : (1 : Fin 3).val ≤ child.2.1.val)
  · exact (earlier_isPrefix base).1 sign α old

/-- At a newly activated child, a terminal label of its prepared demand must
already occur in another part of the old band demand. -/
theorem freshChild_terminalCoverage {Tag : Type} {F : FlagSignature 3 k}
    {C : PacketCore Tag F n b} {D : PacketData C}
    {g : Bool → LiftedFunction Tag (n + k)}
    {BD : BandData C D (1 : Fin 3) (by decide) 0 g}
    (BA : BandAtlas BD) (RE : BandRootEstimates BA) (base : PacketRequest 3 n k b)
    (label : Bool × PacketLabel 3) (terminal : label.2.1.val = 3)
    (requested : label ∈ (childDemand BD 0 (later base)).labels) :
    ¬ HeldItemsCovered
      (bandDemand BA RE (earlier base) (earlier_isPrefix base))
      (bandDemand BA RE (later base) (later_isPrefix base)) := by
  classical
  let L := earlier base
  let R := later base
  have key : 0 ∈ bandChildKeys (1 : Fin 3) R :=
    (bandChildKeys_mem_iff _ _ _).mpr
      (Or.inl ⟨child.1, child.2, Finset.mem_insert_self _ _, by decide, rfl⟩)
  have part : childDemand BD 0 R ∈ demandParts BA RE R (later_isPrefix base) :=
    List.mem_cons_of_mem _ (List.mem_map_of_mem key)
  have new : label ∈ (bandDemand BA RE R (later_isPrefix base)).labels :=
    (joinReqs_refines_part _ _ part).1 requested
  have held : (0 : Fin 3) ∈ (bandDemand BA RE L (earlier_isPrefix base)).retainedJoins :=
    (joinReqs_refines_base _ _).2.1 (Finset.mem_singleton_self _)
  intro output
  have old := output.labels 0 held label new (Or.inr terminal)
  have noKeys : bandChildKeys (1 : Fin 3) (earlier base) = [] := by
    simp [bandChildKeys, earlier, parent]
  simp only [bandDemand, demandParts, noKeys, List.map_nil, joinReqs_cons, joinReqs_nil,
    unionReq_labels, Finset.mem_union] at old
  have level : label.2.1.val = 1 := by
    rcases old with root | selected
    · change label ∈ L.labels ∪ {(true, ⟨(1 : Fin 3).castSucc, 0⟩),
        (false, ⟨(1 : Fin 3).castSucc, 0⟩)} at root
      simp only [L, earlier, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at root
      rcases root with eq | eq | eq
      all_goals exact congrArg (fun x : Bool × PacketLabel 3 => x.2.1.val) eq
    · exact (RE.demand_only L (earlier_isPrefix base)).1 label.1 label.2 selected
  exact (show (3 : ℕ) ≠ 1 by decide) (terminal.symm.trans level)

/-- A background use alone makes no main child active and supplies no main
use to the child request. -/
theorem backgroundUse_noMainChild (base : PacketRequest 3 n k b) :
    let u : PacketDomainUse 3 := ⟨true, child.2, some 1, 2, .fringe⟩
    let R := { base with labels := ∅, transitions := [], domainUses := [u] }
    bandChildKeys 1 R = [] ∧ (childReq 1 0 0 R).domainUses = [] := by
  classical
  simp [bandChildKeys, bandFitKeyUse, childReq]

#print axioms bandChildKeys_kept
#print axioms bandChildKeys_new_atEntry
#print axioms childReq_keepsHeldEntryPrefixesAt
#print axioms childReq_losesHeldEntryPrefix
#print axioms freshChild_terminalCoverage
#print axioms childReq_noListedTerminal_of_newKey
#print axioms backgroundUse_noMainChild

end Hilbert16.OwningSymbols
