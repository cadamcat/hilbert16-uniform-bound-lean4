import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.OwningSymbols.Pending.BandTailCore
import Hilbert16.OwningSymbols.AncestorsAnnounced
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

end Hilbert16.OwningSymbols
