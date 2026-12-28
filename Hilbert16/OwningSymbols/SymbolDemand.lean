import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.Tails
import Hilbert16.OwningSymbols.WordsItemsKept
import Hilbert16.PacketCalculus.OutputEstimates
/-!
# The band demand of a dependent owning symbol

For a band-`i` tail request `R`, the owning symbol at band `i` demands: the
band-`i` labels of `R` and the root label; the band-`i` domain uses of `R`; the
background labels at `⟨i, 0⟩` and, for every band-`i` transition of `R`, the
background children below one more than its budget on the owning fringe; all
derivative words up to one more than the longest word of `R` (the symbol is one
derivative of the scale); and the band-`i` transitions of `R` together with the
same transitions one budget deeper, including the two signs at the zero
prefix used for the differentiated background transitions. Every other control is that of `R`.
Source: 04-calculus.tex:101–109,141–158,356–390.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The longest derivative word of a request. -/
def wordBound (R : PacketRequest m n k b) : ℕ := R.derivatives.sup List.length

/-- The band-`i` transitions of a request. -/
def bandTransitions (i : Fin m) (R : PacketRequest m n k b) : List (TransitionRequest m) :=
  R.transitions.filter fun t => decide (t.band = i)

/-- A transition one budget deeper. -/
def TransitionRequest.deeper (t : TransitionRequest m) : TransitionRequest m :=
  { t with budget := t.budget + 1 }

/-- The transition of the current background at either sign.
Source: 04-calculus.tex:101–109,141–158,291–306. -/
def symbolBackgroundTransition (t : TransitionRequest m) (sign : Bool) : TransitionRequest m :=
  ⟨sign, t.band, 0, t.budget + 1⟩

/-- Each transition asks for its own deeper copy and the two
background expansions used on its fringe.
Source: 03-separation.tex:132–147 and 04-calculus.tex:101–109,141–158,291–306. -/
def symbolExtraTransitions (t : TransitionRequest m) : List (TransitionRequest m) :=
  [TransitionRequest.deeper t, symbolBackgroundTransition t true, symbolBackgroundTransition t false]

/-- Every extra expansion retains the original band.
Source: 03-separation.tex:132–147,1107–1115 and 04-calculus.tex:291–306. -/
theorem symbolExtraTransitions_band (t u : TransitionRequest m) (h : u ∈ symbolExtraTransitions t) :
    t.band = u.band := by
  simp only [symbolExtraTransitions, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> rfl

/-- The background uses of the symbol demand: the zero-prefix background labels
of band `i`, and the background children of either sign below `max 0 (M + 1) + 1` for
every band-`i` transition of budget `M`, on the owning fringe. -/
def symbolBackgroundUses (C : PacketCore Tag F n b) (i : Fin m) (hi : i.val + 1 < m)
    (R : PacketRequest m n k b) : List (PacketDomainUse m) :=
  ((Finset.univ : Finset (Bool × Fin m)).toList.map fun sl =>
      ({ sign := sl.1, label := ⟨i.castSucc, 0⟩, backgroundNode := some sl.2, owner := i,
         region := .band } : PacketDomainUse m)) ++
    ((bandTransitions i R).flatMap fun t =>
      (Finset.univ : Finset (Bool × Fin m)).toList.flatMap fun sl =>
        ((((C.backgroundAtlas sl.2).tree.children_left_finite true i 0
            (max 0 (t.budget + 1) + 1)).union
          ((C.backgroundAtlas sl.2).tree.children_left_finite false i 0
            (max 0 (t.budget + 1) + 1))).toFinset.toList.map fun a =>
          ({ sign := sl.1, label := PacketLabel.child i 0 a, backgroundNode := some sl.2,
             owner := i, region := .fringe } : PacketDomainUse m)))

open Classical in
/-- The band demand of the owning symbol of band `i` for the request `R`. -/
def symbolDemand (C : PacketCore Tag F n b) (i : Fin m) (hi : i.val + 1 < m)
    (R : PacketRequest m n k b) : PacketRequest m n k b :=
  { R with
    labels := R.labels.filter (fun x => x.2.1.val = i.val) ∪
      {(true, ⟨i.castSucc, 0⟩), (false, ⟨i.castSucc, 0⟩)}
    domainUses := R.domainUses.filter (fun u => decide (u.label.1.val = i.val)) ++
      symbolBackgroundUses C i hi R
    derivatives := jetWords (n + k) (wordBound R + 1)
    derivatives_sublist := by
      intro w hw v hv
      exact mem_jetWords.mpr ((hv.length_le).trans (mem_jetWords.mp hw))
    transitions := bandTransitions i R ++ (bandTransitions i R).flatMap symbolExtraTransitions }

/-- The selected symbol keeps the old band items and their background fringe uses.
At an entering band the deeper transitions use the original parent and the two
zero-prefix parents. Source: 03-separation.tex:132–147; 04-calculus.tex:141–158,291–306. -/
theorem symbolDemand_heldDemandsKept (C : PacketCore Tag F n b) (i : Fin m)
    (hi : i.val + 1 < m) {R Q : PacketRequest m n k b} (kept : WordsItemsKept R Q) :
    WordsItemsKept (symbolDemand C i hi R) (symbolDemand C i hi Q) := by
  classical
  have retained {j : Fin m} (hj : j ∈ R.retainedJoins) {t : TransitionRequest m}
      (ht : t ∈ bandTransitions i Q) (before : t.band ≤ j) : t ∈ bandTransitions i R := by
    obtain ⟨listed, band⟩ := List.mem_filter.mp ht
    exact List.mem_filter.mpr ⟨kept.2.earlierTransitions j hj t listed before, band⟩
  have listedParent {j : Fin m} (hj : j ∈ R.retainedJoins) {t : TransitionRequest m}
      (ht : t ∈ bandTransitions i Q) (before : t.band.val ≤ j.val + 1)
      (fresh : t ∉ bandTransitions i R) :
      (t.sign, (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m)) ∈
        (symbolDemand C i hi R).labels := by
    obtain ⟨listed, band⟩ := List.mem_filter.mp ht
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨kept.2.transitions j hj t listed before (fun old => fresh (List.mem_filter.mpr ⟨old, band⟩)),
        congrArg Fin.val (of_decide_eq_true band)⟩)
  refine ⟨?_, ?_, ?_, kept.2.normalizations, ?_, ?_⟩
  · intro held w mem
    have bound : wordBound Q ≤ wordBound R := Finset.sup_mono (f := List.length) (kept.1 held)
    exact mem_jetWords.mpr ((mem_jetWords.mp mem).trans (Nat.succ_le_succ bound))
  · intro j hj x mem touches
    simp only [symbolDemand, Finset.mem_union, Finset.mem_filter] at mem ⊢
    rcases mem with ⟨asked, band⟩ | root
    · exact Or.inl ⟨kept.2.labels j hj x asked touches, band⟩
    · exact Or.inr root
  · intro j hj u mem touches
    simp only [symbolDemand, symbolBackgroundUses, List.mem_append] at mem ⊢
    rcases mem with asked | root | child
    · obtain ⟨asked, level⟩ := List.mem_filter.mp asked
      exact Or.inl (List.mem_filter.mpr ⟨kept.2.uses j hj u asked touches, level⟩)
    · exact Or.inr (Or.inl root)
    · obtain ⟨t, ht, child⟩ := List.mem_flatMap.mp child
      have before : t.band ≤ j := by
        simp only [List.mem_flatMap, List.mem_map] at child
        obtain ⟨sl, _, a, _, rfl⟩ := child
        have level : t.band = i := of_decide_eq_true (List.mem_filter.mp ht).2
        rw [level]
        rcases touches with earlier | ⟨_, region⟩
        · exact earlier
        · cases region
      exact Or.inr (Or.inr (List.mem_flatMap.mpr ⟨t, retained hj ht before, child⟩))
  · intro j hj t mem before fresh
    simp only [symbolDemand, List.mem_append, List.mem_flatMap] at mem fresh
    rcases mem with old | ⟨old, mem, copy⟩
    · exact listedParent hj old before (fun h => fresh (Or.inl h))
    · have hnot : old ∉ bandTransitions i R := fun h => fresh (Or.inr ⟨old, h, copy⟩)
      have band : old.band = i := of_decide_eq_true (List.mem_filter.mp mem).2
      simp only [symbolExtraTransitions, List.mem_cons, List.not_mem_nil, or_false] at copy
      rcases copy with rfl | rfl | rfl
      · exact listedParent (t := old) hj mem before hnot
      · subst i
        exact Finset.mem_union_right _ (by simp [symbolBackgroundTransition])
      · subst i
        exact Finset.mem_union_right _ (by simp [symbolBackgroundTransition])
  · intro j hj t mem before
    simp only [symbolDemand, List.mem_append, List.mem_flatMap] at mem ⊢
    rcases mem with listed | ⟨old, listed, copy⟩
    · exact Or.inl (retained hj listed before)
    · exact Or.inr ⟨old, retained hj listed ((symbolExtraTransitions_band old t copy).symm ▸ before), copy⟩

#print axioms symbolDemand_heldDemandsKept

/-- A symbol asks for the transitions of the owning band and their
deeper versions. Both come from the same input transition.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
theorem symbolDemand_transitions (C : PacketCore Tag F n b) (i : Fin m) (hi : i.val + 1 < m)
    (L R : PacketRequest m n k b) :
    TransitionOrigins L.transitions R.transitions (symbolDemand C i hi L).transitions
      (symbolDemand C i hi R).transitions := by
  have keep : TransitionOrigins L.transitions R.transitions (bandTransitions i L)
      (bandTransitions i R) := TransitionOrigins.filter (fun t => decide (t.band = i))
  exact keep.append (keep.trans
    (TransitionOrigins.flatMap symbolExtraTransitions symbolExtraTransitions_band))

/-- The prepared list contains the appropriate zero-prefix copy for each sign.
Source: 04-calculus.tex:101–109,141–158,291–306. -/
theorem symbolBackgroundTransition_mem (C : PacketCore Tag F n b) (i : Fin m)
    (hi : i.val + 1 < m) (R : PacketRequest m n k b) {t : TransitionRequest m}
    (ht : t ∈ bandTransitions i R) (sign : Bool) :
    symbolBackgroundTransition t sign ∈ (symbolDemand C i hi R).transitions := by
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, ?_⟩)
  cases sign <;> simp [symbolExtraTransitions]

theorem symbolDemand_derivatives (C : PacketCore Tag F n b) (i : Fin m) (hi : i.val + 1 < m)
    (R : PacketRequest m n k b) : R.derivatives ⊆ (symbolDemand C i hi R).derivatives := by
  intro w hw
  exact mem_jetWords.mpr ((Finset.le_sup (f := List.length) hw).trans (Nat.le_succ _))

theorem bandPart_labels_symbolDemand (C : PacketCore Tag F n b) (i : Fin m) (hi : i.val + 1 < m)
    (R : PacketRequest m n k b) : (bandPart i 0 R).labels ⊆ (symbolDemand C i hi R).labels := by
  classical
  intro x hx
  simp only [bandPart, tailRequested, Finset.mem_filter, Finset.mem_union] at hx
  simp only [symbolDemand, Finset.mem_union, Finset.mem_filter]
  rcases hx with ⟨hx | hx, hb⟩
  · exact Or.inl ⟨hx, hb⟩
  · exact Or.inr hx

theorem bandPart_uses_symbolDemand (C : PacketCore Tag F n b) (i : Fin m) (hi : i.val + 1 < m)
    (R : PacketRequest m n k b) :
    ∀ u ∈ (bandPart i 0 R).domainUses, u ∈ (symbolDemand C i hi R).domainUses := by
  classical
  intro u hu
  exact List.mem_append_left _ hu

/-- The selected band contains all listed labels and all retained uses
of the band part. Source: 04-calculus.tex:95–109,141–158,356–402. -/
theorem bandPart_label_level {p : Fin m} {π : Space p.val} {R : PacketRequest m n k b}
    {sign : Bool} {α : PacketLabel m} (h : (bandPart p π R).RequestedMainLabel sign α) :
    α.1.val = p.val := by
  classical
  rcases h with listed | ⟨v,hv,_,_,rfl,_⟩
  · exact (Finset.mem_filter.mp listed).2
  · exact of_decide_eq_true (List.mem_filter.mp hv).2

/-- On the selected band an owned main occurrence is in the room of
its label, including a use on the preceding fringe.
Source: 03-separation.tex:115–147 and 04-calculus.tex:95–109,141–158. -/
theorem bandPart_use_room {p : Fin m} {π : Space p.val} {R W : PacketRequest m n k b}
    {T : PacketTest F n b W} {sign : Bool} {α : PacketLabel m} {z : ℂ}
    (used : T.MainDemandAt (bandPart p π R) sign α z) :
    z ∈ (T.geometry.room sign p).domain := by
  have level := bandPart_label_level used.requestedMainLabel
  rcases used with ⟨j,β,rfl,_,hz⟩ | ⟨v,_,_,rfl,rfl,ho,hz⟩
  · have eq : j = p := Fin.ext level
    rw [← eq]
    exact hz.1
  · rcases ho with own | ⟨nextBand,fringe⟩ | last
    · have eq : v.owner = p := Fin.ext (own.trans level)
      rw [← eq]
      exact T.ownerRegion_subset_domain _ _ _ hz
    · have hj : v.owner.val + 1 < m := (nextBand.trans level).trans_lt p.isLt
      have eq : (⟨v.owner.val + 1, hj⟩ : Fin m) = p := Fin.ext (nextBand.trans level)
      rw [← eq]
      rw [fringe] at hz
      exact T.geometry.fringe_overlap v.sign v.owner hj hz
    · exact (p.isLt.ne (level.symm.trans last)).elim

/-- The selected prefix uses every zero background at its own band.
Source: 04-calculus.tex:95–109,141–158,356–402. -/
theorem symbolRootBackground (C : PacketCore Tag F n b) (p : Fin m) (hp : p.val + 1 < m)
    (R : PacketRequest m n k b) (sign : Bool) (l : Fin m) :
    (⟨sign, ⟨p.castSucc, 0⟩, some l, p, .band⟩ : PacketDomainUse m) ∈
      (symbolDemand C p hp R).domainUses := by
  apply List.mem_append_right
  unfold symbolBackgroundUses
  apply List.mem_append_left
  exact List.mem_map.mpr ⟨(sign, l), Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩

/-- The same zero background occurs at each point up to the side.
Source: 03-separation.tex:115–147 and 04-calculus.tex:95–109,141–158. -/
theorem symbolRootBackground_used (C : PacketCore Tag F n b) (p : Fin m) (hp : p.val + 1 < m)
    (R : PacketRequest m n k b) {W : PacketRequest m n k b} (T : PacketTest F n b W)
    (sign : Bool) (l : Fin m) {z : ℂ} (hz : z ∈ (T.geometry.room sign p).belowSide) :
    T.BackgroundDemandAt (symbolDemand C p hp R) l sign ⟨p.castSucc, 0⟩ z :=
  ⟨_, symbolRootBackground C p hp R sign l, rfl, rfl, rfl, Or.inl rfl, hz⟩

/-- Transfer that occurrence to the prepared packet.
Source: 04-calculus.tex:46–77,141–158. -/
theorem symbolRootBackground_prepared (C : PacketCore Tag F n b) (p : Fin m) (hp : p.val + 1 < m)
    {R W : PacketRequest m n k b} (hw : (symbolDemand C p hp R).Refines W)
    (T : PacketTest F n b W) (sign : Bool) (l : Fin m) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign p).belowSide) :
    T.BackgroundDemandAt W l sign ⟨p.castSucc, 0⟩ z :=
  ⟨_, hw.2.2.2.1 _ (symbolRootBackground C p hp R sign l), rfl, rfl, rfl, Or.inl rfl, hz⟩

/-- The selected occurrence is in the domain of the band formula,
whose only potentially nonzero raw is the root. Source:
04-calculus.tex:95–109,141–158,356–402. -/
theorem bandPart_domain {p : Fin m} {R W : PacketRequest m n k b}
    {T : PacketTest F n b W} {sign : Bool} {α : PacketLabel m} {z : ℂ}
    {dom : Bool → PacketLabel m → Set ℂ}
    (root : ∀ s, dom s ⟨p.castSucc, 0⟩ = (T.geometry.room s p).domain)
    (off : ∀ s β, β ≠ ⟨p.castSucc, 0⟩ → β.1.val = p.val → dom s β = Set.univ)
    (used : T.MainDemandAt (bandPart p 0 R) sign α z) : z ∈ dom sign α := by
  by_cases eq : α = ⟨p.castSucc, 0⟩
  · rw [eq, root]
    exact bandPart_use_room used
  · rw [off sign α eq (bandPart_label_level used.requestedMainLabel)]
    trivial

end Hilbert16.OwningSymbols
