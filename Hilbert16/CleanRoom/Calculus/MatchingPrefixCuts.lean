import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
/-! # Finite cuts at matching transition prefixes -/

noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.Blueprint

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The use of a child of a transition on the fringe of its band. -/
def mainChildUse (t : TransitionRequest m) (a : ℝ) : PacketDomainUse m :=
  { sign := t.sign, label := PacketLabel.child t.band t.prefixValues a, backgroundNode := none, owner := t.band,
    region := .fringe }

/-- The use of a child of a background at the zero prefix of a band, on the fringe of the band. -/
def backgroundChildUse (l : Fin m) (sign : Bool) (j : Fin m) (a : ℝ) : PacketDomainUse m :=
  { sign := sign, label := PacketLabel.child j 0 a, backgroundNode := some l, owner := j, region := .fringe }

open Classical in
/-- The uses of the children of a transition which the canonical truncations at its budget retain: in the tree of a core, and in the
trees of its backgrounds at the zero prefix when the transition is there. -/
def childUses (K : PacketCore T F n b) (t : TransitionRequest m) : List (PacketDomainUse m) :=
  ((sourcePrefixTruncation K.tree t.sign t.band t.prefixValues t.budget).terms.toList.map (mainChildUse t)) ++
    (List.finRange m).flatMap fun l => [true, false].flatMap fun sign => (List.finRange m).flatMap fun j =>
      if t.Matches sign j 0 then
        (sourcePrefixTruncation (K.backgroundAtlas l).tree sign j 0 t.budget).terms.toList.map (backgroundChildUse l sign j)
      else []

theorem mem_sourcePrefixTruncation {N : ℕ} {c : Space N} {T' : PacketTree m N c} {sign : Bool} {j : Fin m} {α : Space j.val}
    {M a : ℝ} : a ∈ (sourcePrefixTruncation T' sign j α M).terms ↔ a ∈ T'.children sign j α ∧ a < max 0 M + 1 :=
  (sourcePrefixTruncation T' sign j α M).exact_terms a

theorem mainChildUse_mem {K : PacketCore T F n b} {t : TransitionRequest m} {a : ℝ}
    (h : a ∈ (sourcePrefixTruncation K.tree t.sign t.band t.prefixValues t.budget).terms) : mainChildUse t a ∈ childUses K t :=
  List.mem_append_left _ (List.mem_map.mpr ⟨a, Finset.mem_toList.mpr h, rfl⟩)

theorem backgroundChildUse_mem {K : PacketCore T F n b} {t : TransitionRequest m} {l : Fin m} {sign : Bool} {j : Fin m} {a : ℝ}
    (at' : t.Matches sign j 0) (h : a ∈ (sourcePrefixTruncation (K.backgroundAtlas l).tree sign j 0 t.budget).terms) :
    backgroundChildUse l sign j a ∈ childUses K t := by
  classical
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, List.mem_finRange l, List.mem_flatMap.mpr ⟨sign, ?_,
    List.mem_flatMap.mpr ⟨j, List.mem_finRange j, ?_⟩⟩⟩)
  · cases sign <;> simp
  · rw [if_pos at']
    exact List.mem_map.mpr ⟨a, Finset.mem_toList.mpr h, rfl⟩

theorem childUses_cases {K : PacketCore T F n b} {t : TransitionRequest m} {w : PacketDomainUse m} (h : w ∈ childUses K t) :
    (∃ a, a ∈ K.tree.children t.sign t.band t.prefixValues ∧ a < max 0 t.budget + 1 ∧ w = mainChildUse t a) ∨
      ∃ l sign j a, t.Matches sign j 0 ∧ a ∈ (K.backgroundAtlas l).tree.children sign j 0 ∧ a < max 0 t.budget + 1 ∧
        w = backgroundChildUse l sign j a := by
  classical
  rcases List.mem_append.mp h with h | h
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    have ha' := mem_sourcePrefixTruncation.mp (Finset.mem_toList.mp ha)
    exact Or.inl ⟨a, ha'.1, ha'.2, rfl⟩
  · obtain ⟨l, -, h⟩ := List.mem_flatMap.mp h
    obtain ⟨sign, -, h⟩ := List.mem_flatMap.mp h
    obtain ⟨j, -, h⟩ := List.mem_flatMap.mp h
    by_cases at' : t.Matches sign j 0
    · rw [if_pos at'] at h
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
      have ha' := mem_sourcePrefixTruncation.mp (Finset.mem_toList.mp ha)
      exact Or.inr ⟨l, sign, j, a, at', ha'.1, ha'.2, rfl⟩
    · rw [if_neg at'] at h
      exact (List.not_mem_nil h).elim

/-- The children of a transition are children at a larger budget. -/
theorem childUses_budget {K : PacketCore T F n b} {t : TransitionRequest m} {B : ℝ} (le : t.budget ≤ B) {w : PacketDomainUse m}
    (h : w ∈ childUses K t) : w ∈ childUses K { t with budget := B } := by
  have cut : max 0 t.budget + 1 ≤ max 0 B + 1 := by
    have := max_le_max (le_refl (0 : ℝ)) le
    linarith
  rcases childUses_cases h with ⟨a, ha, lt, rfl⟩ | ⟨l, sign, j, a, at', ha, lt, rfl⟩
  · exact mainChildUse_mem (t := { t with budget := B }) (mem_sourcePrefixTruncation.mpr ⟨ha, lt.trans_le cut⟩)
  · exact backgroundChildUse_mem (t := { t with budget := B }) at' (mem_sourcePrefixTruncation.mpr ⟨ha, lt.trans_le cut⟩)

/-- The demands with the uses of the children of their transitions. -/
def closeChildren (K : PacketCore T F n b) (Q : PacketRequest m n k b) : PacketRequest m n k b :=
  { Q with domainUses := Q.domainUses ++ Q.transitions.flatMap (childUses K) }

theorem childUses_owner {K : PacketCore T F n b} {t : TransitionRequest m} {u : PacketDomainUse m}
    (used : u ∈ childUses K t) : u.owner = t.band ∧ u.region = .fringe := by
  rcases childUses_cases used with ⟨_, _, _, rfl⟩ | ⟨_, _, j, _, atZero, _, _, rfl⟩
  · exact ⟨rfl, rfl⟩
  · have eq : t.band.val = j.val := congrArg (fun key : PacketLabel m => key.1.val) atZero.2
    exact ⟨Fin.ext eq.symm, rfl⟩

/-- Add only the finite children of newly requested transitions. Children
on a matching background transition retain the owner of the transition.
Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:141–158,280–304. -/
def closeNewChildren (K : PacketCore T F n b) (R Q : PacketRequest m n k b) :
    PacketRequest m n k b := by
  classical
  exact { Q with domainUses := Q.domainUses ++
    (Q.transitions.filter fun t => decide (t ∉ R.transitions)).flatMap (childUses K) }

/-- The appended cuts preserve all the original requests and controls. -/
theorem refines_closeNewChildren (K : PacketCore T F n b) (R Q : PacketRequest m n k b) :
    Q.Refines (closeNewChildren K R Q) :=
  ⟨Finset.Subset.rfl, Finset.Subset.rfl, Finset.Subset.rfl, fun _ mem => List.mem_append_left _ mem,
    le_rfl, fun _ => le_rfl, fun _ mem => mem, Finset.Subset.rfl, le_rfl, le_rfl, le_rfl,
    Set.Subset.rfl, Set.Subset.rfl, fun _ mem => mem⟩

private theorem closeNewChildren_uses {K : PacketCore T F n b} {R Q : PacketRequest m n k b}
    {u : PacketDomainUse m} (mem : u ∈ (closeNewChildren K R Q).domainUses) :
    u ∈ Q.domainUses ∨ ∃ t ∈ Q.transitions, t ∉ R.transitions ∧ u ∈ childUses K t := by
  classical
  rcases List.mem_append.mp mem with old | added
  · exact Or.inl old
  obtain ⟨t, h, child⟩ := List.mem_flatMap.mp added
  have item := List.mem_filter.mp h
  exact Or.inr ⟨t, item.1, of_decide_eq_true item.2, child⟩

/-- A child reads the prefix of its transition at every depth up to the band
of the transition. -/
private theorem child_atDepth {j : Fin m} (α : Space j.val) (a : ℝ) {d : ℕ}
    (bound : d ≤ (PacketLabel.child j α a).1.val) (before : d ≤ j.val) :
    (PacketLabel.child j α a).atDepth d bound = PacketLabel.atDepth ⟨j.castSucc, α⟩ d before := by
  change Sigma.mk (⟨d, _⟩ : Fin (m + 1)) _ = Sigma.mk (⟨d, _⟩ : Fin (m + 1)) _
  congr 1
  funext i
  let index : Fin j.val := ⟨i.val, i.isLt.trans_le before⟩
  change (Fin.snoc α a : Space (j.val + 1)) index.castSucc = α index
  rw [Fin.snoc_castSucc]

/-- A child of a zero prefix reads the zero prefix at every depth up to its band. -/
private theorem child_atDepth_zero {j : Fin m} (a : ℝ) {d : ℕ}
    (bound : d ≤ (PacketLabel.child j 0 a).1.val) (before : d ≤ j.val) :
    ((PacketLabel.child j 0 a).atDepth d bound).2 = 0 := by
  rw [child_atDepth 0 a bound before]
  rfl

/-- The parent of a new transition beyond a held join has its entering prefix
in the earlier request. Source: 03-separation.tex:132–147,191–205. -/
private theorem transition_entry {R Q : PacketRequest m n k b} (held : HeldDemandsKept R Q)
    {j : Fin m} (joined : j ∈ R.retainedJoins) {t : TransitionRequest m} (asked : t ∈ Q.transitions)
    (fresh : t ∉ R.transitions) (before : j.val + 1 ≤ t.band.val) :
    (t.sign, PacketLabel.atDepth (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m) (j.val + 1) before) ∈ R.labels := by
  rcases before.eq_or_lt with entering | deeper
  · have listed := held.items.transitions j joined t asked entering.ge fresh
    have same : PacketLabel.atDepth (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m) (j.val + 1) before =
        ⟨t.band.castSucc, t.prefixValues⟩ := by
      have full : ∀ {d : ℕ} (depth : d = t.band.val) (bound : d ≤ t.band.val),
          PacketLabel.atDepth (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m) d bound =
            ⟨t.band.castSucc, t.prefixValues⟩ := by
        intro d depth bound
        subst depth
        rfl
      exact full entering before
    rw [same]
    exact listed
  · exact (held.entries j joined).2.2 t asked fresh deeper

/-- A new transition contributes only on its own fringe, which is beyond
every held join. Source: 03-separation.tex:132–147,191–205;
04-calculus.tex:223–241,291–313. -/
theorem closeNewChildren_held {K : PacketCore T F n b} {R Q : PacketRequest m n k b}
    (held : HeldDemandsKept R Q) :
    HeldDemandsKept R (closeNewChildren K R Q) := by
  refine ⟨held.words, ⟨held.items.labels, ?_, held.items.normalizations, held.items.transitions,
    held.items.earlierTransitions⟩, fun j hj => ⟨(held.entries j hj).1, ?_, (held.entries j hj).2.2⟩⟩
  · intro j hj u mem touch
    rcases closeNewChildren_uses mem with old | ⟨t, asked, fresh, child⟩
    · exact held.items.uses j hj u old touch
    obtain ⟨owner, fringe⟩ := childUses_owner child
    rcases touch with before | ⟨_, band⟩
    · exact (fresh (held.items.earlierTransitions j hj t asked (owner ▸ before))).elim
    · cases fringe.symm.trans band
  · intro u mem new owned later
    rcases closeNewChildren_uses mem with old | ⟨t, asked, fresh, child⟩
    · exact (held.entries j hj).2.1 u old new owned later
    rcases childUses_cases child with ⟨a, _, _, rfl⟩ | ⟨l, sign, i, a, _, _, _, rfl⟩
    · right
      have before : j.val + 1 ≤ t.band.val := Nat.succ_le_of_lt later
      have depth : min (PacketLabel.child t.band t.prefixValues a).1.val (j.val + 1) ≤ t.band.val :=
        (min_le_right _ _).trans before
      change (t.sign, (PacketLabel.child t.band t.prefixValues a).atDepth
        (min (PacketLabel.child t.band t.prefixValues a).1.val (j.val + 1)) _) ∈ R.labels
      have value : min (PacketLabel.child t.band t.prefixValues a).1.val (j.val + 1) = j.val + 1 :=
        min_eq_right (before.trans (Nat.le_succ _))
      have paid := transition_entry held hj asked fresh before
      have same : ∀ {d : ℕ} (eq : d = j.val + 1) (bound : d ≤ t.band.val),
          PacketLabel.atDepth (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m) d bound =
            PacketLabel.atDepth ⟨t.band.castSucc, t.prefixValues⟩ (j.val + 1) before := by
        intro d eq bound
        subst eq
        rfl
      have read := (child_atDepth t.prefixValues a (min_le_left _ _) depth).trans (same value depth)
      exact (congrArg (fun label => (t.sign, label) ∈ R.labels) read).mpr paid
    · left
      have before : j.val + 1 ≤ i.val := Nat.succ_le_of_lt later
      exact child_atDepth_zero a (min_le_left _ _) ((min_le_right _ _).trans before)

end Hilbert16.CleanRoom.Series
