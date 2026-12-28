import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.AncestorsAnnounced
import Hilbert16.OwningSymbols.ChildAncestorProjectionCheck
import Hilbert16.OwningSymbols.Pending.BandOwnedEntryPrefixes
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.PreparedPolynomialHeld
import Hilbert16.PacketCalculus.SourcePrefixRestriction
import Hilbert16.PacketCalculus.SourceRequirements
/-! # Entering prefixes of polynomial source requests

Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:245–313.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint

open Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem labelAtDepth_full {l : PacketLabel m} {d : ℕ}
    (depth : d = l.1.val) (bound : d ≤ l.1.val) :
    labelAtDepth l d bound = l := by
  subst d
  cases l
  rfl

private theorem labelAtDepth_eq {l : PacketLabel m} {d e : ℕ}
    (eq : d = e) (hd : d ≤ l.1.val) (he : e ≤ l.1.val) :
    labelAtDepth l d hd = labelAtDepth l e he := by
  subst d
  rfl

private theorem labelAtDepth_entry {j : Fin m} {l : PacketLabel m}
    (earlier : j.val + 1 < l.1.val) :
    labelAtDepth l (min l.1.val (j.val + 1)) (min_le_left _ _) = enteringPrefix j l earlier :=
  labelAtDepth_eq (min_eq_right earlier.le) (min_le_left _ _) earlier.le

private theorem childEntry_eq_parentEntry (t : TransitionRequest m) (a : ℝ) (j : Fin m)
    (earlier : j < t.band) :
    let parent : PacketLabel m := ⟨t.band.castSucc, t.prefixValues⟩
    let child := PacketLabel.child t.band t.prefixValues a
    labelAtDepth child (min child.1.val (j.val + 1)) (min_le_left _ _) =
      labelAtDepth parent (min parent.1.val (j.val + 1)) (min_le_left _ _) := by
  let d := j.val + 1
  have hp : d ≤ t.band.val := Nat.succ_le_of_lt earlier
  have hc : d ≤ (PacketLabel.child t.band t.prefixValues a).1.val := hp.trans (Nat.le_succ _)
  let parent : PacketLabel m := ⟨t.band.castSucc, t.prefixValues⟩
  let child := PacketLabel.child t.band t.prefixValues a
  change labelAtDepth child (min child.1.val d) _ = labelAtDepth parent (min parent.1.val d) _
  have same : labelAtDepth child d hc = labelAtDepth parent d hp := by
    change Sigma.mk (⟨d, _⟩ : Fin (m + 1)) _ = Sigma.mk (⟨d, _⟩ : Fin (m + 1)) _
    congr 1
    funext i
    let index : Fin t.band.val := ⟨i.val, i.isLt.trans_le hp⟩
    change (Fin.snoc t.prefixValues a : Space (t.band.val + 1)) index.castSucc =
      t.prefixValues index
    rw [Fin.snoc_castSucc]
  exact (labelAtDepth_eq (min_eq_right hc) (min_le_left _ _) hc).trans
    (same.trans (labelAtDepth_eq (min_eq_right hp) (min_le_left _ _) hp).symm)

private theorem transition_label_entry {R Q : PacketRequest m n k b}
    (kept : HeldItemsCovered R Q) (entries : HeldOwnedEntryPrefixes R Q)
    {j : Fin m} (joined : j ∈ R.retainedJoins) (t : TransitionRequest m)
    (selected : t ∈ Q.transitions) (fresh : t ∉ R.transitions) (_later : j < t.band) :
    let l : PacketLabel m := ⟨t.band.castSucc, t.prefixValues⟩
    (t.sign, labelAtDepth l (min l.1.val (j.val + 1)) (min_le_left _ _)) ∈ R.labels := by
  let l : PacketLabel m := ⟨t.band.castSucc, t.prefixValues⟩
  change (t.sign, labelAtDepth l (min l.1.val (j.val + 1)) _) ∈ R.labels
  by_cases strict : j.val + 1 < t.band.val
  · rw [labelAtDepth_entry (l := l) (j := j) strict]
    exact (entries j joined).2.2 t selected fresh strict
  · have bound : t.band.val ≤ j.val + 1 := Nat.le_of_not_gt strict
    rw [labelAtDepth_full (l := l) (min_eq_left bound)]
    exact kept.transitions j joined t selected bound fresh


theorem polyTransitionClosure_entryPrefixes {C : PacketCore Tag F n b} {s : ℕ}
    (A : PacketTuple C s) (p : PacketPolynomial s) {R Q : PacketRequest m n k b}
    (kept : HeldItemsCovered R Q) (entries : HeldOwnedEntryPrefixes R Q) :
    HeldOwnedEntryPrefixes (polyTransitionClosure A p R) (polyTransitionClosure A p Q) := by
  intro j joined
  change j ∈ R.retainedJoins at joined
  obtain ⟨labels, uses, transitions⟩ := entries j joined
  refine ⟨?_, ?_, ?_⟩
  · intro x new fresh deeper
    rcases Finset.mem_union.mp new with new | parent
    · exact Finset.mem_union_left _ (labels x new (fun old => fresh (Finset.mem_union_left _ old)) deeper)
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp parent)
      have tnew : t ∉ R.transitions := fun old => fresh (Finset.mem_union_right _
        (List.mem_toFinset.mpr (List.mem_map_of_mem old)))
      exact Finset.mem_union_left _ (transitions t ht tnew deeper)
  · intro u new fresh owned later
    rcases List.mem_append.mp new with new | children
    · exact (uses u new (fun old => fresh (List.mem_append_left _ old)) owned later).imp
        id (Finset.mem_union_left _)
    · right
      obtain ⟨t, ht, used⟩ := List.mem_flatMap.mp children
      have tnew : t ∉ R.transitions := fun old => fresh (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨t, old, used⟩))
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp used
      change j < t.band at later
      change (t.sign, labelAtDepth (PacketLabel.child t.band t.prefixValues a)
        (min (PacketLabel.child t.band t.prefixValues a).1.val (j.val + 1)) _) ∈
          (polyTransitionClosure A p R).labels
      rw [childEntry_eq_parentEntry t a j later]
      exact Finset.mem_union_left _ (transition_label_entry kept entries joined t ht tnew later)
  · intro t selected fresh deeper
    exact Finset.mem_union_left _ (transitions t selected fresh deeper)


/-- Restricting a raw source of a listed output prefix gives a raw source
of its already announced entering prefix. -/
private theorem polySourceLabel_restrict {C : PacketCore Tag F n b} {s : ℕ}
    (A : PacketTuple C s) (p : PacketPolynomial s) (R : PacketRequest m n k b)
    {sign : Bool} {α : PacketLabel m} {β : Space α.1.val} {d : ℕ}
    (before : d ≤ α.1.val) (used : β ∈ polyRawSourcePrefixes A sign p α.1 α.2)
    (listed : (sign, labelAtDepth α d before) ∈ R.labels) :
    (sign, labelAtDepth ⟨α.1, β⟩ d before) ∈ (polySourceRequest A p R).labels := by
  let depth : Fin (m + 1) := ⟨d, before.trans_lt α.1.isLt⟩
  have raw := polyRawSourcePrefixes_restrict A sign p (d' := depth) before used
  apply Finset.mem_union_right
  exact Finset.mem_biUnion.mpr ⟨_, listed, Finset.mem_image.mpr ⟨_, raw, rfl⟩⟩

/-- A new polynomial source label beyond the entering band restricts to a
listed original source of that entering prefix. -/
theorem polySourceRequest_labelEntry {C : PacketCore Tag F n b} {s : ℕ}
    (A : PacketTuple C s) (p : PacketPolynomial s) {R Q : PacketRequest m n k b}
    (entries : HeldOwnedEntryPrefixes R Q) (j : Fin m) (joined : j ∈ R.retainedJoins)
    (x : Bool × PacketLabel m) (selected : x ∈ (polySourceRequest A p Q).labels)
    (fresh : x ∉ (polySourceRequest A p R).labels) (deeper : j.val + 1 < x.2.1.val) :
    (x.1, enteringPrefix j x.2 deeper) ∈ (polySourceRequest A p R).labels := by
  rcases Finset.mem_union.mp selected with output | raw
  · exact Finset.mem_union_left _ ((entries j joined).1 x output
      (fun old => fresh (Finset.mem_union_left _ old)) deeper)
  · obtain ⟨source, sourceListed, used⟩ := Finset.mem_biUnion.mp raw
    obtain ⟨β, prefixMember, rfl⟩ := Finset.mem_image.mp used
    have later : j.val + 1 < source.2.1.val := deeper
    have announced := (entries j joined).1 source sourceListed
      (fun old => fresh (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨source, old, Finset.mem_image.mpr ⟨β, prefixMember, rfl⟩⟩))) later
    exact polySourceLabel_restrict A p R (α := source.2) later.le prefixMember announced

/-- Each new polynomial transition beyond the entering band comes from an
actual transition, and its raw operand restricts to that transition's
announced entering prefix. -/
theorem polySourceRequest_transitionEntry {C : PacketCore Tag F n b} {s : ℕ}
    (A : PacketTuple C s) (p : PacketPolynomial s) {R Q : PacketRequest m n k b}
    (entries : HeldOwnedEntryPrefixes R Q) (j : Fin m) (joined : j ∈ R.retainedJoins)
    (u : TransitionRequest m) (selected : u ∈ (polySourceRequest A p Q).transitions)
    (fresh : u ∉ (polySourceRequest A p R).transitions) (deeper : j.val + 1 < u.band.val) :
    (u.sign, enteringPrefix j ⟨u.band.castSucc, u.prefixValues⟩ deeper) ∈
      (polySourceRequest A p R).labels := by
  rcases List.mem_append.mp selected with output | raw
  · exact Finset.mem_union_left _ ((entries j joined).2.2 u output
      (fun old => fresh (List.mem_append_left _ old)) deeper)
  · obtain ⟨t, transition, e, β, budget, source, rfl⟩ :=
      (mem_polySourceTransitions A p Q u).mp raw
    have tnew : t ∉ R.transitions := fun old => fresh (List.mem_append_right _
      ((mem_polySourceTransitions A p R ⟨t.sign, t.band, β, budget⟩).mpr
        ⟨t, old, e, β, budget, source, rfl⟩))
    have operand := polyTransitionSource_parent_mem A t.sign p t.band t.prefixValues t.budget
      source (by simp [polyRawSourcePrefixes] :
        β ∈ polyRawSourcePrefixes A t.sign (.input e) t.band.castSucc β)
    exact polySourceLabel_restrict A p R deeper.le operand
      ((entries j joined).2.2 t transition tnew deeper)

private theorem polyRawChildSource_restrict {C : PacketCore Tag F n b} {s : ℕ}
    (A : PacketTuple C s) (t : TransitionRequest m) (q : PacketPolynomial s)
    (α : Space t.band.val) (a : ℝ) (β : Space (t.band.val + 1))
    (used : β ∈ polyRawSourcePrefixes A t.sign q
      (PacketLabel.child t.band α a).1 (Fin.snoc α a)) :
    Fin.init β ∈ polyRawSourcePrefixes A t.sign q t.band.castSucc α := by
  have before : t.band.castSucc.val ≤ (PacketLabel.child t.band α a).1.val := Nat.le_succ _
  have parent := polyRawSourcePrefixes_restrict A t.sign q (d' := t.band.castSucc) before used
  change Fin.init β ∈ polyRawSourcePrefixes A t.sign q t.band.castSucc
    (Fin.init (Fin.snoc α a : Space (t.band.val + 1)))
    at parent
  simpa only [Fin.init_snoc] using parent

private theorem rawChildEntry_eq_parent (t : TransitionRequest m) (β : Space (t.band.val + 1))
    (j : Fin m) (earlier : j < t.band) :
    let l : PacketLabel m := ⟨⟨t.band.val + 1, Nat.succ_lt_succ t.band.isLt⟩, β⟩
    let p : PacketLabel m := ⟨t.band.castSucc, Fin.init β⟩
    labelAtDepth l (min l.1.val (j.val + 1)) (min_le_left _ _) =
      labelAtDepth p (min p.1.val (j.val + 1)) (min_le_left _ _) := by
  let T : TransitionRequest m := { t with prefixValues := Fin.init β }
  simpa only [T, PacketLabel.child, Fin.snoc_init_self] using
    childEntry_eq_parentEntry T (β (Fin.last t.band.val)) j earlier

/-- The selected polynomial source map keeps the same entering prefixes.
Generated raw labels and uses restrict through the original finite factor
fibers. For a transition child the restriction first returns to its own
source parent's band. -/
theorem polySourceRequest_entryPrefixes {C : PacketCore Tag F n b} {s : ℕ}
    (A : PacketTuple C s) (p : PacketPolynomial s) {R Q : PacketRequest m n k b}
    (kept : HeldItemsCovered R Q) (entries : HeldOwnedEntryPrefixes R Q)
    (zeroListedOrPreserved :
      (∀ sign (d : Fin m), (sign, (⟨d.castSucc, 0⟩ : PacketLabel m)) ∈ R.labels) ∨
      (∀ sign d (α β : Space d.val), β ∈ polyRawSourcePrefixes A sign p d α → β = α)) :
    HeldOwnedEntryPrefixes (polySourceRequest A p R) (polySourceRequest A p Q) := by
  classical
  intro j joined
  change j ∈ R.retainedJoins at joined
  obtain ⟨labels, uses, _⟩ := entries j joined
  refine ⟨polySourceRequest_labelEntry A p entries j joined, ?_,
    polySourceRequest_transitionEntry A p entries j joined⟩
  intro u selected fresh owned later
  change u ∈ Q.domainUses ++ polySourceDomainUses A p Q.domainUses ++
    polySourceDomainUses A p Q.mainBandUses ++ Q.transitions.flatMap (polySourceTransitionUsesAt A p)
    at selected
  simp only [List.mem_append] at selected
  rcases selected with ((literal | raw) | band) | transition
  · exact (uses u literal (fun old =>
      fresh (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ old)))) owned later).imp
      id (Finset.mem_union_left _)
  · obtain ⟨v, used, read⟩ := List.mem_flatMap.mp raw
    have old : v ∉ R.domainUses := fun old => fresh
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨v, old, read⟩))))
    rcases hb : v.backgroundNode with _ | node
    · simp only [hb] at read
      obtain ⟨β, member, rfl⟩ := List.mem_map.mp read
      let d : Fin m := ⟨min v.label.1.val (j.val + 1),
        (min_le_right _ _).trans_lt ((Nat.succ_le_of_lt later).trans_lt v.owner.isLt)⟩
      rcases uses v used old owned later with zero | announced
      · rcases zeroListedOrPreserved with zeroListed | preserved
        · right
          have prior : (v.sign, labelAtDepth v.label d.val (min_le_left _ _)) ∈ R.labels := by
            convert zeroListed v.sign d using 1
            exact congrArg (Prod.mk v.sign) (Sigma.ext rfl (heq_of_eq zero))
          exact polySourceLabel_restrict A p R (min_le_left _ _) (Finset.mem_toList.mp member) prior
        · left
          have eq := preserved v.sign v.label.1 v.label.2 β (Finset.mem_toList.mp member)
          subst β
          exact zero
      · exact Or.inr (polySourceLabel_restrict A p R (min_le_left _ _)
          (Finset.mem_toList.mp member) announced)
    · simp [hb] at read
  · right
    obtain ⟨v, used, read⟩ := List.mem_flatMap.mp band
    obtain ⟨_, listed, hb, _, _⟩ := PacketRequest.mem_mainBandUses used
    have absent : (v.sign, v.label) ∉ R.labels := by
      intro earlier
      have prior : v ∈ R.mainBandUses := by
        obtain ⟨key, _, item⟩ := List.mem_flatMap.mp used
        have same : key = (v.sign, v.label) := by
          split_ifs at item
          · obtain rfl := List.mem_singleton.mp item
            rfl
          · exact (List.not_mem_nil item).elim
        exact List.mem_flatMap.mpr ⟨key, Finset.mem_toList.mpr (same.symm ▸ earlier), item⟩
      exact fresh (List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨v, prior, read⟩)))
    have deeper : j.val + 1 < v.label.1.val := lt_of_not_ge (fun before =>
      absent (kept.labels j joined _ listed (Or.inl before)))
    simp only [hb] at read
    obtain ⟨β, member, rfl⟩ := List.mem_map.mp read
    exact polySourceLabel_restrict A p R (min_le_left _ _) (Finset.mem_toList.mp member)
      (by rw [labelAtDepth_entry deeper]; exact labels _ listed absent deeper)
  · right
    obtain ⟨t, hT, used⟩ := List.mem_flatMap.mp transition
    have tnew : t ∉ R.transitions := fun old =>
      fresh (List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, old, used⟩))
    obtain ⟨q, source, atSource⟩ := List.mem_flatMap.mp used
    rcases List.mem_append.mp atSource with parent | children
    · obtain ⟨β, member, rfl⟩ := List.mem_map.mp parent
      have operand := polyTransitionSource_parent_mem A t.sign p t.band t.prefixValues t.budget
        source (Finset.mem_toList.mp member)
      exact polySourceLabel_restrict A p R (α := ⟨t.band.castSucc, t.prefixValues⟩)
        (min_le_left _ _) operand
        (transition_label_entry kept entries joined t hT tnew later)
    · obtain ⟨a, _, child⟩ := List.mem_flatMap.mp children
      obtain ⟨β, member, rfl⟩ := List.mem_map.mp child
      have parent := polyRawChildSource_restrict A t q.1 q.2.1 a β (Finset.mem_toList.mp member)
      have operand := polyTransitionSource_parent_mem A t.sign p t.band t.prefixValues t.budget
        source parent
      change j < t.band at later
      change (t.sign, labelAtDepth
        (⟨⟨t.band.val + 1, Nat.succ_lt_succ t.band.isLt⟩, β⟩ : PacketLabel m)
        (min (t.band.val + 1) (j.val + 1)) _) ∈
        (polySourceRequest A p R).labels
      rw [rawChildEntry_eq_parent t β j later]
      exact polySourceLabel_restrict A p R (α := ⟨t.band.castSucc, t.prefixValues⟩)
        (min_le_left _ _) operand
        (transition_label_entry kept entries joined t hT tnew later)

/-- The fixed zero labels announce both signed zeros of every band. -/
theorem zeroLabel_mem_fixedZeroLabels (sign : Bool) (d : Fin m) :
    (sign, (⟨d.castSucc, 0⟩ : PacketLabel m)) ∈ fixedZeroLabels m := by
  classical
  refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨⟨sign, ⟨d.castSucc, 0⟩, none, d, .band⟩, ?_, rfl⟩)
  exact List.mem_flatMap.mpr ⟨sign, by cases sign <;> simp,
    List.mem_map.mpr ⟨d, List.mem_finRange d, rfl⟩⟩

end Hilbert16.Blueprint

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Closing the transitions of a polynomial output passes the whole held guard on.
Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:291–313. -/
theorem polyTransitionClosure_heldDemandsKept (A : PacketTuple C s) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b} (kept : HeldDemandsKept R Q) :
    HeldDemandsKept (polyTransitionClosure A p R) (polyTransitionClosure A p Q) :=
  ⟨kept.words, polyTransitionClosure_heldItemsCovered A p kept.items,
    polyTransitionClosure_entryPrefixes A p kept.items kept.entries⟩

/-- The raw polynomial sources pass the whole held guard on when the earlier
request announces the zero labels: a zero output prefix can be the sum of two
nonzero prefixes of the factors, which these labels announce.
Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:245–313. -/
theorem polySourceRequest_heldDemandsKept (A : PacketTuple C s) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b} (zeros : fixedZeroLabels m ⊆ R.labels)
    (kept : HeldDemandsKept R Q) :
    HeldDemandsKept (polySourceRequest A p R) (polySourceRequest A p Q) :=
  ⟨kept.words, polySourceRequest_heldItemsCovered A p kept.items,
    polySourceRequest_entryPrefixes A p kept.items kept.entries
      (Or.inl fun sign d => zeros (zeroLabel_mem_fixedZeroLabels sign d))⟩

/-- The ordinary source request of a polynomial keeps the held demands.
Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:245–313. -/
theorem polyOrdinarySourceRequest_afterClosure_keepsHeld (A : PacketTuple C s)
    (p : PacketPolynomial s) :
    PreparationKeepsHeld C (fun R => polyOrdinarySourceRequest A p (polyTransitionClosure A p R)) := by
  intro R Q zeros kept
  have paid := polySourceRequest_heldDemandsKept A p
    (zeros.1.trans (polyTransitionClosure_refines A p R).1)
    (polyTransitionClosure_heldDemandsKept A p kept)
  exact ⟨polyOrdinarySourceRequest_afterClosure_heldItems A p kept.items, paid.entries⟩

#print axioms polyTransitionClosure_heldDemandsKept
#print axioms polySourceRequest_heldDemandsKept
#print axioms polyOrdinarySourceRequest_afterClosure_keepsHeld

end Hilbert16.PacketCalculus
