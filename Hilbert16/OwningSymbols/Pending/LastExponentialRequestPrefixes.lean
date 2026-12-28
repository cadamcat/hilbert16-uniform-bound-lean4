import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.AncestorsAnnounced
import Hilbert16.OwningSymbols.ChildAncestorProjectionCheck
import Hilbert16.OwningSymbols.Pending.ArithmeticDemandUnderPrefix
import Hilbert16.OwningSymbols.Pending.BackgroundRequestUnderPrefix
import Hilbert16.OwningSymbols.Pending.BandOwnedEntryPrefixes
import Hilbert16.OwningSymbols.Pending.BandTerminalOrigins
import Hilbert16.OwningSymbols.Pending.BandUseOrigins
import Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
import Hilbert16.OwningSymbols.Pending.RequestUnderPrefix
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.Tails
import Hilbert16.OwningSymbols.WordsItemsKept
/-! # Held requests of the last background exponential

Source: 03-separation.tex:132–147 and 04-calculus.tex:141–158,315–354.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint
open private lastLeaf lastLeaf_ne lastExpDemand lastExpExtraUses deeperTransition
  from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
open private tailRequested_keepsOwnedEntryPrefixesAt
  from Hilbert16.OwningSymbols.Pending.BandOwnedEntryPrefixes

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The last-band background reserves use the same held items as the live request.
The changed transition budget still belongs to the last band. Source: 03-separation.tex:132–147;
04-calculus.tex:141–158,315–354. -/
theorem lastExpDemand_heldDemandsKept (C : PacketCore Tag F n b) (p l : Fin m)
    (hlast : p.val + 1 = m) {R Q : PacketRequest m n k b} (hQ : PrefixTailRequest p 0 Q)
    (kept : WordsItemsKept R Q) : WordsItemsKept (lastExpDemand C p l R) (lastExpDemand C p l Q) := by
  classical
  have band (t : TransitionRequest m) (ht : t ∈ Q.transitions) : t.band = p := by
    apply Fin.ext
    have lower := (Fin.le_iff_val_le_val.mp (hQ.2 t ht).1)
    have upper := t.band.isLt
    omega
  have transitions {j : Fin m} (hj : j ∈ R.retainedJoins) {t : TransitionRequest m}
      (ht : t ∈ Q.transitions ++ Q.transitions.map deeperTransition) (before : t.band ≤ j) :
      t ∈ R.transitions ++ R.transitions.map deeperTransition := by
    rcases List.mem_append.mp ht with asked | copy
    · exact List.mem_append_left _ (kept.2.earlierTransitions j hj t asked before)
    · obtain ⟨parent, asked, rfl⟩ := List.mem_map.mp copy
      exact List.mem_append_right _ (List.mem_map_of_mem (kept.2.earlierTransitions j hj parent asked before))
  refine ⟨kept.1, ?_, ?_, kept.2.normalizations, ?_, fun _ joined _ asked before =>
    transitions joined asked before⟩
  · intro j hj x mem touches
    rcases Finset.mem_union.mp mem with asked | root
    · exact Finset.mem_union_left _ (kept.2.labels j hj x asked touches)
    · exact Finset.mem_union_right _ root
  · intro j hj u mem touches
    simp only [lastExpDemand, lastExpExtraUses, List.mem_append] at mem ⊢
    rcases mem with asked | (root | copy) | child
    · exact Or.inl (kept.2.uses j hj u asked touches)
    · exact Or.inr (Or.inl (Or.inl root))
    · obtain ⟨v, hv, values⟩ := List.mem_flatMap.mp copy
      obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.mp values
      obtain ⟨asked, main⟩ := List.mem_filter.mp hv
      exact Or.inr (Or.inl (Or.inr (List.mem_flatMap.mpr
        ⟨v, List.mem_filter.mpr ⟨kept.2.uses j hj v asked touches, main⟩,
          List.mem_map.mpr ⟨b₀, hb₀, rfl⟩⟩)))
    · obtain ⟨t, ht, child⟩ := List.mem_flatMap.mp child
      have before : t.band ≤ j := by
        have last : t.band = p := by
          rcases List.mem_append.mp ht with old | deep
          · exact band t old
          · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp deep
            exact band v hv
        rw [last]
        obtain ⟨sign, _, values⟩ := List.mem_flatMap.mp child
        obtain ⟨b₀, _, rfl⟩ := List.mem_map.mp values
        rcases touches with earlier | ⟨_, region⟩
        · exact earlier
        · cases region
      exact Or.inr (Or.inr (List.mem_flatMap.mpr ⟨t, transitions hj ht before, child⟩))
  · intro j hj t mem before fresh
    change t ∈ Q.transitions ++ Q.transitions.map deeperTransition at mem
    change t ∉ R.transitions ++ R.transitions.map deeperTransition at fresh
    rcases List.mem_append.mp mem with asked | copy
    · exact Finset.mem_union_left _ (kept.2.transitions j hj t asked before
        (fun old => fresh (List.mem_append_left _ old)))
    · obtain ⟨parent, asked, rfl⟩ := List.mem_map.mp copy
      exact Finset.mem_union_left _ (kept.2.transitions j hj parent asked before
        (fun old => fresh (List.mem_append_right _ (List.mem_map_of_mem old))))

private theorem lastLeaf_underZeroPrefix {j p : Fin m} (earlier : j ≤ p) (a : ℝ) :
    UnderPrefix j 0 (PacketLabel.leaf m (lastLeaf p a)) := by
  refine ⟨j.isLt.le, fun x => ?_⟩
  have before : x.val < p.val := x.isLt.trans_le (Fin.le_iff_val_le_val.mp earlier)
  exact lastLeaf_ne p a (Fin.ne_of_lt (Fin.lt_def.mpr before))

theorem lastExpDemand_underZeroPrefix (C : PacketCore Tag F n b) {j p : Fin m} (node : Fin m)
    (earlier : j ≤ p) {R : PacketRequest m n k b} (input : RequestUnderPrefix j 0 R) :
    RequestUnderPrefix j 0 (lastExpDemand C p node R) := by
  have root : UnderPrefix j 0 (⟨p.castSucc, 0⟩ : PacketLabel m) :=
    ⟨Fin.le_iff_val_le_val.mp earlier, fun _ => rfl⟩
  refine ⟨(tailRequested_underPrefix input root).labels, ?_, ?_⟩
  · intro u used
    rcases List.mem_append.mp used with original | added
    · exact input.uses u original
    · simp only [lastExpExtraUses, List.mem_append, List.mem_map, List.mem_flatMap] at added
      rcases added with (⟨_, _, rfl⟩ | ⟨_, _, a, _, rfl⟩) | ⟨_, _, _, _, a, _, rfl⟩
      · exact root
      · exact lastLeaf_underZeroPrefix earlier a
      · exact lastLeaf_underZeroPrefix earlier a
  · intro t asked
    rcases List.mem_append.mp asked with original | added
    · exact input.transitions t original
    · obtain ⟨origin, original, rfl⟩ := List.mem_map.mp added
      exact input.transitions origin original

private theorem lastLeaf_entry_zero {p j owner : Fin m} (later : j < owner)
    (before : owner ≤ p) (a : ℝ) :
    (labelAtDepth (PacketLabel.leaf m (lastLeaf p a))
      (min m (j.val + 1)) (min_le_left _ _)).2 = 0 := by
  funext x
  have early : x.val < p.val := calc
    x.val < min m (j.val + 1) := x.isLt
    _ ≤ j.val + 1 := min_le_right _ _
    _ ≤ owner.val := Nat.succ_le_of_lt (Fin.lt_def.mp later)
    _ ≤ p.val := Fin.le_iff_val_le_val.mp before
  exact lastLeaf_ne p a (Fin.ne_of_lt (Fin.lt_def.mpr early))

theorem lastExpDemand_keepsOwnedEntryPrefixes (C : PacketCore Tag F n b) (p l : Fin m)
    (hlast : p.val + 1 = m) {L R : PacketRequest m n k b}
    (announced : HeldOwnedEntryPrefixes L R) :
    HeldOwnedEntryPrefixes (lastExpDemand C p l L) (lastExpDemand C p l R) := by
  intro j joined
  have join : j ∈ L.retainedJoins := joined
  have base := tailRequested_keepsOwnedEntryPrefixesAt p (0 : Space p.val) (announced j join)
  have last (owner : Fin m) : owner ≤ p := Fin.le_iff_val_le_val.mpr (by
    have := owner.isLt
    omega)
  refine ⟨base.1, ?_, ?_⟩
  · intro u asked fresh owned owner
    rcases List.mem_append.mp asked with original | added
    · exact (announced j join).2.1 u original
        (fun old => fresh (List.mem_append_left _ old)) owned owner |>.imp id (Finset.mem_union_left _)
    · simp only [lastExpExtraUses, List.mem_append, List.mem_map, List.mem_flatMap] at added
      rcases added with (root | ⟨v, _, a, _, rfl⟩) | ⟨_, _, _, _, a, _, rfl⟩
      · apply (fresh (List.mem_append_right _ ?_)).elim
        simp only [lastExpExtraUses, List.mem_append, List.mem_map, List.mem_flatMap]
        exact Or.inl (Or.inl root)
      · exact Or.inl (lastLeaf_entry_zero owner (last v.owner) a)
      · exact Or.inl (lastLeaf_entry_zero owner le_rfl a)
  · intro t asked fresh depth
    rcases List.mem_append.mp asked with original | added
    · exact base.2.2 t original (fun old => fresh (List.mem_append_left _ old)) depth
    · obtain ⟨origin, selected, rfl⟩ := List.mem_map.mp added
      exact base.2.2 origin selected
        (fun old => fresh (List.mem_append_right _ (List.mem_map_of_mem old))) depth

theorem lastExpDemand_terminalLabelsFrom (C : PacketCore Tag F n b) (p l : Fin m)
    (R : PacketRequest m n k b) : TerminalLabelsFrom R (lastExpDemand C p l R) :=
  tailRequested_terminalLabelsFrom p 0 R

theorem lastExpDemand_earlierUsesFrom (C : PacketCore Tag F n b) (p l : Fin m)
    (R : PacketRequest m n k b) : EarlierUsesFrom p R (lastExpDemand C p l R) := by
  intro u asked earlier
  rcases List.mem_append.mp asked with original | added
  · exact ⟨u, original, rfl, rfl⟩
  · simp only [lastExpExtraUses, List.mem_append, List.mem_map, List.mem_flatMap] at added
    rcases added with (⟨_, _, rfl⟩ | ⟨v, mem, _, _, rfl⟩) | ⟨_, _, _, _, _, _, rfl⟩
    · exact (lt_irrefl _ earlier).elim
    · exact ⟨v, (List.mem_filter.mp mem).1, rfl, rfl⟩
    · exact (lt_irrefl _ earlier).elim

#print axioms lastExpDemand_heldDemandsKept
#print axioms lastExpDemand_underZeroPrefix
#print axioms lastExpDemand_keepsOwnedEntryPrefixes
#print axioms lastExpDemand_terminalLabelsFrom
#print axioms lastExpDemand_earlierUsesFrom

end Hilbert16.OwningSymbols
