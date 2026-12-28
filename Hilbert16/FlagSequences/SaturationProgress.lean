import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.FlagSequences.ControlledExtensions
import Hilbert16.FlagSequences.ExtensionComparisons
import Hilbert16.FlagSequences.Extensions
import Hilbert16.FlagSequences.FreeSetResolution
import Hilbert16.FlagSequences.HeightBlockOrder
import Hilbert16.FlagSequences.HeightBlockResolution
import Hilbert16.FlagSequences.HeightBounds
import Hilbert16.FlagSequences.LogComparisons
import Hilbert16.FlagSequences.LogarithmicCuts
/-!
# Progress through the dependent height blocks

A processed barrier records the blocks whose dependent/free cuts are already
established. Resolving the first remaining block preserves those cuts and
strictly reduces the finite set of dependent nodes still to be processed.
-/

noncomputable section

namespace Hilbert16.FlagSequences

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- A dependent node below the processed blocks. With no barrier all dependent
nodes remain to be processed. Source: 02-flags.tex:132–156. -/
def UnprocessedDependent {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) (barrier : Option (Fin m)) (i : Fin m) : Prop :=
  i ∉ Set.range F.freeNode ∧ match barrier with
    | none => True
    | some p => p < i ∧ ¬ SameHeight A p i

/-- The actual finite set used as the outer termination measure. -/
def unprocessedDependents {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) (barrier : Option (Fin m)) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (UnprocessedDependent A barrier)

@[simp] theorem mem_unprocessedDependents {m k : ℕ} {F : FlagSignature m k}
    {A : FlagSequence F} {barrier : Option (Fin m)} {i : Fin m} :
    i ∈ unprocessedDependents A barrier ↔ UnprocessedDependent A barrier i := by
  classical
  simp only [unprocessedDependents, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Every dependent node outside the remaining set has its full cut against
all free nodes in its height block. -/
def ProcessedSaturationCut {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) (barrier : Option (Fin m)) : Prop :=
  ∀ i j, i ∉ Set.range F.freeNode → j ∈ Set.range F.freeNode →
    ¬ UnprocessedDependent A barrier i → SameHeight A i j →
    i < j ∧ SmallLog (fun q => A.scale q j) (fun q => A.scale q i)

/-- Before any block has been processed the cut invariant is vacuous. -/
theorem processed_cut_initial {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) : ProcessedSaturationCut A none := by
  intro i j hi hj hprocessed hclass
  exact (hprocessed ⟨hi, trivial⟩).elim

/-- A dependent node below the current block is still unprocessed relative
to the previous barrier. -/
theorem unprocessed_below_current {m k : ℕ} {F : FlagSignature m k}
    {A : FlagSequence F} {barrier : Option (Fin m)} {d reference a : Fin m}
    (hd : UnprocessedDependent A barrier d) (hclass : SameHeight A d reference)
    (hbelow : reference < a) (ha : a ∉ Set.range F.freeNode) :
    UnprocessedDependent A barrier a := by
  cases barrier with
  | none => exact ⟨ha, trivial⟩
  | some p =>
    exact ⟨ha, after_later_height_class A hd.2.1 hd.2.2 hclass hbelow⟩

/-- Every dependent node remaining after one block step is a retained old
unprocessed dependent distinct from the chosen node of the resolved block.
Source: 02-flags.tex:132–156. -/
theorem unprocessed_after_block_subset {m k n : ℕ} {F : FlagSignature m k}
    {A : OrdinaryFlag F n} (hA : HeightSeparated A.sequence)
    {barrier : Option (Fin m)} {d reference : Fin m}
    (hd : UnprocessedDependent A.sequence barrier d)
    (hclass : SameHeight A.sequence d reference) (E : SaturatedBlockExtension A reference) :
    unprocessedDependents E.flag.sequence (some (E.oldNode reference)) ⊆
      ((unprocessedDependents A.sequence barrier).erase d).map E.oldNode.toEmbedding := by
  classical
  intro j hj
  have hnew := mem_unprocessedDependents.mp hj
  rcases controlled_dependent_class E.toControlledFlagExtension j hnew.1 with
    ⟨a, ha, rfl⟩ | hcurrent
  · have hbelow : reference < a := E.oldNode.lt_iff_lt.mp hnew.2.1
    have haOld := unprocessed_below_current hd hclass hbelow ha
    have hnotClass : ¬ SameHeight A.sequence reference a := by
      intro h
      exact hnew.2.2 ((extension_sameHeight_old_iff E.toFlagExtension hA reference a).mpr h)
    have hne : a ≠ d := by
      intro heq
      subst a
      exact hnotClass ⟨hclass.2, hclass.1⟩
    exact Finset.mem_map.mpr ⟨a,
      Finset.mem_erase.mpr ⟨hne, mem_unprocessedDependents.mpr haOld⟩, rfl⟩
  · exact (hnew.2.2 ⟨hcurrent.2, hcurrent.1⟩).elim

/-- The actual number of remaining dependent nodes strictly decreases.
New dependent nodes lie in the block just processed and do not contribute.
Source: 02-flags.tex:132–156. -/
theorem unprocessed_count_decreases {m k n : ℕ} {F : FlagSignature m k}
    {A : OrdinaryFlag F n} (hA : HeightSeparated A.sequence)
    {barrier : Option (Fin m)} {d reference : Fin m}
    (hd : UnprocessedDependent A.sequence barrier d)
    (hclass : SameHeight A.sequence d reference) (E : SaturatedBlockExtension A reference) :
    (unprocessedDependents E.flag.sequence (some (E.oldNode reference))).card <
      (unprocessedDependents A.sequence barrier).card := by
  classical
  have hle := Finset.card_le_card (unprocessed_after_block_subset hA hd hclass E)
  rw [Finset.card_map] at hle
  exact hle.trans_lt (Finset.card_erase_lt_of_mem (mem_unprocessedDependents.mpr hd))

/-- Advancing the first unprocessed block preserves every already established
cut, including comparisons against the newly inserted free residuals.
Source: 02-flags.tex:132–156. -/
theorem processed_cut_after_block {m k n : ℕ} {F : FlagSignature m k}
    {A : OrdinaryFlag F n} (hA : HeightSeparated A.sequence)
    {barrier : Option (Fin m)} (hcut : ProcessedSaturationCut A.sequence barrier)
    {d reference : Fin m}
    (hfirst : ∀ a, UnprocessedDependent A.sequence barrier a → d ≤ a)
    (hclass : SameHeight A.sequence d reference) (E : SaturatedBlockExtension A reference) :
    ProcessedSaturationCut E.flag.sequence (some (E.oldNode reference)) := by
  intro i j hi hj hprocessed hheight
  rcases controlled_dependent_class E.toControlledFlagExtension i hi with
    ⟨a, ha, rfl⟩ | hcurrent
  · by_cases haclass : SameHeight E.flag.sequence (E.oldNode a) (E.oldNode reference)
    · exact E.block_cut _ _ hi hj haclass hheight
    · have haref : a ≤ reference := by
        by_contra hnot
        have hbelow := E.oldNode.strictMono (lt_of_not_ge hnot)
        exact hprocessed ⟨hi, hbelow, fun h => haclass ⟨h.2, h.1⟩⟩
      have haProcessed : ¬ UnprocessedDependent A.sequence barrier a := by
        intro hau
        have hsame := (sameHeight_between A.sequence (hfirst a hau) haref hclass).2
        exact haclass ((extension_sameHeight_old_iff E.toFlagExtension hA a reference).mpr hsame)
      rcases E.free_origin j hj with ⟨b, hb, _, rfl⟩ | hsmall
      · have hsame := (extension_sameHeight_old_iff E.toFlagExtension hA a b).mp hheight
        obtain ⟨hab, hsmall⟩ := hcut a b ha hb haProcessed hsame
        refine ⟨E.oldNode.strictMono hab, ?_⟩
        simpa only [SmallLog, E.old_scale, Function.comp_def] using
          hsmall.comp E.strictMono.tendsto_atTop
      · have hlower := extension_lowerLog_retained E.toFlagExtension
          (lowerLog_of_index_le A.sequence haref)
        exact reference_logarithmic_cut
          ((A.sequence.diverges reference).comp E.strictMono.tendsto_atTop) hsmall hlower
  · exact E.block_cut _ _ hi hj hcurrent hheight

#print axioms UnprocessedDependent
#print axioms unprocessedDependents
#print axioms mem_unprocessedDependents
#print axioms ProcessedSaturationCut
#print axioms processed_cut_initial
#print axioms unprocessed_below_current
#print axioms unprocessed_after_block_subset
#print axioms unprocessed_count_decreases
#print axioms processed_cut_after_block

end Hilbert16.FlagSequences
