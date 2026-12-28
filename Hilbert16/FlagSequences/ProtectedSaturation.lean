import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.FlagSequences.ControlledExtensions
import Hilbert16.FlagSequences.Extensions
import Hilbert16.FlagSequences.FreeNodeCounts
import Hilbert16.FlagSequences.FreeSetResolution
import Hilbert16.FlagSequences.HeightBlockResolution
import Hilbert16.FlagSequences.HeightBounds
import Hilbert16.FlagSequences.ProtectedBlocks
import Hilbert16.FlagSequences.SaturationProgress
/-!
# Finite saturation with retained independent coordinates

The block construction preserves specified old free coordinates that already
satisfy the old logarithmic cuts. Conservation of ordinary and free dimensions
then bounds the number of ordinary coordinates in the resulting flag.
-/

noncomputable section

namespace Hilbert16.FlagSequences

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- Saturate the remaining blocks while preserving the specified free nodes
and the sum of ordinary and free dimensions.
Source: 02-flags.tex:132–183. -/
theorem protected_saturation_from_barrier (N : ℕ) :
    ∀ {m k n : ℕ} {F : FlagSignature m k} (A : OrdinaryFlag F n)
      (barrier : Option (Fin m)) (kept : Finset (Fin m)), HeightSeparated A.sequence →
      ProcessedSaturationCut A.sequence barrier → ProtectedFreeCut A.sequence kept →
      (unprocessedDependents A.sequence barrier).card = N →
      ∃ E : RetainingExtension A, Saturated E.flag.sequence ∧
        E.ordinaryCount + E.freeCount = n + k ∧
        ∀ j ∈ kept, E.oldNode j ∈ Set.range E.signature.freeNode := by
  classical
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro m k n F A barrier kept hA hcut hkept hcard
    by_cases hwork : (unprocessedDependents A.sequence barrier).Nonempty
    · let pending := unprocessedDependents A.sequence barrier
      let d := pending.min' hwork
      have hd : UnprocessedDependent A.sequence barrier d :=
        mem_unprocessedDependents.mp (pending.min'_mem hwork)
      have hfirst : ∀ a, UnprocessedDependent A.sequence barrier a → d ≤ a := by
        intro a ha
        exact pending.min'_le a (mem_unprocessedDependents.mpr ha)
      obtain ⟨reference, hreference, href, ⟨E⟩⟩ := saturate_dependent_height_block A hA d hd.1
      have hclass : SameHeight A.sequence d reference := ⟨hreference.2, hreference.1⟩
      have hnext := processed_cut_after_block hA hcut hfirst hclass E
      have hkeptNext := protected_cut_after_block hA hkept href E
      have hsmaller : (unprocessedDependents E.flag.sequence (some (E.oldNode reference))).card < N := by
        rw [← hcard]
        exact unprocessed_count_decreases hA hd hclass E
      obtain ⟨D, hD, hdimension, hretained⟩ := ih _ hsmaller E.flag (some (E.oldNode reference))
        (kept.map E.oldNode.toEmbedding) E.height_selected hnext hkeptNext rfl
      refine ⟨E.toRetainingExtension.trans D, hD, hdimension.trans E.dimension_balance, ?_⟩
      intro j hj
      exact hretained (E.oldNode j) (Finset.mem_map.mpr ⟨j, hj, rfl⟩)
    · have hnone : ∀ i, ¬ UnprocessedDependent A.sequence barrier i := by
        intro i hi
        exact hwork ⟨i, mem_unprocessedDependents.mpr hi⟩
      refine ⟨RetainingExtension.refl A, ⟨hA, ?_⟩, rfl, ?_⟩
      · intro i j hi hj hheight
        exact hcut i j hi hj (hnone i) hheight
      · intro j hj
        exact (hkept j hj).1

/-- A selected flag admits finite saturation preserving every specified old
free coordinate that already satisfies its dependent cuts.
Source: 02-flags.tex:159–183. -/
theorem protected_finite_saturation {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F n) (hA : HeightSeparated A.sequence)
    (kept : Finset (Fin m)) (hkept : ProtectedFreeCut A.sequence kept) :
    ∃ E : RetainingExtension A, Saturated E.flag.sequence ∧
      E.ordinaryCount + E.freeCount = n + k ∧
      ∀ j ∈ kept, E.oldNode j ∈ Set.range E.signature.freeNode :=
  protected_saturation_from_barrier (unprocessedDependents A.sequence none).card
    A none kept hA (processed_cut_initial A.sequence) hkept rfl

/-- The retained independent scales bound the ordinary dimension directly
from the conserved total dimension. Source: 02-flags.tex:181–183. -/
theorem dimension_bound_from_kept_free {m k n : ℕ} {F : FlagSignature m k}
    {A : OrdinaryFlag F n} (E : RetainingExtension A) (kept : Finset (Fin m))
    (hbalance : E.ordinaryCount + E.freeCount = n + k)
    (hkept : ∀ j ∈ kept, E.oldNode j ∈ Set.range E.signature.freeNode) :
    E.ordinaryCount + kept.card ≤ n + k := by
  classical
  have hsubset : kept.map E.oldNode.toEmbedding ⊆
      Finset.univ.filter (fun j => j ∈ Set.range E.signature.freeNode) := by
    intro j hj
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkept a ha⟩
  have hcard := Finset.card_le_card hsubset
  rw [Finset.card_map, free_node_set_card] at hcard
  omega

#print axioms protected_saturation_from_barrier
#print axioms protected_finite_saturation
#print axioms dimension_bound_from_kept_free

end Hilbert16.FlagSequences
