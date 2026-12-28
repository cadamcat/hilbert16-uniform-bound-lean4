import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagSequences.ControlledExtensions
import Hilbert16.FlagSequences.ExtensionComparisons
import Hilbert16.FlagSequences.Extensions
import Hilbert16.FlagSequences.FreeSetResolution
import Hilbert16.FlagSequences.HeightBlockResolution
import Hilbert16.FlagSequences.HeightBounds
import Hilbert16.FlagSequences.HeightDecisions
import Hilbert16.FlagSequences.InsertionHeights
import Hilbert16.FlagSequences.LogComparisons
import Hilbert16.FlagSequences.LogarithmicCuts
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.LinearFreeSetResolution
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.LinearLogLift
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.LogarithmicGraph
/-! # Faithful saturation of a selected height block -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets

open Set Filter Hilbert16.Blueprint Hilbert16.FlagSequences
open scoped Topology

/-- Resolve the actual height-block roots and reselect height comparisons
without losing their linear background or injective retained projection.
Source: 02-flags.tex:132–158. -/
theorem linear_resolve_height_block {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F n) (B : Space n →L[ℝ] Space m)
    (hB : LinearFlagBackground A B) (hA : HeightSeparated A.sequence) (reference : Fin m) :
    ∃ E : ResolvedFreeSet A (heightBlockRoots A.sequence reference)
      (fun q => A.sequence.scale q reference),
      LinearLogLift E.toRetainingExtension B ∧ HeightSeparated E.flag.sequence ∧
      ∀ j, j ∈ Set.range E.signature.freeNode →
        SameHeight E.flag.sequence j (E.oldNode reference) →
        SmallLog (fun q => E.flag.sequence.scale q j)
          (fun q => E.flag.sequence.scale q (E.oldNode reference)) := by
  obtain ⟨E, B', hB', hE⟩ := linear_resolve_free_set A B hB
    (fun q => A.sequence.scale q reference) (A.sequence.diverges reference)
    (heightBlockRoots A.sequence reference)
    (fun i hi _ => heightBound_of_sameHeight (mem_heightBlockRoots.mp hi))
  obtain ⟨σ, hσ, hselected⟩ := exists_heightSeparated_subsequence E.flag.sequence
  let D := E.post_restriction σ hσ
  refine ⟨D, LinearLogLift.trans hE (LinearLogLift.restrict hB' σ hσ), hselected, ?_⟩
  intro j hj hclass
  rcases D.free_origin j hj with ⟨i, hi, houtside, hmap⟩ | hsmall
  · have hsame : SameHeight A.sequence i reference :=
      (extension_sameHeight_old_iff D.toFlagExtension hA i reference).mp (hmap.symm ▸ hclass)
    exact (houtside (mem_heightBlockRoots.mpr hsame)).elim
  · simpa only [D.old_scale, Function.comp_def] using hsmall

/-- A last old scale gives the same controlled dependent/free cut as the
finite-block construction, now with a faithful logarithmic projection.
Source: 02-flags.tex:132–158. -/
theorem linear_saturate_one_height_block {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F n) (B : Space n →L[ℝ] Space m)
    (hB : LinearFlagBackground A B) (hA : HeightSeparated A.sequence) (reference : Fin m) :
    ∃ last : Fin m, SameHeight A.sequence last reference ∧
      ∃ E : SaturatedBlockExtension A last, LinearLogLift E.toRetainingExtension B := by
  classical
  let block := heightBlockRoots A.sequence reference
  have hnonempty : block.Nonempty := by
    refine ⟨reference, mem_heightBlockRoots.mpr ?_⟩
    exact ⟨⟨0, Eventually.of_forall (fun _ => le_rfl)⟩,
      ⟨0, Eventually.of_forall (fun _ => le_rfl)⟩⟩
  let last := block.max' hnonempty
  have hlast : SameHeight A.sequence last reference :=
    mem_heightBlockRoots.mp (block.max'_mem hnonempty)
  obtain ⟨E, hE, hselected, hfree⟩ := linear_resolve_height_block A B hB hA last
  have hold : ∀ i, i ∉ Set.range F.freeNode → SameHeight A.sequence i last →
      LowerLog (fun q => A.sequence.scale q i) (fun q => A.sequence.scale q last) := by
    intro i _ hi
    apply lowerLog_of_index_le A.sequence
    apply block.le_max' i
    exact mem_heightBlockRoots.mpr (sameHeight_transitive hi hlast)
  exact ⟨last, hlast, {
    toResolvedFreeSet := E
    height_selected := hselected
    block_cut := resolved_height_block_cut hA last E hold hfree }, hE⟩

end Hilbert16.RawPackets
