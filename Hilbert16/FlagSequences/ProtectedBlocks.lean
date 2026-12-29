import Hilbert16.FlagSequences.SaturationProgress
/-!
# Saturation preserving specified free coordinates

A last dependent node supplies the reference cut. Old free nodes already
below every dependent logarithm in their block are preserved by the finite
resolution, and the same property holds after adding the new dependents.
-/

noncomputable section

namespace Hilbert16.FlagSequences

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- Specified free coordinates already satisfy every old dependent cut in
their respective height blocks. Source: 02-flags.tex:165–177. -/
def ProtectedFreeCut {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) (kept : Finset (Fin m)) : Prop :=
  ∀ j ∈ kept, j ∈ Set.range F.freeNode ∧
    ∀ i, i ∉ Set.range F.freeNode → SameHeight A i j →
      SmallLog (fun q => A.scale q j) (fun q => A.scale q i)

/-- Resolving a dependent block leaves every kept old free node free,
including kept nodes in the block being resolved. -/
theorem protected_free_after_block {m k n : ℕ} {F : FlagSignature m k}
    {A : OrdinaryFlag F n} {kept : Finset (Fin m)}
    (hprotected : ProtectedFreeCut A.sequence kept)
    {reference : Fin m} (href : reference ∉ Set.range F.freeNode)
    (E : SaturatedBlockExtension A reference) :
    ∀ j ∈ kept, E.oldNode j ∈ Set.range E.signature.freeNode := by
  classical
  intro j hj
  obtain ⟨hfree, hcut⟩ := hprotected j hj
  by_cases hclass : SameHeight A.sequence j reference
  · exact E.preserves_small j hfree (hcut reference href ⟨hclass.2, hclass.1⟩)
  · exact E.old_free j hfree (fun hmem => hclass (mem_heightBlockRoots.mp hmem))

/-- The kept cuts survive the new dependent nodes as well as the exact
subsequence selection. Source: 02-flags.tex:165–183. -/
theorem protected_cut_after_block {m k n : ℕ} {F : FlagSignature m k}
    {A : OrdinaryFlag F n} (hA : HeightSeparated A.sequence)
    {kept : Finset (Fin m)} (hprotected : ProtectedFreeCut A.sequence kept)
    {reference : Fin m} (href : reference ∉ Set.range F.freeNode)
    (E : SaturatedBlockExtension A reference) :
    ProtectedFreeCut E.flag.sequence (kept.map E.oldNode.toEmbedding) := by
  classical
  intro j hj
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hj
  refine ⟨protected_free_after_block hprotected href E a ha, ?_⟩
  intro i hi hclass
  change SameHeight E.flag.sequence i (E.oldNode a) at hclass
  change SmallLog (fun q => E.flag.sequence.scale q (E.oldNode a))
    (fun q => E.flag.sequence.scale q i)
  rcases E.dependent_origin i hi with ⟨b, hb, rfl⟩ | ⟨hlower, N, hheight⟩
  · have hsame := (extension_sameHeight_old_iff E.toFlagExtension hA b a).mp hclass
    have hsmall := (hprotected a ha).2 b hb hsame
    simpa only [SmallLog, E.old_scale, Function.comp_def] using
      hsmall.comp E.strictMono.tendsto_atTop
  · have hiclass : SameHeight E.flag.sequence i (E.oldNode reference) := by
      apply sameHeight_of_heightBound_lowerLog (N := N)
      · simpa only [E.old_scale, Function.comp_def] using hheight
      · simpa only [E.old_scale, Function.comp_def] using hlower
    have haclass := sameHeight_transitive ⟨hclass.2, hclass.1⟩ hiclass
    have haold := (extension_sameHeight_old_iff E.toFlagExtension hA a reference).mp haclass
    have hsmall := (hprotected a ha).2 reference href ⟨haold.2, haold.1⟩
    exact smallLog_of_lowerLog (extension_smallLog_retained E.toFlagExtension hsmall) hlower
      (E.flag.sequence.diverges (E.oldNode a)) (E.flag.sequence.diverges i)
      ((A.sequence.diverges reference).comp E.strictMono.tendsto_atTop)

end Hilbert16.FlagSequences
