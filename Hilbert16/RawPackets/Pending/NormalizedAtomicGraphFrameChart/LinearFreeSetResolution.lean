import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagSequences.ControlledExtensions
import Hilbert16.FlagSequences.ExtensionComparisons
import Hilbert16.FlagSequences.Extensions
import Hilbert16.FlagSequences.FreeNodeResolution
import Hilbert16.FlagSequences.FreeSetResolution
import Hilbert16.FlagSequences.HeightBounds
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.LinearFreeNodeResolution
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.LinearLogLift
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.LogarithmicGraph
/-! # Faithful resolution of a finite set of logarithmic roots -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets

open Set Filter Hilbert16.Blueprint Hilbert16.FlagSequences
open scoped Topology

/-- Compose the faithful single-chain construction over the actual finite
root set. Other old free scales remain free, and the output retains the
linear ordinary background and injective independent-coordinate projection.
Source: 02-flags.tex:132–158. -/
theorem linear_resolve_free_set {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F n) (B : Space n →L[ℝ] Space m)
    (hB : LinearFlagBackground A B) (T : ℕ → ℝ) (hT : Tendsto T atTop atTop)
    (roots : Finset (Fin m)) :
    (∀ i ∈ roots, i ∈ Set.range F.freeNode →
      ∃ N : ℕ, HeightBound (fun q => A.sequence.scale q i) T N) →
    ∃ E : ResolvedFreeSet A roots T, LinearLogLift E.toRetainingExtension B := by
  classical
  induction roots using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨ResolvedFreeSet.empty A T, LinearLogLift.refl hB⟩
  | @insert a roots ha ih =>
    intro hheight
    obtain ⟨E, B', hB', hE⟩ := ih (fun i hi => hheight i (Finset.mem_insert_of_mem hi))
    by_cases hfree : a ∈ Set.range F.freeNode
    · obtain ⟨selected, hselected⟩ := E.old_free a hfree ha
      obtain ⟨N, hN⟩ := hheight a (Finset.mem_insert_self a roots) hfree
      have hselectedHeight : HeightBound
          (fun q => E.flag.sequence.scale q (E.signature.freeNode selected))
          (T ∘ E.subsequence) N := by
        rw [hselected]
        exact extension_heightBound_retained E.toFlagExtension hN
      obtain ⟨D, hD⟩ := linear_resolve_free_node N E.flag B' hB' selected (T ∘ E.subsequence)
        (hT.comp E.strictMono.tendsto_atTop) hselectedHeight
      exact ⟨E.add_free a selected hselected D, LinearLogLift.trans hE hD⟩
    · exact ⟨E.add_dependent a hfree, B', hB', hE⟩

end Hilbert16.RawPackets
