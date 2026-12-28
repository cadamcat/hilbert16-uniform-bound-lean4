import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.FlagSequences.ExtensionComparisons
import Hilbert16.FlagSequences.Extensions
import Hilbert16.FlagSequences.FreeNodeCounts
import Hilbert16.FlagSequences.HeightBounds
import Hilbert16.FlagSequences.ProtectedBlocks
import Hilbert16.FlagSequences.ProtectedSaturation
/-!
# Saturating free extensions of an old saturated flag

An initial scalar insertion adds a free residual or an ordinary residual,
while retaining the old dependent relations. The old free scales satisfy
the protected cut and remain free throughout subsequent saturation.
-/

noncomputable section

namespace Hilbert16.FlagSequences

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- An extension that creates no dependent node and retains every old free
node inherits the old protected logarithmic cuts.
Source: 02-flags.tex:159–183. -/
theorem protected_cut_of_free_extension {m k n : ℕ} {F : FlagSignature m k}
    {A : OrdinaryFlag F n} (hA : Saturated A.sequence) (E : FlagExtension A)
    (hfree : ∀ j, j ∈ Set.range F.freeNode → E.oldNode j ∈ Set.range E.signature.freeNode)
    (hdependent : ∀ i, i ∉ Set.range E.signature.freeNode →
      ∃ a, a ∉ Set.range F.freeNode ∧ E.oldNode a = i) :
    ProtectedFreeCut E.flag.sequence
      ((Finset.univ.filter (fun i => i ∈ Set.range F.freeNode)).map E.oldNode.toEmbedding) := by
  classical
  intro j hj
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hj
  have hafree := (Finset.mem_filter.mp ha).2
  refine ⟨hfree a hafree, ?_⟩
  intro i hi hclass
  change SameHeight E.flag.sequence i (E.oldNode a) at hclass
  change SmallLog (fun q => E.flag.sequence.scale q (E.oldNode a))
    (fun q => E.flag.sequence.scale q i)
  obtain ⟨b, hb, rfl⟩ := hdependent i hi
  have hsame := (extension_sameHeight_old_iff E hA.1 b a).mp hclass
  have hsmall := (hA.2 b a hb hafree hsame).2
  simpa only [SmallLog, E.old_scale, Function.comp_def] using
    hsmall.comp E.strictMono.tendsto_atTop

/-- Saturate an actual free extension of a saturated flag, preserving every
old free scale and controlling the ordinary dimension by the old free count.
The extension may already have removed the ordinary coordinate being promoted.
Source: 02-flags.tex:159–188. -/
theorem saturate_free_extension {m k n : ℕ} {F : FlagSignature m k}
    {A : OrdinaryFlag F n} (hA : Saturated A.sequence) (E : FlagExtension A)
    (hE : HeightSeparated E.flag.sequence)
    (hfree : ∀ j, j ∈ Set.range F.freeNode → E.oldNode j ∈ Set.range E.signature.freeNode)
    (hdependent : ∀ i, i ∉ Set.range E.signature.freeNode →
      ∃ a, a ∉ Set.range F.freeNode ∧ E.oldNode a = i) :
    ∃ D : RetainingExtension E.flag, Saturated D.flag.sequence ∧
      D.ordinaryCount + D.freeCount = E.ordinaryCount + E.freeCount ∧
      (∀ j, j ∈ Set.range F.freeNode →
        D.oldNode (E.oldNode j) ∈ Set.range D.signature.freeNode) ∧
      D.ordinaryCount + k ≤ E.ordinaryCount + E.freeCount := by
  classical
  let kept := (Finset.univ.filter (fun i => i ∈ Set.range F.freeNode)).map E.oldNode.toEmbedding
  have hkept : ProtectedFreeCut E.flag.sequence kept :=
    protected_cut_of_free_extension hA E hfree hdependent
  obtain ⟨D, hD, hbalance, hretain⟩ := protected_finite_saturation E.flag hE kept hkept
  have hbound := dimension_bound_from_kept_free D kept hbalance hretain
  have hcard : kept.card = k := by
    dsimp only [kept]
    rw [Finset.card_map, free_node_set_card]
  rw [hcard] at hbound
  refine ⟨D, hD, hbalance, ?_, hbound⟩
  intro j hj
  apply hretain (E.oldNode j)
  exact Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩

#print axioms protected_cut_of_free_extension
#print axioms saturate_free_extension

end Hilbert16.FlagSequences
