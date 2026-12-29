import Hilbert16.FlagSequences.ProtectedBlocks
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

end Hilbert16.FlagSequences
