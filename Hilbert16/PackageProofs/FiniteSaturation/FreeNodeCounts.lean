import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.InsertLogarithm.ConvertedSignature
import Hilbert16.PackageProofs.InsertLogarithm.InsertedSignature
/-!
# Counting independent coordinates in flag insertions

Converting a free node removes one independent scale. Inserting a free
residual adds one, so the sum of ordinary and free dimensions is conserved.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteSaturation

open Hilbert16.Blueprint Hilbert16.PackageProofs.InsertLogarithm Set Filter

/-- The free-node set has exactly the number of independent slots declared
by its order embedding. -/
theorem free_node_set_card {m k : ℕ} (F : FlagSignature m k) :
    (Finset.univ.filter (fun i : Fin m => i ∈ Set.range F.freeNode)).card = k := by
  classical
  have hset : Finset.univ.filter (fun i : Fin m => i ∈ Set.range F.freeNode) =
      Finset.univ.map F.freeNode.toEmbedding := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a, ha⟩
    · rintro ⟨a, ha⟩
      exact ⟨a, ha⟩
  rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- One conversion removes exactly one free slot.
Source: 02-flags.tex:94–99,120–130. -/
theorem converted_free_card {m k : ℕ} (F : FlagSignature m k) (anchor : Fin m)
    (hfree : anchor ∈ Set.range F.freeNode) :
    (convertedFreeSet F anchor).card + 1 = k := by
  classical
  let free := Finset.univ.filter (fun i : Fin m => i ∈ Set.range F.freeNode)
  have hmem : anchor ∈ free := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfree⟩
  have hset : convertedFreeSet F anchor = free.erase anchor := by
    ext i
    simp only [convertedFreeSet, free, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, ne_eq]
    tauto
  rw [hset, Finset.card_erase_add_one hmem]
  exact free_node_set_card F

/-- One independent residual adds exactly one free slot.
Source: 02-flags.tex:94–99,120–130. -/
theorem inserted_free_card {m k : ℕ} (F : FlagSignature m k) (p : Fin (m + 1)) :
    (insertedFreeSet F p).card = k + 1 := by
  classical
  have hnot : p ∉ (Finset.univ.filter (fun i : Fin m => i ∈ Set.range F.freeNode)).image
      p.succAbove := by
    intro hp
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hp
    exact Fin.succAbove_ne p i hi
  have hinj : Function.Injective p.succAbove := (Fin.succAboveOrderEmb p).injective
  rw [insertedFreeSet, Finset.card_insert_of_notMem hnot,
    Finset.card_image_of_injective _ hinj, free_node_set_card]


end Hilbert16.PackageProofs.FiniteSaturation
