import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.FlagSequences.HeightBounds
import Hilbert16.FlagSequences.LogComparisons
/-!
# Retained height blocks through exact flag extensions

The old-node embedding preserves actual scales along its stated subsequence.
Selected old height blocks therefore remain distinct after new nodes are added.
-/

noncomputable section

namespace Hilbert16.FlagSequences

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- Height comparisons of retained scales are exactly their comparisons on
the extension's actual old subsequence. -/
theorem extension_sameHeight_retained {m k n : ℕ} {F : FlagSignature m k}
    {A : OrdinaryFlag F n} (E : FlagExtension A) (i j : Fin m) :
    SameHeight E.flag.sequence (E.oldNode i) (E.oldNode j) ↔
      SameHeight (A.sequence.reindex E.subsequence E.strictMono) i j := by
  simp only [SameHeight, E.old_scale, FlagSequence.reindex]

/-- Distinct selected old height blocks cannot be joined by inserting new
scales. Source: 02-flags.tex:17–23,179–183. -/
theorem extension_sameHeight_old_iff {m k n : ℕ} {F : FlagSignature m k}
    {A : OrdinaryFlag F n} (E : FlagExtension A) (hA : HeightSeparated A.sequence)
    (i j : Fin m) :
    SameHeight E.flag.sequence (E.oldNode i) (E.oldNode j) ↔ SameHeight A.sequence i j := by
  rw [extension_sameHeight_retained]
  exact SelectedHeightComparisons.sameHeight_iff hA E.subsequence E.strictMono i j

/-- Exact old scales transport finite-height upper bounds. -/
theorem extension_heightBound_retained {m k n : ℕ} {F : FlagSignature m k}
    {A : OrdinaryFlag F n} (E : FlagExtension A) {i : Fin m} {T : ℕ → ℝ} {N : ℕ}
    (h : HeightBound (fun q => A.sequence.scale q i) T N) :
    HeightBound (fun q => E.flag.sequence.scale q (E.oldNode i)) (T ∘ E.subsequence) N := by
  simpa only [E.old_scale, Function.comp_def] using h.subsequence E.subsequence E.strictMono

/-- Exact old scales transport negligible logarithmic comparisons. -/
theorem extension_smallLog_retained {m k n : ℕ} {F : FlagSignature m k}
    {A : OrdinaryFlag F n} (E : FlagExtension A) {i : Fin m} {T : ℕ → ℝ}
    (h : SmallLog (fun q => A.sequence.scale q i) T) :
    SmallLog (fun q => E.flag.sequence.scale q (E.oldNode i)) (T ∘ E.subsequence) := by
  simpa only [E.old_scale, Function.comp_def] using h.subsequence E.subsequence E.strictMono

/-- Exact old scales transport positive lower logarithmic comparisons. -/
theorem extension_lowerLog_retained {m k n : ℕ} {F : FlagSignature m k}
    {A : OrdinaryFlag F n} (E : FlagExtension A) {i : Fin m} {T : ℕ → ℝ}
    (h : LowerLog (fun q => A.sequence.scale q i) T) :
    LowerLog (fun q => E.flag.sequence.scale q (E.oldNode i)) (T ∘ E.subsequence) := by
  simpa only [E.old_scale, Function.comp_def] using h.subsequence E.subsequence E.strictMono

/-- A retained node free in the output was free in the input. -/
theorem extension_old_free {m k n : ℕ} {F : FlagSignature m k}
    {A : OrdinaryFlag F n} (E : FlagExtension A) {i : Fin m}
    (hi : E.oldNode i ∈ Set.range E.signature.freeNode) : i ∈ Set.range F.freeNode := by
  by_contra hn
  exact E.old_dependent i hn hi

/-- Old dependent/free cuts survive both subsequence selection and the
insertion of new nodes whenever the old free node is retained as free.
Source: 02-flags.tex:165–183. -/
theorem extension_old_saturation_cut {m k n : ℕ} {F : FlagSignature m k}
    {A : OrdinaryFlag F n} (E : FlagExtension A) (hA : Saturated A.sequence)
    (i j : Fin m) (hi : i ∉ Set.range F.freeNode)
    (hj : E.oldNode j ∈ Set.range E.signature.freeNode)
    (hheight : SameHeight E.flag.sequence (E.oldNode i) (E.oldNode j)) :
    E.oldNode i < E.oldNode j ∧
      SmallLog (fun q => E.flag.sequence.scale q (E.oldNode j))
        (fun q => E.flag.sequence.scale q (E.oldNode i)) := by
  obtain ⟨hij, hsmall⟩ := hA.2 i j hi (extension_old_free E hj)
    ((extension_sameHeight_old_iff E hA.1 i j).mp hheight)
  refine ⟨E.oldNode.strictMono hij, ?_⟩
  simpa only [SmallLog, E.old_scale, Function.comp_def] using hsmall.comp E.strictMono.tendsto_atTop

/-- A logarithm insertion has at most one node outside its old-node image.
Source: 02-flags.tex:94–99,120–130,146–148. -/
theorem insertion_new_node_unique {m k n : ℕ} {F : FlagSignature m k}
    {A : OrdinaryFlag F n} {selected : Fin k} (I : LogarithmInsertion A selected)
    {i j : Fin I.scaleCount} (hi : i ∉ Set.range I.oldNode)
    (hj : j ∉ Set.range I.oldNode) : i = j := by
  classical
  let old : Finset (Fin I.scaleCount) := Finset.univ.map I.oldNode.toEmbedding
  have hcard : oldᶜ.card ≤ 1 := by
    simp only [old, Finset.card_compl, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hcount := I.scale_count
    omega
  have hmemi : i ∈ oldᶜ := by
    apply Finset.mem_compl.mpr
    intro himem
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp himem
    exact hi ⟨a, ha⟩
  have hmemj : j ∈ oldᶜ := by
    apply Finset.mem_compl.mpr
    intro hjmem
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hjmem
    exact hj ⟨a, ha⟩
  exact (Finset.card_le_one.mp hcard) i hmemi j hmemj

#print axioms extension_sameHeight_retained
#print axioms extension_sameHeight_old_iff
#print axioms extension_heightBound_retained
#print axioms extension_smallLog_retained
#print axioms extension_lowerLog_retained
#print axioms extension_old_free
#print axioms extension_old_saturation_cut
#print axioms insertion_new_node_unique

end Hilbert16.FlagSequences
