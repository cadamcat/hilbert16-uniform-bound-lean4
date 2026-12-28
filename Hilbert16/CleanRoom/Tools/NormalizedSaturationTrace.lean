import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.CleanRoom.Tools.AffineAddedRows
import Hilbert16.CleanRoom.Tools.AffineInsertionShape
import Hilbert16.FlagSequences.ControlledExtensions
import Hilbert16.FlagSequences.ExtensionComparisons
import Hilbert16.FlagSequences.Extensions
import Hilbert16.FlagSequences.FlagOperations
import Hilbert16.FlagSequences.FreeNodeResolution
import Hilbert16.FlagSequences.FreeSetResolution
import Hilbert16.FlagSequences.HeightBlockResolution
import Hilbert16.FlagSequences.HeightBounds
import Hilbert16.FlagSequences.HeightDecisions
import Hilbert16.FlagSequences.InsertionHeights
import Hilbert16.FlagSequences.LogComparisons
import Hilbert16.FlagSequences.LogarithmInsertion
import Hilbert16.FlagSequences.LogarithmicCuts
import Hilbert16.FlagSequences.ProtectedBlocks
import Hilbert16.FlagSequences.SaturationProgress
/-! The finite protected saturation with its exact normalized
logarithm conversions and cofinal selections recorded. Source:
`02-flags.tex:132–188`, `05-elimination.tex:138–155`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FlagSequences

open Filter Set Hilbert16.Blueprint
open scoped Topology

/-- The extension is assembled from cofinal selections and actual
single logarithm conversions with normalized residuals. -/
inductive RetainingTrace : ∀ {m k n : ℕ} {F : FlagSignature m k} {A : OrdinaryFlag F n},
    RetainingExtension A → Prop where
  | refl {m k n : ℕ} {F : FlagSignature m k} (A : OrdinaryFlag F n) :
      RetainingTrace (RetainingExtension.refl A)
  | restrict {m k n : ℕ} {F : FlagSignature m k} (A : OrdinaryFlag F n)
      (s : ℕ → ℕ) (hs : StrictMono s) : RetainingTrace (RetainingExtension.restrict A s hs)
  | insertion {m k n : ℕ} {F : FlagSignature m k} {A : OrdinaryFlag F n} {selected : Fin k}
      (I : FreeResidualInsertion A selected) (rows : I.retaining.AddedAffineRows)
      (shape : I.NormalizedShape) : RetainingTrace I.retaining
  | trans {m k n : ℕ} {F : FlagSignature m k} {A : OrdinaryFlag F n}
      {E : RetainingExtension A} {D : RetainingExtension E.flag}
      (first : RetainingTrace E) (last : RetainingTrace D) : RetainingTrace (E.trans D)

/-- The trace also pays the affine row law at its final extension. -/
theorem RetainingTrace.addedAffineRows {m k n : ℕ} {F : FlagSignature m k} {A : OrdinaryFlag F n}
    {E : RetainingExtension A} (h : RetainingTrace E) : E.AddedAffineRows := by
  induction h with
  | refl => exact RetainingExtension.AddedAffineRows.refl
  | restrict _ s hs => exact RetainingExtension.AddedAffineRows.restrict s hs
  | insertion _ rows _ => exact rows
  | trans _ _ before after => exact before.trans after

/-- The selected logarithm chain with the affine background
receipt through every actual insertion. -/
theorem resolve_free_node_trace (N : ℕ) :
    ∀ {m k n : ℕ} {F : FlagSignature m k} (A : OrdinaryFlag F n)
      (selected : Fin k) (T : ℕ → ℝ), Tendsto T atTop atTop →
      HeightBound (fun q => A.sequence.scale q (F.freeNode selected)) T N →
      ∃ E : ResolvedFreeNode A selected T, RetainingTrace E.toRetainingExtension := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro m k n F A selected T hT hheight
    obtain ⟨σ,hσ,hsmall | hlower⟩ := select_log_comparison
      (A.sequence.diverges (F.freeNode selected)) hT
    · exact ⟨ResolvedFreeNode.prepend_restriction A selected T σ hσ
        (ResolvedFreeNode.stop (restrictFlag A σ hσ) selected (T ∘ σ) hsmall),
        (RetainingTrace.restrict A σ hσ).trans (RetainingTrace.refl _)⟩
    · let B := restrictFlag A σ hσ
      have hTB : Tendsto (T ∘ σ) atTop atTop := hT.comp hσ.tendsto_atTop
      have hheightB : HeightBound (fun q => B.sequence.scale q (F.freeNode selected)) (T ∘ σ) N :=
        hheight.subsequence σ hσ
      obtain ⟨I,affine,shape⟩ := logarithmInsertion_normalized_shape B selected
      have rows := RetainingTrace.insertion I affine shape
      cases N with
      | zero =>
        exact ⟨ResolvedFreeNode.prepend_restriction A selected T σ hσ
          (ResolvedFreeNode.finish_insertion I hTB hlower hheightB
            (fun j hj => insertion_residual_smallLog I.toLogarithmInsertion hTB hheightB j hj)),
          (RetainingTrace.restrict A σ hσ).trans rows⟩
      | succ N =>
        by_cases hnew : ∃ j, j ∉ range I.oldNode
        · obtain ⟨fresh,hfresh⟩ := hnew
          obtain ⟨child,hchild⟩ := I.new_free fresh hfresh
          have hchildHeight : HeightBound (fun q => I.flag.sequence.scale q (I.signature.freeNode child))
              ((T ∘ σ) ∘ I.subsequence) N := by
            rw [hchild]
            exact insertion_residual_height I.toLogarithmInsertion hTB hheightB fresh hfresh
          obtain ⟨D,after⟩ := ih N (Nat.lt_succ_self N) I.flag child ((T ∘ σ) ∘ I.subsequence)
            (hTB.comp I.strictMono.tendsto_atTop) hchildHeight
          exact ⟨ResolvedFreeNode.prepend_restriction A selected T σ hσ
            (ResolvedFreeNode.descend_insertion I hTB hlower hheightB fresh hfresh child hchild D),
            (RetainingTrace.restrict A σ hσ).trans (rows.trans after)⟩
        · exact ⟨ResolvedFreeNode.prepend_restriction A selected T σ hσ
            (ResolvedFreeNode.finish_insertion I hTB hlower hheightB (fun j hj => (hnew ⟨j,hj⟩).elim)),
            (RetainingTrace.restrict A σ hσ).trans rows⟩

/-- Finite resolution of roots preserves the same affine row law. -/
theorem resolve_free_set_trace {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F n) (T : ℕ → ℝ) (hT : Tendsto T atTop atTop)
    (roots : Finset (Fin m)) :
    (∀ i ∈ roots, i ∈ range F.freeNode → ∃ N : ℕ, HeightBound (fun q => A.sequence.scale q i) T N) →
    ∃ E : ResolvedFreeSet A roots T, RetainingTrace E.toRetainingExtension := by
  classical
  induction roots using Finset.induction_on with
  | empty => intro _; exact ⟨ResolvedFreeSet.empty A T,RetainingTrace.refl A⟩
  | @insert a roots ha ih =>
    intro hheight
    obtain ⟨E,rows⟩ := ih (fun i hi => hheight i (Finset.mem_insert_of_mem hi))
    by_cases hfree : a ∈ range F.freeNode
    · obtain ⟨selected,hselected⟩ := E.old_free a hfree ha
      obtain ⟨N,hN⟩ := hheight a (Finset.mem_insert_self a roots) hfree
      have hselectedHeight : HeightBound (fun q => E.flag.sequence.scale q (E.signature.freeNode selected))
          (T ∘ E.subsequence) N := by
        rw [hselected]
        exact extension_heightBound_retained E.toFlagExtension hN
      obtain ⟨D,after⟩ := resolve_free_node_trace N E.flag selected (T ∘ E.subsequence)
        (hT.comp E.strictMono.tendsto_atTop) hselectedHeight
      exact ⟨E.add_free a selected hselected D,rows.trans after⟩
    · exact ⟨E.add_dependent a hfree,rows⟩

/-- Select the actual height comparison after resolving a block,
retaining all affine rows of its insertion sequence. -/
theorem resolve_height_block_trace {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F n) (hA : HeightSeparated A.sequence) (reference : Fin m) :
    ∃ E : ResolvedFreeSet A (heightBlockRoots A.sequence reference) (fun q => A.sequence.scale q reference),
      HeightSeparated E.flag.sequence ∧ RetainingTrace E.toRetainingExtension ∧
      ∀ j, j ∈ range E.signature.freeNode → SameHeight E.flag.sequence j (E.oldNode reference) →
        SmallLog (fun q => E.flag.sequence.scale q j) (fun q => E.flag.sequence.scale q (E.oldNode reference)) := by
  obtain ⟨E,rows⟩ := resolve_free_set_trace A (fun q => A.sequence.scale q reference)
    (A.sequence.diverges reference) (heightBlockRoots A.sequence reference)
    (fun i hi _ => heightBound_of_sameHeight (mem_heightBlockRoots.mp hi))
  obtain ⟨σ,hσ,hselected⟩ := exists_heightSeparated_subsequence E.flag.sequence
  let D := E.post_restriction σ hσ
  refine ⟨D,hselected,rows.trans (RetainingTrace.restrict E.flag σ hσ),?_⟩
  intro j hj hclass
  rcases D.free_origin j hj with ⟨i,hi,houtside,hmap⟩ | hsmall
  · have hsame : SameHeight A.sequence i reference :=
      (extension_sameHeight_old_iff D.toFlagExtension hA i reference).mp (hmap.symm ▸ hclass)
    exact (houtside (mem_heightBlockRoots.mpr hsame)).elim
  · simpa only [D.old_scale,Function.comp_def] using hsmall

/-- The last dependent node of a block supplies the reference for
its resolution, with the original affine row receipt. -/
theorem saturate_dependent_height_block_trace {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F n) (hA : HeightSeparated A.sequence)
    (reference : Fin m) (href : reference ∉ range F.freeNode) :
    ∃ (last : Fin m), SameHeight A.sequence last reference ∧ last ∉ range F.freeNode ∧
      ∃ E : SaturatedBlockExtension A last, RetainingTrace E.toRetainingExtension := by
  classical
  let block := Finset.univ.filter (fun i : Fin m => i ∉ range F.freeNode ∧ SameHeight A.sequence i reference)
  have hnonempty : block.Nonempty := by
    refine ⟨reference,Finset.mem_filter.mpr ⟨Finset.mem_univ _,href,?_⟩⟩
    exact ⟨⟨0,Eventually.of_forall fun _ => le_rfl⟩,⟨0,Eventually.of_forall fun _ => le_rfl⟩⟩
  let last := block.max' hnonempty
  have hlast := (Finset.mem_filter.mp (block.max'_mem hnonempty)).2
  obtain ⟨E,hselected,rows,hfree⟩ := resolve_height_block_trace A hA last
  have hold : ∀ i, i ∉ range F.freeNode → SameHeight A.sequence i last →
      LowerLog (fun q => A.sequence.scale q i) (fun q => A.sequence.scale q last) := by
    intro i hi hclass
    apply lowerLog_of_index_le A.sequence
    exact block.le_max' i (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hi,sameHeight_transitive hclass hlast.2⟩)
  exact ⟨last,hlast.2,hlast.1,{
    toResolvedFreeSet := E
    height_selected := hselected
    block_cut := resolved_height_block_cut hA last E hold hfree },rows⟩

/-- Protected saturation with the numerical affine row receipts of
the actual conversions preserved. -/
theorem protected_saturation_trace (N : ℕ) :
    ∀ {m k n : ℕ} {F : FlagSignature m k} (A : OrdinaryFlag F n)
      (barrier : Option (Fin m)) (kept : Finset (Fin m)), HeightSeparated A.sequence →
      ProcessedSaturationCut A.sequence barrier → ProtectedFreeCut A.sequence kept →
      (unprocessedDependents A.sequence barrier).card = N →
      ∃ E : RetainingExtension A, Saturated E.flag.sequence ∧ RetainingTrace E ∧
        E.ordinaryCount + E.freeCount = n + k ∧
        ∀ j ∈ kept, E.oldNode j ∈ range E.signature.freeNode := by
  classical
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro m k n F A barrier kept hA hcut hkept hcard
    by_cases hwork : (unprocessedDependents A.sequence barrier).Nonempty
    · let pending := unprocessedDependents A.sequence barrier
      let d := pending.min' hwork
      have hd : UnprocessedDependent A.sequence barrier d := mem_unprocessedDependents.mp (pending.min'_mem hwork)
      have hfirst : ∀ a, UnprocessedDependent A.sequence barrier a → d ≤ a := by
        intro a ha
        exact pending.min'_le a (mem_unprocessedDependents.mpr ha)
      obtain ⟨reference,hreference,href,E,rows⟩ := saturate_dependent_height_block_trace A hA d hd.1
      have hclass : SameHeight A.sequence d reference := ⟨hreference.2,hreference.1⟩
      have hnext := processed_cut_after_block hA hcut hfirst hclass E
      have hkeptNext := protected_cut_after_block hA hkept href E
      have hsmaller : (unprocessedDependents E.flag.sequence (some (E.oldNode reference))).card < N := by
        rw [← hcard]
        exact unprocessed_count_decreases hA hd hclass E
      obtain ⟨D,hD,after,hdimension,hretained⟩ := ih _ hsmaller E.flag (some (E.oldNode reference))
        (kept.map E.oldNode.toEmbedding) E.height_selected hnext hkeptNext rfl
      refine ⟨E.toRetainingExtension.trans D,hD,rows.trans after,hdimension.trans E.dimension_balance,?_⟩
      intro j hj
      exact hretained (E.oldNode j) (Finset.mem_map.mpr ⟨j,hj,rfl⟩)
    · have hnone : ∀ i, ¬ UnprocessedDependent A.sequence barrier i := by
        intro i hi
        exact hwork ⟨i,mem_unprocessedDependents.mpr hi⟩
      refine ⟨RetainingExtension.refl A,⟨hA,?_⟩,RetainingTrace.refl A,rfl,?_⟩
      · intro i j hi hj hheight
        exact hcut i j hi hj (hnone i) hheight
      · intro j hj
        exact (hkept j hj).1

#print axioms RetainingTrace.addedAffineRows
#print axioms resolve_free_node_trace
#print axioms resolve_free_set_trace
#print axioms resolve_height_block_trace
#print axioms saturate_dependent_height_block_trace
#print axioms protected_saturation_trace

end Hilbert16.FlagSequences
