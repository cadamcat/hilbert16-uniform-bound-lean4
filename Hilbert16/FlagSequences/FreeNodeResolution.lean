import Hilbert16.FlagSequences.ControlledExtensions
/-!
# Resolving one finite-height free residual chain

A selected free node is resolved together with its successive new residuals.
Other old free nodes remain free, and every new dependent node retains its
upper height and positive lower logarithmic comparison to the reference.
-/

noncomputable section

namespace Hilbert16.FlagSequences

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- The output of resolving one free root and its residual chain.
Source: 02-flags.tex:132–156. -/
structure ResolvedFreeNode {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F n) (selected : Fin k) (T : ℕ → ℝ)
    extends ControlledFlagExtension A T where
  old_free : ∀ i, i ∈ Set.range F.freeNode → i ≠ F.freeNode selected →
    oldNode i ∈ Set.range signature.freeNode
  selected_free_if_small : SmallLog (fun q => A.sequence.scale q (F.freeNode selected)) T →
    oldNode (F.freeNode selected) ∈ Set.range signature.freeNode
  free_origin : ∀ j, j ∈ Set.range signature.freeNode →
    (∃ i, i ∈ Set.range F.freeNode ∧ i ≠ F.freeNode selected ∧ oldNode i = j) ∨
    SmallLog (fun q => flag.sequence.scale q j) (T ∘ subsequence)

/-- A free root already meeting the stopping test requires no insertion. -/
def ResolvedFreeNode.stop {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F n) (selected : Fin k) (T : ℕ → ℝ)
    (hsmall : SmallLog (fun q => A.sequence.scale q (F.freeNode selected)) T) :
    ResolvedFreeNode A selected T where
  toControlledFlagExtension := ControlledFlagExtension.refl A T
  old_free := fun _ hi _ => hi
  selected_free_if_small := fun _ => ⟨selected, rfl⟩
  free_origin := by
    intro j hj
    by_cases hsame : j = F.freeNode selected
    · subst j
      exact Or.inr hsmall
    · exact Or.inl ⟨j, hj, hsame, rfl⟩

/-- Prepend an actual comparison subsequence to a free-node resolution. -/
def ResolvedFreeNode.prepend_restriction {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F n) (selected : Fin k) (T : ℕ → ℝ)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (E : ResolvedFreeNode (restrictFlag A σ hσ) selected (T ∘ σ)) :
    ResolvedFreeNode A selected T where
  toControlledFlagExtension := (ControlledFlagExtension.restrict A T σ hσ).trans
    E.toControlledFlagExtension
  old_free := E.old_free
  selected_free_if_small := fun hsmall => E.selected_free_if_small (hsmall.subsequence σ hσ)
  free_origin := E.free_origin

/-- Finish an insertion when all its new free residuals pass the stopping
test. No other old free node is consumed. -/
def ResolvedFreeNode.finish_insertion {m k n : ℕ} {F : FlagSignature m k}
    {A : OrdinaryFlag F n} {selected : Fin k} (I : FreeResidualInsertion A selected)
    {T : ℕ → ℝ} {N : ℕ}
    (hT : Tendsto T atTop atTop)
    (hlower : LowerLog (fun q => A.sequence.scale q (F.freeNode selected)) T)
    (hheight : HeightBound (fun q => A.sequence.scale q (F.freeNode selected)) T N)
    (hnew : ∀ j, j ∉ Set.range I.oldNode →
      SmallLog (fun q => I.flag.sequence.scale q j) (T ∘ I.subsequence)) :
    ResolvedFreeNode A selected T where
  toControlledFlagExtension := I.controlled hlower hheight
  old_free := fun i hi hne => (I.free_preservation i hi).mpr hne
  selected_free_if_small := fun hsmall => (hlower.not_smallLog hT hsmall).elim
  free_origin := by
    intro j hj
    by_cases hold : j ∈ Set.range I.oldNode
    · obtain ⟨i, rfl⟩ := hold
      have hi := extension_old_free I.toFlagExtension hj
      exact Or.inl ⟨i, hi, (I.free_preservation i hi).mp hj, rfl⟩
    · exact Or.inr (hnew j hold)

/-- Resolve the unique new child after an insertion, composing its exact
retention data and preserving every other old free node. -/
def ResolvedFreeNode.descend_insertion {m k n : ℕ} {F : FlagSignature m k}
    {A : OrdinaryFlag F n} {selected : Fin k} (I : FreeResidualInsertion A selected)
    {T : ℕ → ℝ} {N : ℕ}
    (hT : Tendsto T atTop atTop)
    (hlower : LowerLog (fun q => A.sequence.scale q (F.freeNode selected)) T)
    (hheight : HeightBound (fun q => A.sequence.scale q (F.freeNode selected)) T N)
    (fresh : Fin I.scaleCount) (hfresh : fresh ∉ Set.range I.oldNode)
    (child : Fin I.freeCount) (hchild : I.signature.freeNode child = fresh)
    (D : ResolvedFreeNode I.flag child (T ∘ I.subsequence)) :
    ResolvedFreeNode A selected T where
  toControlledFlagExtension := (I.controlled hlower hheight).trans D.toControlledFlagExtension
  selected_free_if_small := fun hsmall => (hlower.not_smallLog hT hsmall).elim
  old_free := by
    intro i hi hne
    have hfree := (I.free_preservation i hi).mpr hne
    apply D.old_free (I.oldNode i) hfree
    intro heq
    exact hfresh ⟨i, heq.trans hchild⟩
  free_origin := by
    intro j hj
    rcases D.free_origin j hj with ⟨a, ha, hne, hmap⟩ | hsmall
    · have hold : a ∈ Set.range I.oldNode := by
        by_contra hnew
        exact hne ((insertion_new_node_unique I.toLogarithmInsertion hnew hfresh).trans hchild.symm)
      obtain ⟨i, hi⟩ := hold
      have hfree : I.oldNode i ∈ Set.range I.signature.freeNode := hi.symm ▸ ha
      have hiold := extension_old_free I.toFlagExtension hfree
      refine Or.inl ⟨i, hiold, (I.free_preservation i hiold).mp hfree, ?_⟩
      exact (congrArg D.oldNode hi).trans hmap
    · exact Or.inr hsmall

/-- Resolving one chain preserves every old free node already satisfying the
reference cut, including the selected root itself. -/
theorem ResolvedFreeNode.preserves_small {m k n : ℕ} {F : FlagSignature m k}
    {A : OrdinaryFlag F n} {selected : Fin k} {T : ℕ → ℝ}
    (E : ResolvedFreeNode A selected T) (i : Fin m) (hi : i ∈ Set.range F.freeNode)
    (hsmall : SmallLog (fun q => A.sequence.scale q i) T) :
    E.oldNode i ∈ Set.range E.signature.freeNode := by
  by_cases hsame : i = F.freeNode selected
  · subst i
    exact E.selected_free_if_small hsmall
  · exact E.old_free i hi hsame

end Hilbert16.FlagSequences
