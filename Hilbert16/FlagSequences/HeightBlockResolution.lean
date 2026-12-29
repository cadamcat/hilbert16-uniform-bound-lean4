import Hilbert16.FlagSequences.FreeSetResolution
import Hilbert16.FlagSequences.LogarithmicCuts
/-!
# Saturating one selected height block

All old free nodes in a fixed height block are resolved together with their
residual chains. Other old free nodes remain free. A last old scale in the
block provides the common reference for the dependent/free cut.
-/

noncomputable section

namespace Hilbert16.FlagSequences

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- The original nodes in the height block of a specified reference. -/
def heightBlockRoots {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) (reference : Fin m) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun i => SameHeight A i reference)

@[simp] theorem mem_heightBlockRoots {m k : ℕ} {F : FlagSignature m k}
    {A : FlagSequence F} {reference i : Fin m} :
    i ∈ heightBlockRoots A reference ↔ SameHeight A i reference := by
  classical
  simp only [heightBlockRoots, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Finite exponential comparisons compose, with the sum of the heights. -/
theorem sameHeight_transitive {m k : ℕ} {F : FlagSignature m k}
    {A : FlagSequence F} {i j l : Fin m} (hij : SameHeight A i j)
    (hjl : SameHeight A j l) : SameHeight A i l := by
  constructor
  · obtain ⟨p, hp⟩ := hij.1
    obtain ⟨q, hq⟩ := hjl.1
    refine ⟨p + q, ?_⟩
    filter_upwards [hp, hq] with t hpt hqt
    rw [Function.iterate_add_apply]
    exact hpt.trans ((Real.exp_monotone.iterate p) hqt)
  · obtain ⟨p, hp⟩ := hjl.2
    obtain ⟨q, hq⟩ := hij.2
    refine ⟨p + q, ?_⟩
    filter_upwards [hp, hq] with t hpt hqt
    rw [Function.iterate_add_apply]
    exact hpt.trans ((Real.exp_monotone.iterate p) hqt)

/-- Reselect height comparisons after the finite resolution. All exact root
and dependent-node classifications survive the additional subsequence. -/
def ResolvedFreeSet.post_restriction {m k n : ℕ} {F : FlagSignature m k}
    {A : OrdinaryFlag F n} {roots : Finset (Fin m)} {T : ℕ → ℝ}
    (E : ResolvedFreeSet A roots T) (σ : ℕ → ℕ) (hσ : StrictMono σ) :
    ResolvedFreeSet A roots T where
  toControlledFlagExtension := E.toControlledFlagExtension.trans
    (ControlledFlagExtension.restrict E.flag (T ∘ E.subsequence) σ hσ)
  old_free := E.old_free
  preserves_small := E.preserves_small
  free_origin := by
    intro j hj
    rcases E.free_origin j hj with hold | hsmall
    · exact Or.inl hold
    · exact Or.inr (hsmall.subsequence σ hσ)

/-- Every newly dependent node is in the reference's original height block;
the other dependent nodes are actual retained old dependent nodes. -/
theorem controlled_dependent_class {m k n : ℕ} {F : FlagSignature m k}
    {A : OrdinaryFlag F n} {reference : Fin m}
    (E : ControlledFlagExtension A (fun q => A.sequence.scale q reference))
    (j : Fin E.scaleCount) (hj : j ∉ Set.range E.signature.freeNode) :
    (∃ i, i ∉ Set.range F.freeNode ∧ E.oldNode i = j) ∨
      SameHeight E.flag.sequence j (E.oldNode reference) := by
  rcases E.dependent_origin j hj with hold | ⟨hlower, N, hheight⟩
  · exact Or.inl hold
  · right
    apply sameHeight_of_heightBound_lowerLog (N := N)
    · simpa only [E.old_scale, Function.comp_def] using hheight
    · simpa only [E.old_scale, Function.comp_def] using hlower

/-- Positive old dependent lower comparisons and the resolved free nodes give
the exact cut for every dependent/free pair in the block.
Source: 02-flags.tex:150–156. -/
theorem resolved_height_block_cut {m k n : ℕ} {F : FlagSignature m k}
    {A : OrdinaryFlag F n} (hA : HeightSeparated A.sequence) (reference : Fin m)
    {roots : Finset (Fin m)}
    (E : ResolvedFreeSet A roots (fun q => A.sequence.scale q reference))
    (hold : ∀ i, i ∉ Set.range F.freeNode → SameHeight A.sequence i reference →
      LowerLog (fun q => A.sequence.scale q i) (fun q => A.sequence.scale q reference))
    (hfree : ∀ j, j ∈ Set.range E.signature.freeNode →
      SameHeight E.flag.sequence j (E.oldNode reference) →
      SmallLog (fun q => E.flag.sequence.scale q j)
        (fun q => E.flag.sequence.scale q (E.oldNode reference)))
    (i j : Fin E.scaleCount) (hi : i ∉ Set.range E.signature.freeNode)
    (hj : j ∈ Set.range E.signature.freeNode)
    (hiClass : SameHeight E.flag.sequence i (E.oldNode reference))
    (hijClass : SameHeight E.flag.sequence i j) :
    i < j ∧ SmallLog (fun q => E.flag.sequence.scale q j)
      (fun q => E.flag.sequence.scale q i) := by
  have hjClass := sameHeight_transitive ⟨hijClass.2, hijClass.1⟩ hiClass
  have hlower : LowerLog (fun q => E.flag.sequence.scale q i)
      (fun q => E.flag.sequence.scale q (E.oldNode reference)) := by
    rcases E.dependent_origin i hi with ⟨a, ha, rfl⟩ | ⟨hlower, _⟩
    · have hclass := (extension_sameHeight_old_iff E.toFlagExtension hA a reference).mp hiClass
      have htransport := extension_lowerLog_retained E.toFlagExtension (hold a ha hclass)
      simpa only [E.old_scale, Function.comp_def] using htransport
    · simpa only [E.old_scale, Function.comp_def] using hlower
  exact reference_logarithmic_cut (E.flag.sequence.diverges (E.oldNode reference))
    (hfree j hj hjClass) hlower

/-- A complete exact saturation certificate for one height block. -/
structure SaturatedBlockExtension {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F n) (reference : Fin m)
    extends ResolvedFreeSet A (heightBlockRoots A.sequence reference)
      (fun q => A.sequence.scale q reference) where
  height_selected : HeightSeparated flag.sequence
  block_cut : ∀ i j, i ∉ Set.range signature.freeNode →
    j ∈ Set.range signature.freeNode → SameHeight flag.sequence i (oldNode reference) →
    SameHeight flag.sequence i j → i < j ∧
      SmallLog (fun q => flag.sequence.scale q j) (fun q => flag.sequence.scale q i)

end Hilbert16.FlagSequences
