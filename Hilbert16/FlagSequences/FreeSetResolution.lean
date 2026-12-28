import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.FlagSequences.ControlledExtensions
import Hilbert16.FlagSequences.ExtensionComparisons
import Hilbert16.FlagSequences.Extensions
import Hilbert16.FlagSequences.FreeNodeResolution
import Hilbert16.FlagSequences.HeightBounds
import Hilbert16.FlagSequences.LogComparisons
/-!
# Resolving finitely many free roots

The single-chain construction composes over any finite set of roots.
Resolved descendants have negligible logarithm, while free nodes outside
the requested set retain their original values and free status.
-/

noncomputable section

namespace Hilbert16.FlagSequences

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- An exact resolution of the free roots in a finite set.
Source: 02-flags.tex:132–156. -/
structure ResolvedFreeSet {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F n) (roots : Finset (Fin m)) (T : ℕ → ℝ)
    extends ControlledFlagExtension A T where
  old_free : ∀ i, i ∈ Set.range F.freeNode → i ∉ roots →
    oldNode i ∈ Set.range signature.freeNode
  preserves_small : ∀ i, i ∈ Set.range F.freeNode →
    SmallLog (fun q => A.sequence.scale q i) T →
    oldNode i ∈ Set.range signature.freeNode
  free_origin : ∀ j, j ∈ Set.range signature.freeNode →
    (∃ i, i ∈ Set.range F.freeNode ∧ i ∉ roots ∧ oldNode i = j) ∨
    SmallLog (fun q => flag.sequence.scale q j) (T ∘ subsequence)

/-- No resolution is needed for the empty root set. -/
def ResolvedFreeSet.empty {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F n) (T : ℕ → ℝ) : ResolvedFreeSet A ∅ T where
  toControlledFlagExtension := ControlledFlagExtension.refl A T
  old_free := fun _ hi _ => hi
  preserves_small := fun _ hi _ => hi
  free_origin := fun j hj => Or.inl ⟨j, hj, Finset.notMem_empty j, rfl⟩

/-- Adding an already dependent root makes no further change. -/
def ResolvedFreeSet.add_dependent {m k n : ℕ} {F : FlagSignature m k}
    {A : OrdinaryFlag F n} {roots : Finset (Fin m)} {T : ℕ → ℝ}
    (E : ResolvedFreeSet A roots T) (a : Fin m) (ha : a ∉ Set.range F.freeNode) :
    ResolvedFreeSet A (insert a roots) T where
  toControlledFlagExtension := E.toControlledFlagExtension
  preserves_small := E.preserves_small
  old_free := by
    intro i hi hnot
    exact E.old_free i hi (fun himem => hnot (Finset.mem_insert_of_mem himem))
  free_origin := by
    intro j hj
    rcases E.free_origin j hj with ⟨i, hi, hnot, hmap⟩ | hsmall
    · refine Or.inl ⟨i, hi, ?_, hmap⟩
      simp only [Finset.mem_insert, not_or]
      exact ⟨fun hia => ha (hia ▸ hi), hnot⟩
    · exact Or.inr hsmall

/-- Resolve one additional old free root after the roots already treated.
The exact composed embedding distinguishes it from the other old nodes. -/
def ResolvedFreeSet.add_free {m k n : ℕ} {F : FlagSignature m k}
    {A : OrdinaryFlag F n} {roots : Finset (Fin m)} {T : ℕ → ℝ}
    (E : ResolvedFreeSet A roots T) (a : Fin m)
    (selected : Fin E.freeCount) (hselected : E.signature.freeNode selected = E.oldNode a)
    (D : ResolvedFreeNode E.flag selected (T ∘ E.subsequence)) :
    ResolvedFreeSet A (insert a roots) T where
  toControlledFlagExtension := E.toControlledFlagExtension.trans D.toControlledFlagExtension
  preserves_small := by
    intro i hi hsmall
    exact D.preserves_small (E.oldNode i) (E.preserves_small i hi hsmall)
      (extension_smallLog_retained E.toFlagExtension hsmall)
  old_free := by
    intro i hi hnot
    have hnot' : i ∉ roots := fun himem => hnot (Finset.mem_insert_of_mem himem)
    apply D.old_free (E.oldNode i) (E.old_free i hi hnot')
    intro heq
    have hia : i = a := E.oldNode.injective (heq.trans hselected)
    exact hnot (Finset.mem_insert.mpr (Or.inl hia))
  free_origin := by
    intro j hj
    rcases D.free_origin j hj with ⟨b, hb, hne, hmap⟩ | hsmall
    · rcases E.free_origin b hb with ⟨i, hi, hnot, hiMap⟩ | hsmall
      · refine Or.inl ⟨i, hi, ?_, (congrArg D.oldNode hiMap).trans hmap⟩
        simp only [Finset.mem_insert, not_or]
        refine ⟨?_, hnot⟩
        intro hia
        subst i
        exact hne (hiMap.symm.trans hselected.symm)
      · right
        change SmallLog (fun q => D.flag.sequence.scale q j) ((T ∘ E.subsequence) ∘ D.subsequence)
        rw [← hmap]
        exact extension_smallLog_retained D.toFlagExtension hsmall
    · exact Or.inr hsmall

/-- Every finite set of finite-height free roots admits an actual simultaneous
resolution, without consuming any old free node outside the set.
Source: 02-flags.tex:132–156. -/
theorem resolve_free_set {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F n) (T : ℕ → ℝ) (hT : Tendsto T atTop atTop)
    (roots : Finset (Fin m)) :
    (∀ i ∈ roots, i ∈ Set.range F.freeNode →
      ∃ N : ℕ, HeightBound (fun q => A.sequence.scale q i) T N) →
    Nonempty (ResolvedFreeSet A roots T) := by
  classical
  induction roots using Finset.induction_on with
  | empty => intro _; exact ⟨ResolvedFreeSet.empty A T⟩
  | @insert a roots ha ih =>
    intro hheight
    obtain ⟨E⟩ := ih (fun i hi => hheight i (Finset.mem_insert_of_mem hi))
    by_cases hfree : a ∈ Set.range F.freeNode
    · obtain ⟨selected, hselected⟩ := E.old_free a hfree ha
      obtain ⟨N, hN⟩ := hheight a (Finset.mem_insert_self a roots) hfree
      have hselectedHeight : HeightBound
          (fun q => E.flag.sequence.scale q (E.signature.freeNode selected))
          (T ∘ E.subsequence) N := by
        rw [hselected]
        exact extension_heightBound_retained E.toFlagExtension hN
      obtain ⟨D⟩ := resolve_free_node N E.flag selected (T ∘ E.subsequence)
        (hT.comp E.strictMono.tendsto_atTop) hselectedHeight
      exact ⟨E.add_free a selected hselected D⟩
    · exact ⟨E.add_dependent a hfree⟩

#print axioms ResolvedFreeSet.empty
#print axioms ResolvedFreeSet.add_dependent
#print axioms ResolvedFreeSet.add_free
#print axioms resolve_free_set

end Hilbert16.FlagSequences
