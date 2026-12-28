import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagSequences.ControlledExtensions
import Hilbert16.FlagSequences.Extensions
import Hilbert16.FlagSequences.FlagOperations
import Hilbert16.FlagSequences.FreeNodeResolution
import Hilbert16.FlagSequences.HeightBounds
import Hilbert16.FlagSequences.InsertionHeights
import Hilbert16.FlagSequences.LogComparisons
import Hilbert16.FlagSequences.LogarithmInsertion
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.LinearLogInsertion
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.LinearLogLift
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.LogarithmicGraph
/-! # Resolving residual chains with faithful logarithmic projections -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets

open Set Filter Hilbert16.Blueprint Hilbert16.FlagSequences
open scoped Topology

/-- Resolve a finite-height free root using the actual logarithm insertion
with its ordinary linear background and injective graph projection.
Source: 02-flags.tex:120–158. -/
theorem linear_resolve_free_node (N : ℕ) :
    ∀ {m k n : ℕ} {F : FlagSignature m k} (A : OrdinaryFlag F n)
      (B : Space n →L[ℝ] Space m), LinearFlagBackground A B →
      ∀ (selected : Fin k) (T : ℕ → ℝ), Tendsto T atTop atTop →
      HeightBound (fun q => A.sequence.scale q (F.freeNode selected)) T N →
      ∃ E : ResolvedFreeNode A selected T, LinearLogLift E.toRetainingExtension B := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro m k n F A B hB selected T hT hheight
    obtain ⟨σ, hσ, hsmall | hlower⟩ := select_log_comparison
      (A.sequence.diverges (F.freeNode selected)) hT
    · refine ⟨ResolvedFreeNode.prepend_restriction A selected T σ hσ
        (ResolvedFreeNode.stop (restrictFlag A σ hσ) selected (T ∘ σ) hsmall), ?_⟩
      exact LinearLogLift.trans (faithfulLinearLogExtension_restrict A B σ hσ)
        (LinearLogLift.refl (hB.restrict σ hσ))
    · let C := restrictFlag A σ hσ
      have hBC : LinearFlagBackground C B := hB.restrict σ hσ
      have hTC : Tendsto (T ∘ σ) atTop atTop := hT.comp hσ.tendsto_atTop
      have hheightC : HeightBound (fun q => C.sequence.scale q (F.freeNode selected))
          (T ∘ σ) N := hheight.subsequence σ hσ
      obtain ⟨I, B', hB', hI⟩ := linearLogarithmInsertion C B hBC selected
      cases N with
      | zero =>
        refine ⟨ResolvedFreeNode.prepend_restriction A selected T σ hσ
          (ResolvedFreeNode.finish_insertion I hTC hlower hheightC
            (fun j hj => insertion_residual_smallLog I.toLogarithmInsertion hTC hheightC j hj)), ?_⟩
        exact LinearLogLift.trans (faithfulLinearLogExtension_restrict A B σ hσ) ⟨B', hB', hI⟩
      | succ N =>
        by_cases hnew : ∃ j, j ∉ Set.range I.oldNode
        · obtain ⟨fresh, hfresh⟩ := hnew
          obtain ⟨child, hchild⟩ := I.new_free fresh hfresh
          have hchildHeight : HeightBound
              (fun q => I.flag.sequence.scale q (I.signature.freeNode child))
              ((T ∘ σ) ∘ I.subsequence) N := by
            rw [hchild]
            exact insertion_residual_height I.toLogarithmInsertion hTC hheightC fresh hfresh
          obtain ⟨D, hD⟩ := ih N (Nat.lt_succ_self N) I.flag B' hB' child
            ((T ∘ σ) ∘ I.subsequence) (hTC.comp I.strictMono.tendsto_atTop) hchildHeight
          refine ⟨ResolvedFreeNode.prepend_restriction A selected T σ hσ
            (ResolvedFreeNode.descend_insertion I hTC hlower hheightC fresh hfresh child hchild D), ?_⟩
          exact LinearLogLift.trans (faithfulLinearLogExtension_restrict A B σ hσ) (LinearLogLift.trans hI hD)
        · refine ⟨ResolvedFreeNode.prepend_restriction A selected T σ hσ
            (ResolvedFreeNode.finish_insertion I hTC hlower hheightC
              (fun j hj => (hnew ⟨j, hj⟩).elim)), ?_⟩
          exact LinearLogLift.trans (faithfulLinearLogExtension_restrict A B σ hσ) ⟨B', hB', hI⟩

end Hilbert16.RawPackets
