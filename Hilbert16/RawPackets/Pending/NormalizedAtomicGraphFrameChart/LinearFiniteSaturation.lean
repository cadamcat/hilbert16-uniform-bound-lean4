import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagSequences.ControlledExtensions
import Hilbert16.FlagSequences.Extensions
import Hilbert16.FlagSequences.FreeSetResolution
import Hilbert16.FlagSequences.HeightBlockResolution
import Hilbert16.FlagSequences.HeightDecisions
import Hilbert16.FlagSequences.SaturationProgress
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.LinearHeightBlock
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.LinearLogLift
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.LogarithmicGraph
/-! # Finite saturation retaining linear backgrounds and inverse data -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets

open Set Filter Hilbert16.Blueprint Hilbert16.FlagSequences
open scoped Topology

/-- Process the remaining actual dependent blocks with faithful logarithm
insertions. The strictly decreasing count is the count of unprocessed
dependent nodes, and every composition retains the same old coordinates.
Source: 02-flags.tex:132–158. -/
theorem linear_saturation_from_processed_barrier (N : ℕ) :
    ∀ {m k n : ℕ} {F : FlagSignature m k} (A : OrdinaryFlag F n)
      (B : Space n →L[ℝ] Space m), LinearFlagBackground A B →
      ∀ (barrier : Option (Fin m)), HeightSeparated A.sequence →
      ProcessedSaturationCut A.sequence barrier →
      (unprocessedDependents A.sequence barrier).card = N →
      ∃ E : RetainingExtension A, LinearLogLift E B ∧ Saturated E.flag.sequence := by
  classical
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro m k n F A B hB barrier hA hcut hcard
    by_cases hwork : (unprocessedDependents A.sequence barrier).Nonempty
    · let pending := unprocessedDependents A.sequence barrier
      let d := pending.min' hwork
      have hd : UnprocessedDependent A.sequence barrier d :=
        mem_unprocessedDependents.mp (pending.min'_mem hwork)
      have hfirst : ∀ a, UnprocessedDependent A.sequence barrier a → d ≤ a := by
        intro a ha
        exact pending.min'_le a (mem_unprocessedDependents.mpr ha)
      obtain ⟨reference, hreference, E, B', hB', hE⟩ :=
        linear_saturate_one_height_block A B hB hA d
      have hclass : SameHeight A.sequence d reference := ⟨hreference.2, hreference.1⟩
      have hnext := processed_cut_after_block hA hcut hfirst hclass E
      have hsmaller : (unprocessedDependents E.flag.sequence (some (E.oldNode reference))).card < N := by
        rw [← hcard]
        exact unprocessed_count_decreases hA hd hclass E
      obtain ⟨D, hD, hsaturated⟩ := ih _ hsmaller E.flag B' hB'
        (some (E.oldNode reference)) E.height_selected hnext rfl
      exact ⟨E.toRetainingExtension.trans D, LinearLogLift.trans hE hD, hsaturated⟩
    · have hnone : ∀ i, ¬ UnprocessedDependent A.sequence barrier i := by
        intro i hi
        exact hwork ⟨i, mem_unprocessedDependents.mpr hi⟩
      refine ⟨RetainingExtension.refl A, LinearLogLift.refl hB, hA, ?_⟩
      intro i j hi hj hheight
      exact hcut i j hi hj (hnone i) hheight

/-- Finite saturation of an ordinary flag with a linear background is
constructed by the faithful insertions, not by choosing an arbitrary
saturation certificate. Its retained projection is injective on the full
exact logarithmic graph.
Source: 02-flags.tex:92–158; 11-counting.tex:838–854. -/
theorem linear_finite_saturation {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F n) (B : Space n →L[ℝ] Space m)
    (hB : LinearFlagBackground A B) :
    ∃ E : RetainingExtension A, LinearLogLift E B ∧ Saturated E.flag.sequence := by
  obtain ⟨σ, hσ, hselected⟩ := exists_heightSeparated_subsequence A.sequence
  let E := RetainingExtension.restrict A σ hσ
  obtain ⟨D, hD, hsaturated⟩ := linear_saturation_from_processed_barrier
    (unprocessedDependents E.flag.sequence none).card E.flag B (hB.restrict σ hσ) none
    hselected (processed_cut_initial E.flag.sequence) rfl
  exact ⟨E.trans D,
    LinearLogLift.trans (faithfulLinearLogExtension_restrict A B σ hσ) hD, hsaturated⟩

end Hilbert16.RawPackets
