import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagSequences.Extensions
import Hilbert16.FlagSequences.LogarithmInsertion
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.LinearFiniteSaturation
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.LinearLogInsertion
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.LinearLogLift
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.LogarithmicGraph
/-! # Converting the finite affine basis and its polynomial logarithms -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets

open Set Filter Hilbert16.Blueprint Hilbert16.FlagSequences
open scoped Topology

/-- Convert the specified old scales by actual logarithm insertions, with
their values retained and an injective graph projection. A scale already
dependent requires no insertion.
Source: 02-flags.tex:109–133; 11-counting.tex:838–849. -/
theorem linear_convert_roots {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F n) (B : Space n →L[ℝ] Space m)
    (hB : LinearFlagBackground A B) (roots : Finset (Fin m)) :
    ∃ E : RetainingExtension A, LinearLogLift E B ∧
      ∀ i ∈ roots, E.oldNode i ∉ range E.signature.freeNode := by
  classical
  induction roots using Finset.induction_on with
  | empty =>
    exact ⟨RetainingExtension.refl A, LinearLogLift.refl hB,
      fun i hi => (Finset.notMem_empty i hi).elim⟩
  | @insert a roots _ ih =>
    obtain ⟨E, ⟨B', hB', hE⟩, hdependent⟩ := ih
    by_cases hfree : E.oldNode a ∈ range E.signature.freeNode
    · obtain ⟨selected, hselected⟩ := hfree
      obtain ⟨I, B'', hB'', hI⟩ := linearLogarithmInsertion E.flag B' hB' selected
      refine ⟨E.trans I.retaining, LinearLogLift.trans hE ⟨B'', hB'', hI⟩, ?_⟩
      intro i hi
      change I.oldNode (E.oldNode i) ∉ range I.signature.freeNode
      rcases Finset.mem_insert.mp hi with rfl | hi
      · intro h
        exact ((I.free_preservation (E.oldNode i) ⟨selected, hselected⟩).mp h) hselected.symm
      · exact I.old_dependent (E.oldNode i) (hdependent i hi)
    · refine ⟨E, ⟨B', hB', hE⟩, ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hfree
      · exact hdependent i hi

/-- Convert the old basis, then the finite support of its logarithmic rows,
and finally saturate. Later insertions add no terms to these old rows, so
both logarithm requirements survive on the same retained old nodes.
Source: 02-flags.tex:109–158; 11-counting.tex:838–854. -/
theorem linear_basis_saturation {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F n) (B : Space n →L[ℝ] Space m)
    (hB : LinearFlagBackground A B) :
    ∃ E : RetainingExtension A, LinearLogLift E B ∧ Saturated E.flag.sequence ∧
      (∀ i, E.oldNode i ∉ range E.signature.freeNode) ∧
      ∀ i j, E.signature.coefficient (E.oldNode i) j ≠ 0 →
        j ∉ range E.signature.freeNode := by
  classical
  obtain ⟨E, ⟨B', hB', hE⟩, hdependent⟩ := linear_convert_roots A B hB Finset.univ
  have hdep : ∀ i, E.oldNode i ∉ range E.signature.freeNode :=
    fun i => hdependent i (Finset.mem_univ i)
  let support : Finset (Fin E.scaleCount) :=
    Finset.univ.filter (fun j => ∃ i, E.signature.coefficient (E.oldNode i) j ≠ 0)
  obtain ⟨D, ⟨B'', hB'', hD⟩, hsupport⟩ := linear_convert_roots E.flag B' hB' support
  obtain ⟨H, hH, hsaturated⟩ := linear_finite_saturation D.flag B'' hB''
  let Q := D.trans H
  have hQ : LinearLogLift Q B' := LinearLogLift.trans hD hH
  refine ⟨E.trans Q, LinearLogLift.trans hE hQ, hsaturated, ?_, ?_⟩
  · intro i
    exact Q.old_dependent (E.oldNode i) (hdep i)
  · intro i j hj
    change Q.signature.coefficient (Q.oldNode (E.oldNode i)) j ≠ 0 at hj
    by_cases hold : j ∈ range Q.oldNode
    · obtain ⟨a, rfl⟩ := hold
      rw [Q.old_coefficient (E.oldNode i) (hdep i) a] at hj
      have ha : a ∈ support := Finset.mem_filter.mpr ⟨Finset.mem_univ a, ⟨i, hj⟩⟩
      exact H.old_dependent (D.oldNode a) (hsupport a ha)
    · exact (hj (Q.no_new_old_terms (E.oldNode i) (hdep i) j hold)).elim

end Hilbert16.RawPackets
