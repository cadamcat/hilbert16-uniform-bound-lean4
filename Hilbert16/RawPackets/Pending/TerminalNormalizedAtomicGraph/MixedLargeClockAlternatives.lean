import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedClockReduction
/-! # Actual mixed large clocks before source normalization -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

private theorem mixed_large_not_bounded (f : ℕ → ℝ) (large : Tendsto f atTop atTop)
    (bounded : BddAbove (Set.range f)) : False := by
  obtain ⟨M, hM⟩ := bounded
  obtain ⟨n, hn⟩ := (large.eventually_gt_atTop M).exists
  exact (not_lt_of_ge (hM (Set.mem_range_self n))) hn

/-- An undamped mixed passage cannot have bounded length and divergent
second clock: its independent slope guard bounds the latter. The finite
length damped alternative therefore retains the actual divergent W.
Source: 08-mixed.tex:3–39; 10-terminal.tex:1085–1105. -/
theorem mixed_selected_large_clock_alternatives {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ K.domain)
    (limits : ∀ i : Fin 2,
      (∃ r : ℝ, 0 ≤ r ∧ Tendsto (fun n => (PrimitiveCertificate.mixed S C).clock i (sequence n)) atTop (𝓝 r)) ∨
        Tendsto (fun n => (PrimitiveCertificate.mixed S C).clock i (sequence n)) atTop atTop)
    (large : ∃ i : Fin 2, Tendsto (fun n => (PrimitiveCertificate.mixed S C).clock i (sequence n)) atTop atTop) :
    Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop ∨
      (S.damped = true ∧ ∃ L : ℝ, 0 ≤ L ∧
        Tendsto (fun n => (C.layout (sequence n)).1) atTop (𝓝 L) ∧
        Tendsto (fun n => (C.layout (sequence n)).2.1) atTop atTop) := by
  have hLlimits : (∃ r : ℝ, 0 ≤ r ∧ Tendsto (fun n => (C.layout (sequence n)).1) atTop (𝓝 r)) ∨
      Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop := by
    simpa [PrimitiveCertificate.clock] using limits 0
  have hWlimits : (∃ r : ℝ, 0 ≤ r ∧ Tendsto (fun n => (C.layout (sequence n)).2.1) atTop (𝓝 r)) ∨
      Tendsto (fun n => (C.layout (sequence n)).2.1) atTop atTop := by
    simpa [PrimitiveCertificate.clock] using limits 1
  rcases hLlimits with ⟨L, hL0, hL⟩ | hL
  · have hW : Tendsto (fun n => (C.layout (sequence n)).2.1) atTop atTop := by
      rcases hWlimits with ⟨W, _, hW⟩ | hW
      · obtain ⟨i, hi⟩ := large
        have hi' : i = 0 ∨ i = 1 := by omega
        rcases hi' with rfl | rfl
        · exact (mixed_large_not_bounded _ hi hL.bddAbove_range).elim
        · exact (mixed_large_not_bounded _ hi hW.bddAbove_range).elim
      · exact hW
    have hdamp : S.damped = true := by
      cases h : S.damped with
      | true => rfl
      | false =>
          exact (mixed_large_not_bounded _ hW
            (mixed_undamped_second_clock_bounded C h sequence admitted hL.bddAbove_range)).elim
    exact Or.inr ⟨hdamp, L, hL0, hL, hW⟩
  · exact Or.inl hL

end Hilbert16.RawPackets
