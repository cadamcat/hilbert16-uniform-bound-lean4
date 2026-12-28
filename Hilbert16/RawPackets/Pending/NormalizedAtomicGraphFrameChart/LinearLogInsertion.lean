import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagSequences.Extensions
import Hilbert16.FlagSequences.LinearReduction
import Hilbert16.FlagSequences.LogarithmInsertion
import Hilbert16.FlagSequences.ScalarElimination
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.BoundedLogInsertion
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.BoundedLogProjection
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.LogarithmicGraph
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.UnboundedLogInsertion
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.UnboundedLogProjection
/-! # Logarithm insertion retaining the ordinary backgrounds and inverse -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.FlagSequences
open scoped Topology

/-- Logarithmic scalar elimination chooses its actual bounded or divergent
residual. The resulting insertion retains a linear ordinary background and
an injective projection of its exact relation graph.
Source: 02-flags.tex:109–133. -/
theorem linearLogarithmInsertion {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F n) (B : Space n →L[ℝ] Space m)
    (hB : LinearFlagBackground A B) (selected : Fin k) :
    ∃ I : FreeResidualInsertion A selected,
      ∃ B' : Space I.ordinaryCount →L[ℝ] Space I.scaleCount,
        LinearFlagBackground I.flag B' ∧ FaithfulLinearLogExtension I.retaining B B' := by
  obtain ⟨E⟩ := scalar_elimination A.sequence.scale
    (fun q => Real.log (A.sequence.scale q (F.freeNode selected)))
    A.sequence.positive A.sequence.diverges A.sequence.hierarchy
  rcases E.residual_kind with ⟨L, hL⟩ | ⟨hp, hd, cut, hcut, hbefore, hafter⟩
  · exact ⟨boundedLogInsertion A selected E L hL,
      boundedLogBackground B (F.freeNode selected),
      boundedLogInsertion_background A selected E L hL B hB,
      boundedLogInsertion_faithful A selected E L hL B⟩
  · exact ⟨unboundedLogInsertion A selected E hp hd cut hcut hbefore hafter,
      insertedLogBackground B ⟨cut, Nat.lt_succ_of_le hcut⟩,
      unboundedLogInsertion_background A selected E hp hd cut hcut hbefore hafter B hB,
      unboundedLogInsertion_faithful A selected E hp hd cut hcut hbefore hafter B⟩

/-- Free-node background values impose no relation, so they can be set to
zero without changing any actual input, scale, or ordinary coordinate.
Source: 02-flags.tex:109–118. -/
def zeroBackgroundReduction {d : ℕ} {input : ℕ → Space d}
    (D : LinearFlagReduction input) : LinearFlagReduction input where
  scaleCount := D.scaleCount
  ordinaryCount := D.ordinaryCount
  coordinateChange := D.coordinateChange
  signature := D.signature
  all_free := D.all_free
  flag := {
    sequence := {
      scale := D.flag.sequence.scale
      positive := D.flag.sequence.positive
      diverges := D.flag.sequence.diverges
      hierarchy := D.flag.sequence.hierarchy
      background := fun _ => 0
      backgroundLimit := 0
      background_converges := tendsto_const_nhds
      exact_dependency := by intro q i hi; exact (hi (D.all_free i)).elim }
    ordinary := D.flag.ordinary
    ordinaryLimit := D.flag.ordinaryLimit
    ordinary_converges := D.flag.ordinary_converges
    chart := D.flag.chart
    chart_open := D.flag.chart_open
    selected_inside := D.flag.selected_inside
    backgroundValue := fun _ _ => 0
    background_analytic := fun _ => analyticOnNhd_const
    background_identity := by intro q i hi; exact (hi (D.all_free i)).elim }
  subsequence := D.subsequence
  strictMono := D.strictMono
  exact_coordinates := D.exact_coordinates

/-- Joint affine reduction has an actual representative with zero linear
background, ready for the faithful logarithmic insertion construction.
Source: 02-flags.tex:109–133. -/
theorem linear_reduction_with_linear_background {d : ℕ} (input : ℕ → Space d) :
    ∃ D : LinearFlagReduction input,
      LinearFlagBackground D.flag (0 : Space D.ordinaryCount →L[ℝ] Space D.scaleCount) := by
  obtain ⟨D⟩ := linear_reduction input
  refine ⟨zeroBackgroundReduction D, ?_⟩
  constructor
  · intro q; rfl
  · intro t j; rfl

end Hilbert16.RawPackets
