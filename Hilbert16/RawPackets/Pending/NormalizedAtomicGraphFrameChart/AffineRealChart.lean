import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagSequences.Extensions
import Hilbert16.FlagSequences.FlagOperations
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.LinearLogInsertion
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.LinearLogLift
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.LinearRealChart
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.LinearRootConversion
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.LogarithmicGraph
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.NonemptyFreeInput
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.ReducedMap
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.RetainedInverse
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.TriangularRealization
/-! # The simultaneous affine and logarithmic real chart of a divergent tuple -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets

open Set Filter Hilbert16.Blueprint Hilbert16.FlagSequences
open scoped Topology

/-- Joint affine reduction, conversion of the old basis and its polynomial
logarithms, faithful finite saturation, and triangular real realization
produce one injective analytic chart of the same divergent input tuple.
The exact retained values give the reference hits, and the surviving free
input is available for per-anchor graph recovery.
Source: 02-flags.tex:25–49,92–158; 11-counting.tex:838–854,911–923. -/
theorem faithful_affine_real_chart {d : ℕ} (input : ℕ → Space d) (i : Fin d)
    (hdiverges : Tendsto (fun q => |input q i|) atTop atTop) :
    ∃ D : LinearFlagReduction input, ∃ E : RetainingExtension D.flag,
      ∃ B : Space E.ordinaryCount →L[ℝ] Space E.scaleCount,
        LinearFlagBackground E.flag B ∧
        FaithfulLinearLogExtension E
          (0 : Space D.ordinaryCount →L[ℝ] Space D.scaleCount) B ∧
        ∃ C : RealFlagCoordinates E.signature E.ordinaryCount E.flag.ordinaryLimit,
          C.background = B ∧ C.flag = E.flag.sequence ∧
          (∀ q, (fun j => C.reference q (Fin.castAdd E.freeCount j)) = E.flag.ordinary q) ∧
          Nonempty (Fin E.freeCount) ∧
          (∀ j, E.oldNode j ∉ range E.signature.freeNode) ∧
          (∀ j l, E.signature.coefficient (E.oldNode j) l ≠ 0 →
            l ∉ range E.signature.freeNode) ∧
          InjOn (retainedAffineMap D E C) C.domain ∧
          ContinuousOn (retainedAffineMap D E C) C.domain ∧
          (∀ j, FlagAffine C (fun x => retainedAffineMap D E C x j)) ∧
          (∀ q, retainedAffineMap D E C (C.reference q) = input (D.subsequence (E.subsequence q))) ∧
          C.ordinaryDomain = Metric.ball E.flag.ordinaryLimit 1 ∧
          C.freeDomain = positiveFreeDomain E.freeCount := by
  obtain ⟨D, hD⟩ := linear_reduction_with_linear_background input
  obtain ⟨E, ⟨B, hB, hE⟩, hsaturated, hdependent, hlogs⟩ :=
    linear_basis_saturation D.flag 0 hD
  obtain ⟨σ, hσ, C, hordinaryDomain, hfreeDomain, hbackground, hscale, hflag, href⟩ :=
    linearRealChart_exists E.flag B hB hsaturated 1 zero_lt_one
  let R := RetainingExtension.restrict E.flag σ hσ
  let Q := E.trans R
  have hQ : FaithfulLinearLogExtension Q 0 B :=
    hE.trans (faithfulLinearLogExtension_restrict E.flag B σ hσ)
  have hordinary : ∀ q,
      (fun j => C.reference q (Fin.castAdd Q.freeCount j)) = Q.flag.ordinary q := by
    intro q
    change (fun j => C.reference q (Fin.castAdd E.freeCount j)) = E.flag.ordinary (σ q)
    rw [href q]
    simp only [Fin.append_left]
  have hreferenceScale : ∀ q, C.scale (C.reference q) = Q.flag.sequence.scale q := by
    intro q
    rw [← C.reference_scale q, hflag]
    rfl
  have hdep : ∀ j, Q.oldNode j ∉ range Q.signature.freeNode := hdependent
  refine ⟨D, Q, B, hB.restrict σ hσ, hQ, C, hbackground, hflag, hordinary,
    retainedExtension_free_nonempty D Q i hdiverges, hdep, hlogs, ?_,
    retainedAffineMap_continuous D Q C, retainedAffineMap_affine D Q C hdep,
    retainedAffineMap_hit D Q C hreferenceScale hordinary, hordinaryDomain, hfreeDomain⟩
  exact retainedAffineMap_injective_of_faithful D Q C B hQ
    (fun t _ => congrFun hbackground t)

end Hilbert16.RawPackets
