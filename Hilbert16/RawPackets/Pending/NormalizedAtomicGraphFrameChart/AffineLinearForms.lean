import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagSequences.ExtensionTransport
import Hilbert16.FlagSequences.Extensions
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.LinearArguments
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.ReducedMap
/-! # Exact primary linear forms on retained real charts -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets

open Set Filter Hilbert16.Blueprint Hilbert16.FlagSequences
open scoped Topology

/-- Every original linear form retains constant scale coefficients, an
ordinary linear remainder, and the dependent logarithms of its basis and
polynomial factors after the same exact extension.
Source: 02-flags.tex:109–133; 11-counting.tex:838–854. -/
theorem retainedAffineMap_linear_form {d : ℕ} {input : ℕ → Space d}
    (D : LinearFlagReduction input) (E : RetainingExtension D.flag)
    (C : RealFlagCoordinates E.signature E.ordinaryCount E.flag.ordinaryLimit)
    (hdependent : ∀ i, E.oldNode i ∉ range E.signature.freeNode)
    (hlogs : ∀ i j, E.signature.coefficient (E.oldNode i) j ≠ 0 →
      j ∉ range E.signature.freeNode) (L : Space d →L[ℝ] ℝ) :
    ∃ (coefficient : Space E.scaleCount) (ordinary : Space E.ordinaryCount →L[ℝ] ℝ),
      (∀ j, coefficient j ≠ 0 → j ∉ range E.signature.freeNode) ∧
      (∀ j, coefficient j ≠ 0 → ∀ l, E.signature.coefficient j l ≠ 0 →
        l ∉ range E.signature.freeNode) ∧
      ∀ x, L (retainedAffineMap D E C x) = (∑ j, coefficient j * C.scale x j) +
        ordinary (fun l => x (Fin.castAdd E.freeCount l)) := by
  classical
  obtain ⟨c, ordinary, hsplit⟩ := linear_form_split
    (s := D.scaleCount) (r := D.ordinaryCount)
      (L.comp D.coordinateChange.symm.toContinuousLinearMap)
  let coefficient : Space E.scaleCount := fun l => ∑ i, if l = E.oldNode i then c i else 0
  have hretained : ∀ j, coefficient j ≠ 0 → j ∈ range E.oldNode := by
    intro j hj
    by_contra hnot
    apply hj
    apply Finset.sum_eq_zero
    intro i _
    exact if_neg (fun heq => hnot ⟨i, heq.symm⟩)
  refine ⟨coefficient, ordinary.comp (ordinaryCoordinateProjection E.retainedOrdinary), ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨i, rfl⟩ := hretained j hj
    exact hdependent i
  · intro j hj l hl
    obtain ⟨i, rfl⟩ := hretained j hj
    exact hlogs i l hl
  · intro x
    have hsum : (∑ l, coefficient l * C.scale x l) =
        ∑ i, c i * C.scale x (E.oldNode i) := by
      simp only [coefficient, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      simp only [ite_mul, zero_mul]
      simp
    change (L.comp D.coordinateChange.symm.toContinuousLinearMap)
      (Fin.append (fun i => C.scale x (E.oldNode i))
        (fun i => x (Fin.castAdd E.freeCount (E.retainedOrdinary i)))) = _
    rw [hsplit, hsum]
    rfl

theorem retainedAffineMap_linear_affine {d : ℕ} {input : ℕ → Space d}
    (D : LinearFlagReduction input) (E : RetainingExtension D.flag)
    (C : RealFlagCoordinates E.signature E.ordinaryCount E.flag.ordinaryLimit)
    (hdependent : ∀ i, E.oldNode i ∉ range E.signature.freeNode)
    (hlogs : ∀ i j, E.signature.coefficient (E.oldNode i) j ≠ 0 →
      j ∉ range E.signature.freeNode) (L : Space d →L[ℝ] ℝ) :
    FlagAffine C (fun x => L (retainedAffineMap D E C x)) := by
  obtain ⟨c, ordinary, hdep, _, hidentity⟩ := retainedAffineMap_linear_form D E C hdependent hlogs L
  exact ⟨c, ordinary, hdep, fun x _ => ordinary.analyticAt x, fun x _ => hidentity x⟩

end Hilbert16.RawPackets
