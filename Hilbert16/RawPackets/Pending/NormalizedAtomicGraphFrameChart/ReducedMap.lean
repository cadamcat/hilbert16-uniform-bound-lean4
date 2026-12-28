import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagSequences.ExtensionTransport
import Hilbert16.FlagSequences.Extensions
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.LinearArguments
/-! # The retained affine map after logarithm insertion -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets

open Set Filter Hilbert16.Blueprint Hilbert16.FlagSequences
open scoped Topology

variable {d : ℕ} {input : ℕ → Space d} (D : LinearFlagReduction input)
  (E : RetainingExtension D.flag)
  (C : RealFlagCoordinates E.signature E.ordinaryCount E.flag.ordinaryLimit)

/-- Reconstruct the original tuple using the same old scales and ordinary
coordinates retained by the actual logarithmic extension.
Source: 02-flags.tex:109–133; 11-counting.tex:838–849. -/
def retainedAffineMap : Space (E.ordinaryCount + E.freeCount) → Space d :=
  fun x => D.coordinateChange.symm
    (Fin.append (fun i => C.scale x (E.oldNode i))
      (fun j => x (Fin.castAdd E.freeCount (E.retainedOrdinary j))))

/-- The retained affine reconstruction is continuous on the independent chart.
Source: 02-flags.tex:109–133. -/
theorem retainedAffineMap_continuous : ContinuousOn (retainedAffineMap D E C) C.domain := by
  have hanalytic : AnalyticOnNhd ℝ (retainedAffineMap D E C) C.domain := by
    intro x hx
    refine (D.coordinateChange.symm.analyticAt _).comp ?_
    apply analyticAt_pi_iff.mpr
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      exact ((ContinuousLinearMap.proj (E.oldNode j) : Space E.scaleCount →L[ℝ] ℝ).analyticAt _).comp
        (C.scale_analytic x hx)
    · simp only [Fin.append_right]
      exact (ContinuousLinearMap.proj (Fin.castAdd E.freeCount (E.retainedOrdinary j)) :
        Space (E.ordinaryCount + E.freeCount) →L[ℝ] ℝ).analyticAt x
  exact hanalytic.continuousOn

/-- Every convergent linear argument of the original tuple remains an
ordinary analytic argument after the actual extension. Its identity holds
on independent chart inputs, before imposing graph equations.
Source: 02-flags.tex:109–133; 11-counting.tex:838–854. -/
theorem retainedAffineMap_ordinary_arguments {u : ℕ}
    (L : Space d →L[ℝ] Space u) (v : Space u)
    (hlimit : Tendsto (fun q => L (input q)) atTop (𝓝 v)) :
    ∃ ordinary : Space E.ordinaryCount →L[ℝ] Space u,
      ∀ x, L (retainedAffineMap D E C x) =
        ordinary (fun j => x (Fin.castAdd E.freeCount j)) := by
  obtain ⟨ordinary, hordinary⟩ := linearFlagReduction_ordinary_linear_map D L v hlimit
  refine ⟨ordinary.comp (ordinaryCoordinateProjection E.retainedOrdinary), ?_⟩
  intro x
  exact hordinary (fun i => C.scale x (E.oldNode i))
    (fun j => x (Fin.castAdd E.freeCount (E.retainedOrdinary j)))

/-- Once the old basis scales are dependent, every original enlarged
coordinate has the required affine form on the full independent chart.
Source: 02-flags.tex:109–133; 11-counting.tex:838–849. -/
theorem retainedAffineMap_affine
    (hdependent : ∀ i, E.oldNode i ∉ range E.signature.freeNode) (j : Fin d) :
    FlagAffine C (fun x => retainedAffineMap D E C x j) := by
  classical
  let L : Space (D.scaleCount + D.ordinaryCount) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj j).comp D.coordinateChange.symm.toContinuousLinearMap
  obtain ⟨c, ordinary, hsplit⟩ := linear_form_split
    (s := D.scaleCount) (r := D.ordinaryCount) L
  let coefficient : Space E.scaleCount := fun l =>
    ∑ i, if l = E.oldNode i then c i else 0
  let remainder := ordinary.comp (ordinaryCoordinateProjection E.retainedOrdinary)
  refine ⟨coefficient, remainder, ?_, (fun x _ => remainder.analyticAt x), ?_⟩
  · intro l hl hfree
    apply hl
    apply Finset.sum_eq_zero
    intro i _
    split_ifs with hi
    · exact (hdependent i (hi ▸ hfree)).elim
    · rfl
  · intro x _
    have hsum : (∑ l, coefficient l * C.scale x l) =
        ∑ i, c i * C.scale x (E.oldNode i) := by
      simp only [coefficient, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      simp only [ite_mul, zero_mul]
      simp
    change L (Fin.append (fun i => C.scale x (E.oldNode i))
      (fun i => x (Fin.castAdd E.freeCount (E.retainedOrdinary i)))) = _
    rw [hsplit, hsum]
    rfl

/-- The affine form is elementary with a zero exponential term.
Source: 02-flags.tex:109–133. -/
theorem flagAffine_elementary {s r k : ℕ} {F : FlagSignature s k} {b : Space r}
    {C : RealFlagCoordinates F r b} {f : Space (r + k) → ℝ}
    (h : FlagAffine C f) : FlagElementary C f := by
  obtain ⟨c, remainder, hdependent, hanalytic, hidentity⟩ := h
  refine ⟨c, 0, remainder, 0, hdependent, hanalytic, analyticOnNhd_const, ?_⟩
  intro x hx
  simpa only [Pi.zero_apply, zero_mul, add_zero] using hidentity x hx

/-- Exact reference values survive the same composed subsequence; no
independently chosen affine representation is substituted.
Source: 02-flags.tex:109–133; 11-counting.tex:838–854. -/
theorem retainedAffineMap_hit
    (hscale : ∀ q, C.scale (C.reference q) = E.flag.sequence.scale q)
    (hordinary : ∀ q,
      (fun i => C.reference q (Fin.castAdd E.freeCount i)) = E.flag.ordinary q) :
    ∀ q, retainedAffineMap D E C (C.reference q) =
      input (D.subsequence (E.subsequence q)) := by
  intro q
  apply D.coordinateChange.injective
  change D.coordinateChange (D.coordinateChange.symm _) = _
  rw [D.coordinateChange.apply_symm_apply, D.exact_coordinates]
  ext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [Fin.append_left, hscale, E.old_scale]
  · simp only [Fin.append_right]
    exact (congrFun (hordinary q) (E.retainedOrdinary i)).trans (E.retained_values q i)

end Hilbert16.RawPackets
