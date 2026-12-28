import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagSequences.Extensions
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.ReducedMap
/-! # A divergent tuple retains a free real input -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets

open Set Filter Hilbert16.Blueprint Hilbert16.FlagSequences
open scoped Topology

/-- A joint affine reduction of a divergent coordinate has at least one
large basis scale. Source: 02-flags.tex:109–118; 11-counting.tex:838–849. -/
theorem linearFlagReduction_scaleCount_pos {d : ℕ} {input : ℕ → Space d}
    (D : LinearFlagReduction input) (i : Fin d)
    (hdiverges : Tendsto (fun q => |input q i|) atTop atTop) :
    0 < D.scaleCount := by
  by_contra h
  have hzero : D.scaleCount = 0 := by omega
  have hscale : D.flag.sequence.scale = fun _ => 0 := by
    funext q j
    exact (Nat.not_lt_zero j.val (hzero ▸ j.isLt)).elim
  let v : Space (D.scaleCount + D.ordinaryCount) := Fin.append 0 D.flag.ordinaryLimit
  have hcontinuous : Continuous (fun t : Space D.ordinaryCount =>
      Fin.append (0 : Space D.scaleCount) t) := by
    apply continuous_pi
    intro j
    refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · simpa only [Fin.append_left, Pi.zero_apply] using (continuous_const : Continuous (fun _ : Space D.ordinaryCount => (0 : ℝ)))
    · simpa only [Fin.append_right] using (continuous_apply l)
  have hcoordinates : Tendsto (fun q => D.coordinateChange (input (D.subsequence q)))
      atTop (𝓝 v) := by
    simpa only [D.exact_coordinates, hscale, v, Function.comp_def] using
      (hcontinuous.tendsto D.flag.ordinaryLimit).comp D.flag.ordinary_converges
  have hinput : Tendsto (fun q => input (D.subsequence q)) atTop
      (𝓝 (D.coordinateChange.symm v)) := by
    simpa only [Function.comp_def, D.coordinateChange.symm_apply_apply] using
      (D.coordinateChange.symm.continuous.tendsto v).comp hcoordinates
  have hlimit : Tendsto (fun q => |input (D.subsequence q) i|) atTop
      (𝓝 |D.coordinateChange.symm v i|) :=
    ((continuous_abs.comp (continuous_apply i)).tendsto _).comp hinput
  have hbounded : ∀ᶠ q in atTop,
      |input (D.subsequence q) i| < |D.coordinateChange.symm v i| + 1 :=
    hlimit.eventually (gt_mem_nhds (lt_add_one _))
  have hunbounded : ∀ᶠ q in atTop,
      |D.coordinateChange.symm v i| + 1 < |input (D.subsequence q) i| :=
    (hdiverges.comp D.strictMono.tendsto_atTop).eventually (eventually_gt_atTop _)
  obtain ⟨q, hq⟩ := (hbounded.and hunbounded).exists
  exact lt_asymm hq.1 hq.2

/-- The last node in a nonempty triangular signature is free, since a
dependent node would require a strictly later leading node.
Source: 02-flags.tex:33–49. -/
theorem flagSignature_free_nonempty {m k : ℕ} (F : FlagSignature m k)
    (hm : 0 < m) : Nonempty (Fin k) := by
  classical
  let last : Fin m := ⟨m - 1, by omega⟩
  by_cases hfree : last ∈ range F.freeNode
  · obtain ⟨j, _⟩ := hfree
    exact ⟨j⟩
  · obtain ⟨j, hj, _⟩ := F.leading last hfree
    have hlt := Fin.lt_def.mp hj
    have hjm := j.isLt
    dsimp [last] at hlt
    omega

/-- Retaining the large affine basis in a divergent tuple guarantees a
free input in every subsequent exact logarithmic extension.
Source: 02-flags.tex:109–158; 11-counting.tex:911–923. -/
theorem retainedExtension_free_nonempty {d : ℕ} {input : ℕ → Space d}
    (D : LinearFlagReduction input) (E : RetainingExtension D.flag) (i : Fin d)
    (hdiverges : Tendsto (fun q => |input q i|) atTop atTop) :
    Nonempty (Fin E.freeCount) := by
  have hlarge := linearFlagReduction_scaleCount_pos D i hdiverges
  let old : Fin D.scaleCount := ⟨0, hlarge⟩
  exact flagSignature_free_nonempty E.signature (Nat.zero_lt_of_lt (E.oldNode old).isLt)

end Hilbert16.RawPackets
