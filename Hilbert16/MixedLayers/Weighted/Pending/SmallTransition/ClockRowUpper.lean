import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.SmallCentralPassage.Expansion
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.OneRateLayers.LayerRawDefs
/-!
# An upper bound for the real part of the dominant clock of the small slope
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- A finite sum whose coefficients vanish before `lead` splits into the term at `lead` and the later terms. -/
private theorem sum_leading_split_re_upper (c : Fin m → ℝ) (lead : Fin m)
    (hlow : ∀ l, l < lead → c l = 0) (R : Fin m → ℝ) :
    ∑ l : Fin m, c l * R l =
      c lead * R lead + ∑ l ∈ Finset.univ.filter (lead < ·), c l * R l := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ lead)]
  congr 1
  symm
  apply Finset.sum_subset
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    exact Finset.mem_erase.mpr ⟨hl.ne', Finset.mem_univ l⟩
  · intro l hl hnot
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    have hlt : l < lead := lt_of_le_of_ne (not_lt.mp hnot) hl
    simp [hlow l hlt]

/-- The real part of `L` is at most `A_L Re Z_i` plus the later row terms and the ordinary part, when the scales after
`i = g.leadingNode 0` have nonnegative real parts. -/
theorem small_clock_L_re_upper {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (x : ComplexSpace (n + k)) (hnn : ∀ l, g.leadingNode 0 < l → 0 ≤ (flagScales (fastExtension D) x l).re) :
    (((fastChartData A).point x).1.1).re ≤
      g.leadingCoeff 0 * (flagScales (fastExtension D) x (g.leadingNode 0)).re +
        ∑ l ∈ Finset.univ.filter (fun l : Fin m => g.leadingNode 0 < l),
          |g.clockRow 0 l| * (flagScales (fastExtension D) x l).re +
        ‖((fastChartData A).clock 0).value (complexOrdinaryPart x)‖ := by
  have hcoef : ∀ l : Fin m, clockCoefficients (A.clockExpression 0) l = g.clockRow 0 l := by
    intro l
    rw [g.primary_eq 0]
    rfl
  have hre : (((fastChartData A).point x).1.1).re =
      ∑ l : Fin m, g.clockRow 0 l * (flagScales (fastExtension D) x l).re +
        (((fastChartData A).clock 0).value (complexOrdinaryPart x)).re := by
    dsimp only [MixedChartData.point, flagComplexClock]
    rw [Complex.add_re, Complex.re_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    rw [hcoef l, Complex.re_ofReal_mul]
  have hsplit : ∑ l : Fin m, g.clockRow 0 l * (flagScales (fastExtension D) x l).re =
      g.leadingCoeff 0 * (flagScales (fastExtension D) x (g.leadingNode 0)).re +
        ∑ l ∈ Finset.univ.filter (fun l : Fin m => g.leadingNode 0 < l),
          g.clockRow 0 l * (flagScales (fastExtension D) x l).re :=
    sum_leading_split_re_upper (fun l => g.clockRow 0 l) (g.leadingNode 0)
      (fun l hl => g.leading_before 0 l hl) (fun l => (flagScales (fastExtension D) x l).re)
  have htail : ∑ l ∈ Finset.univ.filter (fun l : Fin m => g.leadingNode 0 < l),
        g.clockRow 0 l * (flagScales (fastExtension D) x l).re ≤
      ∑ l ∈ Finset.univ.filter (fun l : Fin m => g.leadingNode 0 < l),
        |g.clockRow 0 l| * (flagScales (fastExtension D) x l).re := by
    apply Finset.sum_le_sum
    intro l hl
    rw [Finset.mem_filter] at hl
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (hnn l hl.2)
  have hv : (((fastChartData A).clock 0).value (complexOrdinaryPart x)).re ≤
      ‖((fastChartData A).clock 0).value (complexOrdinaryPart x)‖ :=
    Complex.re_le_norm _
  linarith [hre, hsplit, htail, hv]

end Hilbert16.MixedLayers
