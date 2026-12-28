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
# Real parts of the two clocks of the small slope against their rows
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- A real row whose entries vanish below `lead` splits off its term at `lead` from the sum over all indices. -/
private theorem smallClockRows_split_leading (c Z : Fin m → ℝ) (lead : Fin m)
    (hlow : ∀ l, l < lead → c l = 0) :
    ∑ l, c l * Z l = c lead * Z lead + ∑ l ∈ Finset.univ.filter (fun l => lead < l), c l * Z l := by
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
    have hlt : l < lead := lt_of_le_of_ne (le_of_not_gt hnot) hl
    simp [hlow l hlt]

/-- The complex clock at a primary clock index is its coefficient row against the complex flag scales, plus the
ordinary remainder of that clock. -/
private theorem smallClockRows_clock_eq {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) (j : Fin 2) (x : ComplexSpace (n + k)) :
    flagComplexClock (fastExtension D) (A.clockExpression j) ((fastChartData A).clock j) x =
      ∑ l, (g.clockRow j l : ℂ) * flagScales (fastExtension D) x l +
        ((fastChartData A).clock j).value (complexOrdinaryPart x) := by
  unfold flagComplexClock
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [g.primary_eq j]
  rfl

/-- The real part of `L` is at least `A_L Re Z_i` minus the later row terms and the ordinary part, and that of `W` is at
most its row terms after `i` plus its ordinary part, when the scales after `i = g.leadingNode 0` have nonnegative real
parts. -/
theorem small_clocks_re_bounds {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (x : ComplexSpace (n + k)) (hnn : ∀ l, g.leadingNode 0 < l → 0 ≤ (flagScales (fastExtension D) x l).re) :
    g.leadingCoeff 0 * (flagScales (fastExtension D) x (g.leadingNode 0)).re -
        ∑ l ∈ Finset.univ.filter (fun l : Fin m => g.leadingNode 0 < l),
          |g.clockRow 0 l| * (flagScales (fastExtension D) x l).re -
        ‖((fastChartData A).clock 0).value (complexOrdinaryPart x)‖ ≤
      (((fastChartData A).point x).1.1).re ∧
    (((fastChartData A).point x).1.2).re ≤
      ∑ l ∈ Finset.univ.filter (fun l : Fin m => g.leadingNode 0 < l),
          |g.clockRow 1 l| * (flagScales (fastExtension D) x l).re +
        ‖((fastChartData A).clock 1).value (complexOrdinaryPart x)‖ := by
  have hL : ((fastChartData A).point x).1.1 =
      ∑ l, (g.clockRow 0 l : ℂ) * flagScales (fastExtension D) x l +
        ((fastChartData A).clock 0).value (complexOrdinaryPart x) :=
    smallClockRows_clock_eq g 0 x
  have hW : ((fastChartData A).point x).1.2 =
      ∑ l, (g.clockRow 1 l : ℂ) * flagScales (fastExtension D) x l +
        ((fastChartData A).clock 1).value (complexOrdinaryPart x) :=
    smallClockRows_clock_eq g 1 x
  -- real parts of the two clocks as sums of real coefficients times real scales
  have hreL : (((fastChartData A).point x).1.1).re =
      ∑ l, g.clockRow 0 l * (flagScales (fastExtension D) x l).re +
        (((fastChartData A).clock 0).value (complexOrdinaryPart x)).re := by
    rw [hL]
    simp only [Complex.add_re, Complex.re_sum, Complex.re_ofReal_mul]
  have hreW : (((fastChartData A).point x).1.2).re =
      ∑ l, g.clockRow 1 l * (flagScales (fastExtension D) x l).re +
        (((fastChartData A).clock 1).value (complexOrdinaryPart x)).re := by
    rw [hW]
    simp only [Complex.add_re, Complex.re_sum, Complex.re_ofReal_mul]
  -- the coefficient rows vanish below their leading nodes; the leading node of clock 0 is earlier
  have hlow0 : ∀ l, l < g.leadingNode 0 → g.clockRow 0 l = 0 := fun l hl => g.leading_before 0 l hl
  have hlow1 : ∀ l, l < g.leadingNode 1 → g.clockRow 1 l = 0 := fun l hl => g.leading_before 1 l hl
  have hother : otherMixedClock (0 : Fin 2) = 1 := rfl
  have hdom : g.leadingNode 0 < g.leadingNode 1 := by
    have h := g.dominant_earlier
    rwa [hother] at h
  have hlc : g.leadingCoeff 0 = g.clockRow 0 (g.leadingNode 0) := rfl
  -- the leading term of the row of clock 0 splits off
  have hsplit : ∑ l, g.clockRow 0 l * (flagScales (fastExtension D) x l).re =
      g.clockRow 0 (g.leadingNode 0) * (flagScales (fastExtension D) x (g.leadingNode 0)).re +
        ∑ l ∈ Finset.univ.filter (fun l : Fin m => g.leadingNode 0 < l),
          g.clockRow 0 l * (flagScales (fastExtension D) x l).re :=
    smallClockRows_split_leading (g.clockRow 0) (fun l => (flagScales (fastExtension D) x l).re)
      (g.leadingNode 0) hlow0
  -- the later terms of row 0 are bounded below by the absolute values of their coefficients
  have hlower : -(∑ l ∈ Finset.univ.filter (fun l : Fin m => g.leadingNode 0 < l),
        |g.clockRow 0 l| * (flagScales (fastExtension D) x l).re) ≤
      ∑ l ∈ Finset.univ.filter (fun l : Fin m => g.leadingNode 0 < l),
        g.clockRow 0 l * (flagScales (fastExtension D) x l).re := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro l hl
    have hr : 0 ≤ (flagScales (fastExtension D) x l).re := hnn l (Finset.mem_filter.mp hl).2
    have h1 : -|g.clockRow 0 l| * (flagScales (fastExtension D) x l).re ≤
        g.clockRow 0 l * (flagScales (fastExtension D) x l).re :=
      mul_le_mul_of_nonneg_right (neg_abs_le _) hr
    linarith
  -- the ordinary remainder of clock 0 has real part at least minus its norm
  have hv0 : -‖((fastChartData A).clock 0).value (complexOrdinaryPart x)‖ ≤
      (((fastChartData A).clock 0).value (complexOrdinaryPart x)).re := by
    have h1 := Complex.abs_re_le_norm (((fastChartData A).clock 0).value (complexOrdinaryPart x))
    have h2 := neg_abs_le (((fastChartData A).clock 0).value (complexOrdinaryPart x)).re
    linarith
  refine ⟨?_, ?_⟩
  · rw [hreL, hlc]
    linarith
  · -- row 1 vanishes up to its leading node, which lies after the leading node of clock 0
    have hWsum : ∑ l, g.clockRow 1 l * (flagScales (fastExtension D) x l).re ≤
        ∑ l ∈ Finset.univ.filter (fun l : Fin m => g.leadingNode 0 < l),
          |g.clockRow 1 l| * (flagScales (fastExtension D) x l).re := by
      have hsub : ∑ l ∈ Finset.univ.filter (fun l : Fin m => g.leadingNode 0 < l),
            g.clockRow 1 l * (flagScales (fastExtension D) x l).re =
          ∑ l, g.clockRow 1 l * (flagScales (fastExtension D) x l).re := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro l _ hl
        have hnot : ¬ (g.leadingNode 0 < l) :=
          fun h => hl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, h⟩)
        have hlt : l < g.leadingNode 1 := lt_of_le_of_lt (not_lt.mp hnot) hdom
        rw [hlow1 l hlt, zero_mul]
      rw [← hsub]
      apply Finset.sum_le_sum
      intro l hl
      have hr : 0 ≤ (flagScales (fastExtension D) x l).re := hnn l (Finset.mem_filter.mp hl).2
      exact mul_le_mul_of_nonneg_right (le_abs_self _) hr
    have hv1 : (((fastChartData A).clock 1).value (complexOrdinaryPart x)).re ≤
        ‖((fastChartData A).clock 1).value (complexOrdinaryPart x)‖ :=
      (le_abs_self _).trans (Complex.abs_re_le_norm _)
    rw [hreW]
    linarith

end Hilbert16.MixedLayers
