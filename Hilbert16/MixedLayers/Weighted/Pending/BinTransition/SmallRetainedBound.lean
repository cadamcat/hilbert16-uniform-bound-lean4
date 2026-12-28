import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Weight
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.Pending.SmallWeightRoomNorm
import Hilbert16.MixedLayers.Pending.TreeWeightScaleMixedTreeEventCountLeFastDegree
import Hilbert16.MixedLayers.Pending.TreeWeightScaleMixedTreeWeightScale
import Hilbert16.MixedLayers.RetainedMeromorphicDefs
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallActualDefs
import Hilbert16.MixedLayers.SmallActualSumDefs
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
import Hilbert16.MixedLayers.SmallNormalDefs
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.SmallResidueDefs
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.SmallPresentation
/-!
# A bound of the retained cutoff sum near separated ratios
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/- Proof sketch. This is the pointwise content of the private chain in
`Hilbert16/MixedLayers/Weighted/Pending/SmallValueAnalytic.lean` behind `smallValue_retainedSum_analyticAt` (lines
558–741 `smallValue_false_local_room` and 891–1482: `smallValue_low_pole_denominator_bound`,
`smallValue_admissible_low_margin`, `smallValue_slope_product_bound`, `smallValue_tree_weight_scale`,
`smallValue_actual_term_norm_bound`, `smallValue_regularized_bound_of_low_margin`); copy what is needed as private
lemmas here. With `h := smallInverseRatio g E q.1` and `Dv := fastSlotAt g q.1.1 .shift trivial`: the room gives
`h ≠ 0`, the retained sector `‖h‖ < mixedRetainedRadius S`, `-‖h‖/2 < Re h`, the budget `4 (M + σ) ‖h‖ < q` (so every
retained slope `B = mixedSmallSlopeIndex S ν i`, `i ≤ M`, has `‖B h‖ ≤ 1/4`, i.e. `MixedRetainedSector S B h`), and the
lattice admissibility of `C = h⁻¹`, which gives a positive low margin `δ` (`MixedRetainedLowMargin`, uniform in the
tree and in `i ≤ M`). `‖Dv‖ < 2 κ.slot ≤ 1/8` and the coefficient point lies in the damping room. Then each summand with
`i.1 ≤ M` is bounded by `max 1 (R/P) * mixedSmallActualMajorant G ν i` (`I.meromorphic.component` with
`I.components.retained`, the tree weight scaled down by the coefficient room, `smallValue_actual_term_norm_bound`), and
the majorant is summable (`I.actual.majorant_summable ν`); conclude with `Summable.of_norm_bounded`. -/
private theorem smallSumBound_ratioValue_eq_inverse {A : PrimitiveFlagMap (.mixed S C) D}
    {E : FlagChartExtension D} (g : MixedUnbalancedGeometry A 0)
    {y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n}
    (hnum : g.ratioUnit E y.2 *
      (1 + ∑ t, (fastPoleRatio g E).numerator t y.2 * y.1 t) ≠ 0)
    (hinv : y.1 (fastPoleRatio g E).inverseSlot ≠ 0)
    (hden : 1 + ∑ t, (fastPoleRatio g E).denominator t y.2 * y.1 t ≠ 0) :
    (fastPoleRatio g E).value y = (smallInverseRatio g E y)⁻¹ := by
  let A₀ : ℂ := g.ratioUnit E y.2 *
    (1 + ∑ t, (fastPoleRatio g E).numerator t y.2 * y.1 t)
  let B₀ : ℂ := y.1 (fastPoleRatio g E).inverseSlot *
    (1 + ∑ t, (fastPoleRatio g E).denominator t y.2 * y.1 t)
  have hA₀ : A₀ ≠ 0 := hnum
  have hB₀ : B₀ ≠ 0 := mul_ne_zero hinv hden
  have hvalue : (fastPoleRatio g E).value y = A₀ / B₀ := by
    simp [RationalPoleRatio.value, fastPoleRatio, A₀, B₀]
  have hsmall : smallInverseRatio g E y = B₀ / A₀ := by
    simp [smallInverseRatio, smallTheta, fastPoleRatio, A₀, B₀]
  rw [hvalue, hsmall]
  field_simp [hA₀, hB₀]

private theorem smallSumBound_low_pole_denominator_bound {a b D δ d : ℝ} {h C : ℂ} {z : ℤ}
    (hD : 0 < D) (hd : 0 < d) (hh : h ≠ 0) (hC : C = h⁻¹)
    (ha : |a| = d / D) (hb : b = -a * ((z : ℝ) / d))
    (hsep : δ ≤ ‖(d : ℂ) * C - (z : ℂ)‖) :
    δ * ‖h‖ / D ≤ ‖(a : ℂ) + (b : ℂ) * h‖ := by
  have hdC : ‖(d : ℂ)‖ = d := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
  have hCdist : ‖C - (z : ℂ) / (d : ℂ)‖ =
      ‖(d : ℂ) * C - (z : ℂ)‖ / d := by
    have heq : C - (z : ℂ) / (d : ℂ) =
        ((d : ℂ) * C - (z : ℂ)) / (d : ℂ) := by
      field_simp [Complex.ofReal_ne_zero.mpr hd.ne']
    rw [heq, norm_div, hdC]
  have hCdist' : δ / d ≤ ‖C - (z : ℂ) / (d : ℂ)‖ := by
    rw [hCdist]
    exact div_le_div_of_nonneg_right hsep hd.le
  have hbC : (b : ℂ) = -(a : ℂ) * ((z : ℂ) / (d : ℂ)) := by
    exact_mod_cast hb
  have hfactor : (a : ℂ) + (b : ℂ) * h =
      (a : ℂ) * h * (C - (z : ℂ) / (d : ℂ)) := by
    rw [hbC, hC]
    field_simp [hh, Complex.ofReal_ne_zero.mpr hd.ne']
    ring
  have hnorm : ‖(a : ℂ) + (b : ℂ) * h‖ = |a| * ‖h‖ *
      ‖C - (z : ℂ) / (d : ℂ)‖ := by
    rw [hfactor, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hscale : 0 ≤ (d / D) * ‖h‖ := mul_nonneg (div_nonneg hd.le hD.le) (norm_nonneg _)
  calc
    δ * ‖h‖ / D = (d / D) * ‖h‖ * (δ / d) := by field_simp [ne_of_gt hD, ne_of_gt hd]
    _ ≤ (d / D) * ‖h‖ * ‖C - (z : ℂ) / (d : ℂ)‖ :=
      mul_le_mul_of_nonneg_left hCdist' hscale
    _ = ‖(a : ℂ) + (b : ℂ) * h‖ := by rw [hnorm, ha]

private theorem smallSumBound_admissible_low_margin {G : MixedTreeCoefficients S}
    (I : MixedSmallInputs G) {ν : ℝ} (hν : 0 ≤ ν) (T : OrderedMixedTree S) (m : ℕ)
    (hgroup : (mixedSlopeGroup T.cost 0 ν (mixedSmallSlopeIndex S ν m)).Nonempty)
    (h : ℂ) (hh : h ≠ 0) (poleδ : ℝ) (hpoleδ : 0 < poleδ)
    (hpole : (smallPoleLattices S ν).Separated h⁻¹ poleδ) :
    MixedRetainedLowMargin T ν (mixedSmallSlopeIndex S ν m) h
      (poleδ * ‖h‖ / (mixedRateDenominator S : ℝ)) := by
  have hDpos : 0 < (mixedRateDenominator S : ℝ) := by exact_mod_cast I.costs.denominator_positive
  obtain ⟨j₀, hj₀mem⟩ := hgroup
  have hj₀data := Finset.mem_filter.mp hj₀mem
  have hj₀cost : mixedMainCost T.cost 0 j₀ = ν := by
    simpa [mixedCollisionCluster] using hj₀data.1
  let B := mixedSmallSlopeIndex S ν m
  let nB : ℤ := (m : ℤ) - (mixedSmallSlopeShift S ν : ℤ)
  have hBq : B = (nB : ℚ) / (mixedRateDenominator S : ℚ) := by
    dsimp [B, nB, mixedSmallSlopeIndex]
  obtain ⟨u, hu⟩ := (I.costs.lattice T j₀).1
  have hνcast : ν = ((T.cost j₀).1 : ℝ) := by
    simpa [mixedMainCost] using hj₀cost.symm
  let N := mixedRetainedLatticeBound S ν
  have hNpos : 0 < N := by dsimp [N, mixedRetainedLatticeBound]; omega
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hNpos
  intro j hj hweak
  have hjne : mixedMainCost T.cost 0 j ≠ ν := by
    intro heq
    apply hj
    simpa [mixedCollisionCluster, heq]
  obtain ⟨v, hv⟩ := (I.costs.lattice T j).1
  obtain ⟨w, hw⟩ := (I.costs.lattice T j).2
  let n : ℤ := v - u
  let r : ℤ := w - nB
  let aQ : ℚ := (T.cost j).1 - (T.cost j₀).1
  let bQ : ℚ := (T.cost j).2 - B
  have haQ : aQ = (n : ℚ) / (mixedRateDenominator S : ℚ) := by
    dsimp [aQ, n]
    rw [hv, hu]
    field_simp [show (mixedRateDenominator S : ℚ) ≠ 0 by exact_mod_cast I.costs.denominator_positive.ne']
    push_cast
    ring
  have hbQ : bQ = (r : ℚ) / (mixedRateDenominator S : ℚ) := by
    dsimp [bQ, r]
    rw [hw, hBq]
    field_simp [show (mixedRateDenominator S : ℚ) ≠ 0 by exact_mod_cast I.costs.denominator_positive.ne']
    push_cast
    ring
  have hmainJ : mixedMainCost T.cost 0 j = ((T.cost j).1 : ℝ) := by
    simp [mixedMainCost]
  have hmainJ₀ : mixedMainCost T.cost 0 j₀ = ((T.cost j₀).1 : ℝ) := by
    simp [mixedMainCost]
  have haR : mixedMainCost T.cost 0 j - ν = (aQ : ℝ) := by
    rw [hmainJ, hνcast]
    dsimp [aQ]
    push_cast
    ring_nf
  have hbR : ((T.cost j).2 : ℝ) - (B : ℝ) = (bQ : ℝ) := by
    dsimp [bQ]
    push_cast
    ring_nf
  have ha : mixedMainCost T.cost 0 j - ν = (n : ℝ) / (mixedRateDenominator S : ℝ) := by
    rw [haR]
    exact_mod_cast haQ
  have hb : ((T.cost j).2 : ℝ) - (B : ℝ) = (r : ℝ) / (mixedRateDenominator S : ℝ) := by
    rw [hbR]
    exact_mod_cast hbQ
  have hn : n ≠ 0 := by
    intro hn0
    have hzero : mixedMainCost T.cost 0 j - ν = 0 := by rw [ha, hn0]; simp
    exact hjne (sub_eq_zero.mp hzero)
  have hmainNonneg := I.costs.main_nonnegative T j
  have hweakAbs : |mixedMainCost T.cost 0 j - ν| ≤ ν + 1 := by
    rw [abs_le]
    constructor <;> nlinarith [hweak, hmainNonneg, hν]
  have hratioAbs : |(n : ℝ)| / (mixedRateDenominator S : ℝ) ≤ ν + 1 := by
    simpa [ha, abs_div, abs_of_pos hDpos] using hweakAbs
  let d := n.natAbs
  have hdInt : (d : ℤ) = |n| := by
    dsimp [d]
    exact Int.natCast_natAbs n
  have hdAbs : (d : ℝ) = |(n : ℝ)| := by exact_mod_cast hdInt
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hdR : 0 < (d : ℝ) := by
    rw [hdAbs]
    exact abs_pos.mpr hnR
  have hdNat : 0 < d := by exact_mod_cast hdR
  have hdBoundR : (d : ℝ) ≤ (mixedRateDenominator S : ℝ) * (ν + 1) := by
    rw [hdAbs]
    simpa [mul_comm] using (div_le_iff₀ hDpos).mp hratioAbs
  have hdBoundCeil : d ≤ ⌈(mixedRateDenominator S : ℝ) * (ν + 1)⌉₊ := by
    have hceil : (mixedRateDenominator S : ℝ) * (ν + 1) ≤
        (⌈(mixedRateDenominator S : ℝ) * (ν + 1)⌉₊ : ℝ) := Nat.le_ceil _
    exact_mod_cast hdBoundR.trans hceil
  have hdN : d ≤ N := by
    dsimp [N, mixedRetainedLatticeBound]
    omega
  let z : ℤ := -(n.sign * r)
  have hratioPole : -((r : ℝ) / (mixedRateDenominator S : ℝ)) /
      ((n : ℝ) / (mixedRateDenominator S : ℝ)) = (z : ℝ) / (d : ℝ) := by
    by_cases hnpos : 0 < n
    · have hsign : n.sign = 1 := Int.sign_eq_one_of_pos hnpos
      have hnposR : 0 < (n : ℝ) := by exact_mod_cast hnpos
      have hdval : (d : ℝ) = (n : ℝ) := by rw [hdAbs, abs_of_pos hnposR]
      simp [z, hsign, hdval]
      field_simp [ne_of_gt hDpos, hnR]
    · have hnneg : n < 0 := by omega
      have hsign : n.sign = -1 := Int.sign_eq_neg_one_of_neg hnneg
      have hnnegR : (n : ℝ) < 0 := by exact_mod_cast hnneg
      have hdval : (d : ℝ) = -(n : ℝ) := by rw [hdAbs, abs_of_neg hnnegR]
      simp [z, hsign, hdval]
      field_simp [ne_of_gt hDpos, hnR]
  have hratioLow : -(((T.cost j).2 : ℝ) - (B : ℝ)) /
      (mixedMainCost T.cost 0 j - ν) = (z : ℝ) / (d : ℝ) := by
    rw [ha, hb]
    exact hratioPole
  let aR := mixedMainCost T.cost 0 j - ν
  let bR := ((T.cost j).2 : ℝ) - (B : ℝ)
  have haAbs : |aR| = (d : ℝ) / (mixedRateDenominator S : ℝ) := by
    dsimp [aR]
    rw [ha, abs_div, abs_of_pos hDpos, hdAbs]
  have haNe : aR ≠ 0 := by
    intro hz
    have hn' : (n : ℝ) = 0 := by
      have hzero : (n : ℝ) / (mixedRateDenominator S : ℝ) = 0 := by
        rw [← ha]
        exact hz
      exact (div_eq_zero_iff.mp hzero).resolve_right (by positivity)
    exact hn (by exact_mod_cast hn')
  have hratioLow' : -bR / aR = (z : ℝ) / (d : ℝ) := by
    simpa [aR, bR] using hratioLow
  have hbPole : bR = -aR * ((z : ℝ) / (d : ℝ)) := by
    have h := hratioLow'
    field_simp [haNe, ne_of_gt hdR] at h
    have hbd : bR * (d : ℝ) = -aR * (z : ℝ) := by linarith
    calc
      bR = (bR * (d : ℝ)) / (d : ℝ) := by field_simp [ne_of_gt hdR]
      _ = (-aR * (z : ℝ)) / (d : ℝ) := by rw [hbd]
      _ = -aR * ((z : ℝ) / (d : ℝ)) := by ring
  have hCsep : poleδ ≤ ‖(d : ℂ) * h⁻¹ - (z : ℂ)‖ := by
    let i : Fin N := ⟨d - 1, by omega⟩
    have hs := hpole i z
    have hi : i.val = d - 1 := rfl
    have hmultiple : ((i.val : ℝ) + 1) = (d : ℝ) := by
      rw [hi]
      exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ d)
    simpa [smallPoleLattices, i, hmultiple] using hs
  have hbound := smallSumBound_low_pole_denominator_bound (a := aR) (b := bR)
    (D := (mixedRateDenominator S : ℝ)) (δ := poleδ) (d := (d : ℝ))
    (h := h) (C := h⁻¹) (z := z) hDpos hdR hh rfl haAbs hbPole hCsep
  simpa [MixedRetainedLowMargin, mixedRetainedDenominator, aR, bR] using hbound

private theorem smallSumBound_slope_product_bound {G : MixedTreeCoefficients S}
    (I : MixedSmallInputs G) (ν : ℝ) (M m : ℕ) (h : ℂ)
    (hm : m ≤ M)
    (hbudget : 4 * ((M : ℝ) + mixedSmallSlopeShift S ν) * ‖h‖ <
      (mixedRateDenominator S : ℝ)) :
    ‖(mixedSmallSlopeIndex S ν m : ℂ) * h‖ ≤ 1 / 4 := by
  have hD : 0 < (mixedRateDenominator S : ℝ) := by
    exact_mod_cast I.costs.denominator_positive
  have hnum : |(m : ℝ) - (mixedSmallSlopeShift S ν : ℝ)| ≤
      (m : ℝ) + mixedSmallSlopeShift S ν := by
    rw [abs_le]
    constructor <;> nlinarith
  have hB : (mixedSmallSlopeIndex S ν m : ℝ) =
      ((m : ℝ) - mixedSmallSlopeShift S ν) / (mixedRateDenominator S : ℝ) := by
    dsimp [mixedSmallSlopeIndex]
    push_cast
    ring
  have hmR : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hm
  have habs : |(mixedSmallSlopeIndex S ν m : ℝ)| ≤
      ((M : ℝ) + mixedSmallSlopeShift S ν) / (mixedRateDenominator S : ℝ) := by
    rw [hB, abs_div, abs_of_pos hD]
    exact div_le_div_of_nonneg_right (hnum.trans (by nlinarith)) hD.le
  have hscaled : ((M : ℝ) + mixedSmallSlopeShift S ν) /
      (mixedRateDenominator S : ℝ) * ‖h‖ < 1 / 4 := by
    calc
      ((M : ℝ) + mixedSmallSlopeShift S ν) / (mixedRateDenominator S : ℝ) * ‖h‖ =
          (((M : ℝ) + mixedSmallSlopeShift S ν) * ‖h‖) /
            (mixedRateDenominator S : ℝ) := by ring
      _ < 1 / 4 := (div_lt_iff₀ hD).2 (by nlinarith [hbudget])
  have hnormB : ‖(mixedSmallSlopeIndex S ν m : ℂ)‖ =
      |(mixedSmallSlopeIndex S ν m : ℝ)| := by norm_cast
  rw [norm_mul, hnormB]
  exact (mul_le_mul_of_nonneg_right habs (norm_nonneg h)).trans hscaled.le

private theorem smallSumBound_actual_term_norm_bound {G : MixedTreeCoefficients S}
    (I : MixedSmallInputs G) {ν δ : ℝ}
    (i : MixedSmallActualIndex S) (x : MixedCoefficientPoint S) (z f : ℂ)
    (hweight : ‖i.2.weight x‖ ≤ G.majorant i.2 /
      (64 * (1 + 4 / S.fastLower)) ^ i.2.eventCount)
    (hregularized : ‖f‖ ≤ (mixedSmallClusterBound S ν : ℝ) *
      (mixedRetainedComponentPrefactor S ν δ *
        (mixedSmallResidueBase S ^ (i.2.eventCount + 1) /
          (i.2.eventCount.factorial : ℝ))))
    (hslow : ‖z‖ ≤ 1 / 2) :
    ‖(i.2.weight x * f) * z ^ i.1‖ ≤
      max 1 (mixedRetainedComponentPrefactor S ν δ / mixedSmallComponentPrefactor S ν) *
        mixedSmallActualMajorant G ν i := by
  let r : ℝ := mixedSmallResidueBase S
  let k : ℝ := 1 + 4 / S.fastLower
  let a : ℝ := 64 * k
  let c : ℝ := mixedSmallClusterBound S ν
  let P : ℝ := mixedSmallComponentPrefactor S ν
  let R : ℝ := mixedRetainedComponentPrefactor S ν δ
  let F : ℝ := (i.2.eventCount.factorial : ℝ)
  let M : ℝ := G.majorant i.2
  let C : ℝ := max 1 (R / P)
  change ‖(i.2.weight x * f) * z ^ i.1‖ ≤ C * (c * P * r * (M / F) * (1 / 2 : ℝ) ^ i.1)
  have hk : 0 < k := by dsimp [k]; have := S.fastLower_positive; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hr : 0 ≤ r := by dsimp [r]; unfold mixedSmallResidueBase mixedSmallProductBase pairProductBase; positivity
  have hpaid : r ≤ a := by
    dsimp [a, r, k]
    calc
      mixedSmallResidueBase S ≤ 4 * (1 + 4 / S.fastLower) := I.coefficients.base_paid
      _ ≤ 64 * (1 + 4 / S.fastLower) := by
        have hk' : 0 ≤ 1 + 4 / S.fastLower := by positivity
        exact mul_le_mul_of_nonneg_right (by norm_num : (4:ℝ) ≤ 64) hk'
  have hq0 : 0 ≤ r / a := div_nonneg hr ha.le
  have hq1 : r / a ≤ 1 := (div_le_one ha).2 hpaid
  have hM : 0 ≤ M := by dsimp [M]; exact G.majorant_nonnegative _
  have hc : 0 ≤ c := by dsimp [c]; exact Nat.cast_nonneg _
  have hP : 0 < P := by dsimp [P]; exact I.coefficients.prefactor_positive ν
  have hR : 0 ≤ R := by dsimp [R]; unfold mixedRetainedComponentPrefactor mixedRetainedWeakPrefactor pairProductPrefactor; positivity
  have hF : 0 < F := by dsimp [F]; exact_mod_cast Nat.factorial_pos i.2.eventCount
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hRle : R ≤ C * P := by
    dsimp [C]
    have hdiv : R / P ≤ max 1 (R / P) := le_max_right _ _
    calc
      R = (R / P) * P := by field_simp [ne_of_gt hP]
      _ ≤ max 1 (R / P) * P := mul_le_mul_of_nonneg_right hdiv hP.le
  have hweight' : ‖i.2.weight x‖ ≤ M / a ^ i.2.eventCount := by
    simpa [M, a, k] using hweight
  have hreg' : ‖f‖ ≤ c * (R * (r ^ (i.2.eventCount + 1) / F)) := by
    simpa [c, R, r, F, mul_assoc] using hregularized
  have hregnonneg : 0 ≤ c * (R * (r ^ (i.2.eventCount + 1) / F)) := by positivity
  have hratioPow : (r / a) ^ i.2.eventCount ≤ 1 := pow_le_one₀ hq0 hq1
  have hfactorEq : M / a ^ i.2.eventCount *
      (c * (R * (r ^ (i.2.eventCount + 1) / F))) =
      (c * R * (r * (M / F))) * (r / a) ^ i.2.eventCount := by
    rw [div_pow, pow_succ]
    field_simp [ne_of_gt ha, ne_of_gt hF]
    <;> ring
  have hfactor : M / a ^ i.2.eventCount *
      (c * (R * (r ^ (i.2.eventCount + 1) / F))) ≤
      C * (c * P * r * (M / F)) := by
    rw [hfactorEq]
    have hbase : c * R * (r * (M / F)) ≤ c * (C * P) * (r * (M / F)) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hRle hc) (mul_nonneg hr (div_nonneg hM hF.le))
    have hpaidR : c * (C * P) * (r * (M / F)) ≤
        C * (c * P * r * (M / F)) := by
      have : c * (C * P) * (r * (M / F)) = C * (c * P * r * (M / F)) := by ring
      exact this.le
    calc
      (c * R * (r * (M / F))) * (r / a) ^ i.2.eventCount ≤
          (c * R * (r * (M / F))) * 1 :=
        mul_le_mul_of_nonneg_left hratioPow
          (mul_nonneg (mul_nonneg hc hR) (mul_nonneg hr (div_nonneg hM hF.le)))
      _ = c * R * (r * (M / F)) := by rw [mul_one]
      _ ≤ c * (C * P) * (r * (M / F)) := hbase
      _ ≤ C * (c * P * r * (M / F)) := hpaidR
  have hslowpow : ‖z‖ ^ i.1 ≤ (1 / 2 : ℝ) ^ i.1 :=
    pow_le_pow_left₀ (norm_nonneg _) hslow _
  have hscaleNonneg : 0 ≤ M / a ^ i.2.eventCount *
      (c * (R * (r ^ (i.2.eventCount + 1) / F))) := by
    exact mul_nonneg (div_nonneg hM (pow_nonneg ha.le _)) hregnonneg
  have hmajNonneg : 0 ≤ mixedSmallActualMajorant G ν i := by
    exact I.actual.majorant_nonnegative ν i
  calc
    ‖(i.2.weight x * f) * z ^ i.1‖ =
        (‖i.2.weight x‖ * ‖f‖) * ‖z‖ ^ i.1 := by rw [norm_mul, norm_mul, norm_pow]
    _ ≤ (M / a ^ i.2.eventCount *
        (c * (R * (r ^ (i.2.eventCount + 1) / F)))) * ‖z‖ ^ i.1 := by
      apply mul_le_mul_of_nonneg_right
      · exact mul_le_mul hweight' hreg' (norm_nonneg _) (div_nonneg hM (pow_nonneg ha.le _))
      · exact pow_nonneg (norm_nonneg _) _
    _ ≤ (M / a ^ i.2.eventCount *
        (c * (R * (r ^ (i.2.eventCount + 1) / F)))) * (1 / 2 : ℝ) ^ i.1 :=
      mul_le_mul_of_nonneg_left hslowpow hscaleNonneg
    _ ≤ (C * (c * P * r * (M / F))) * (1 / 2 : ℝ) ^ i.1 :=
      mul_le_mul_of_nonneg_right hfactor (pow_nonneg (by norm_num) _)
    _ = C * mixedSmallActualMajorant G ν i := by
      simp [C, c, P, r, F, M, mixedSmallActualMajorant, mixedSmallActualScale, mul_assoc, mul_left_comm, mul_comm]

private theorem smallSumBound_regularized_bound_of_low_margin {G : MixedTreeCoefficients S}
    (I : MixedSmallInputs G) {ν : ℝ} (hν : 0 ≤ ν) (T : OrderedMixedTree S) (B : ℚ)
    (h : ℂ) (δ : ℝ) (hδ : 0 < δ) (hsector : MixedRetainedSector S B h)
    (hmargin : MixedRetainedLowMargin T ν B h δ)
    (hgroup : (mixedSlopeGroup T.cost 0 ν B).Nonempty) (l : ℕ) :
    ‖mixedSmallRegularized S ν T B l h‖ ≤
      (mixedSmallClusterBound S ν : ℝ) * mixedRetainedComponentPrefactor S ν δ *
        (mixedSmallResidueBase S ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)) := by
  have hrad : mixedRetainedRadius S ≤ 1 := by
    have hneg : 0 ≤ mixedNegativeSlopeConstant S := by
      unfold mixedNegativeSlopeConstant
      positivity
    unfold mixedRetainedRadius
    apply (div_le_iff₀ (by positivity : 0 < 4 * (1 + mixedNegativeSlopeConstant S))).2
    nlinarith
  have hhnorm : ‖h‖ ≤ 1 := hsector.2.1.trans hrad
  have hfactorNonneg :
      0 ≤ mixedRetainedComponentPrefactor S ν δ *
        (mixedSmallResidueBase S ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)) := by
    unfold mixedRetainedComponentPrefactor mixedRetainedWeakPrefactor pairProductPrefactor
      mixedSmallResidueBase mixedSmallProductBase pairProductBase
    positivity
  have hterm : ∀ k ∈ Finset.range ((mixedSlopeGroup T.cost 0 ν B).card - l),
      ‖h ^ (mixedSmallInverseShift S ν -
        ((mixedCollisionCluster T.cost 0 ν \ mixedSlopeGroup T.cost 0 ν B).card + k)) *
        mixedSmallResidueComponent T.cost 0 ν B l k h‖ ≤
        mixedRetainedComponentPrefactor S ν δ *
          (mixedSmallResidueBase S ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)) := by
    intro k hk
    have hk' : k < (mixedSlopeGroup T.cost 0 ν B).card - l := Finset.mem_range.mp hk
    have hcomponent := I.meromorphic.component ν hν T B h δ hδ hsector hmargin hgroup l k hk'
    have hpownonneg : 0 ≤
        mixedSmallInverseShift S ν -
          ((mixedCollisionCluster T.cost 0 ν \ mixedSlopeGroup T.cost 0 ν B).card + k) :=
      Nat.cast_nonneg _
    have hpow : ‖h‖ ^
        (mixedSmallInverseShift S ν -
          ((mixedCollisionCluster T.cost 0 ν \ mixedSlopeGroup T.cost 0 ν B).card + k)) ≤ 1 := by
      exact pow_le_one₀ (norm_nonneg h) hhnorm
    calc
      ‖h ^ (mixedSmallInverseShift S ν -
          ((mixedCollisionCluster T.cost 0 ν \ mixedSlopeGroup T.cost 0 ν B).card + k)) *
          mixedSmallResidueComponent T.cost 0 ν B l k h‖ =
        ‖h‖ ^ (mixedSmallInverseShift S ν -
          ((mixedCollisionCluster T.cost 0 ν \ mixedSlopeGroup T.cost 0 ν B).card + k)) *
          ‖mixedSmallResidueComponent T.cost 0 ν B l k h‖ := by simp [norm_mul, norm_pow]
      _ ≤ 1 * (mixedRetainedComponentPrefactor S ν δ *
          (mixedSmallResidueBase S ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ))) :=
        mul_le_mul hpow hcomponent (norm_nonneg _) (by positivity)
      _ = mixedRetainedComponentPrefactor S ν δ *
          (mixedSmallResidueBase S ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)) := by ring
  have hsum := norm_sum_le
      (Finset.range ((mixedSlopeGroup T.cost 0 ν B).card - l))
      (fun k => h ^ (mixedSmallInverseShift S ν -
        ((mixedCollisionCluster T.cost 0 ν \ mixedSlopeGroup T.cost 0 ν B).card + k)) *
        mixedSmallResidueComponent T.cost 0 ν B l k h)
  have hcard : (mixedSlopeGroup T.cost 0 ν B).card ≤ mixedSmallClusterBound S ν := by
    have hsub : mixedSlopeGroup T.cost 0 ν B ⊆ mixedCollisionCluster T.cost 0 ν := by
      intro j hj
      exact (Finset.mem_filter.mp hj).1
    exact (Finset.card_le_card hsub).trans (I.components.orders.cluster_card ν hν T)
  have hrange : ((Finset.range ((mixedSlopeGroup T.cost 0 ν B).card - l)).card : ℝ) ≤
      (mixedSmallClusterBound S ν : ℝ) := by
    have hNat : (Finset.range ((mixedSlopeGroup T.cost 0 ν B).card - l)).card ≤
        (mixedSmallClusterBound S ν) := by simp; omega
    exact_mod_cast hNat
  have hconst : 0 ≤
      mixedRetainedComponentPrefactor S ν δ *
        (mixedSmallResidueBase S ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)) := hfactorNonneg
  unfold mixedSmallRegularized
  calc
    ‖∑ k ∈ Finset.range ((mixedSlopeGroup T.cost 0 ν B).card - l),
        h ^ (mixedSmallInverseShift S ν -
          ((mixedCollisionCluster T.cost 0 ν \ mixedSlopeGroup T.cost 0 ν B).card + k)) *
          mixedSmallResidueComponent T.cost 0 ν B l k h‖ ≤
      ∑ k ∈ Finset.range ((mixedSlopeGroup T.cost 0 ν B).card - l),
        ‖h ^ (mixedSmallInverseShift S ν -
          ((mixedCollisionCluster T.cost 0 ν \ mixedSlopeGroup T.cost 0 ν B).card + k)) *
          mixedSmallResidueComponent T.cost 0 ν B l k h‖ := hsum
    _ ≤ ∑ _k ∈ Finset.range ((mixedSlopeGroup T.cost 0 ν B).card - l),
        mixedRetainedComponentPrefactor S ν δ *
          (mixedSmallResidueBase S ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)) := by
      apply Finset.sum_le_sum
      intro k hk
      exact hterm k hk
    _ = ((Finset.range ((mixedSlopeGroup T.cost 0 ν B).card - l)).card : ℝ) *
        (mixedRetainedComponentPrefactor S ν δ *
          (mixedSmallResidueBase S ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ))) := by simp
    _ ≤ (mixedSmallClusterBound S ν : ℝ) *
        (mixedRetainedComponentPrefactor S ν δ *
          (mixedSmallResidueBase S ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ))) :=
      mul_le_mul_of_nonneg_right hrange hconst
    _ = (mixedSmallClusterBound S ν : ℝ) * mixedRetainedComponentPrefactor S ν δ *
        (mixedSmallResidueBase S ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)) := by ring

/-- On the stage-`false` joint wide room, at a point whose retained ratio is `poleδ`-separated from the pole lattices,
the retained cutoff sum of every clock power is at most `Cret` times the summed actual majorant, where `Cret` is the
retained component prefactor at the low margin `poleδ ‖h‖ / D` over the component prefactor, and at least `1`.
Source: `08-mixed.tex:546–570,691–705`. -/
theorem smallBin_retainedSum_norm_le {A : PrimitiveFlagMap (.mixed S C) D} {E : FlagChartExtension D}
    (G : MixedTreeCoefficients S) (g : MixedUnbalancedGeometry A 0) (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G) (Y : MixedChartData A E) (ν : ℝ) (p : ℤ) (l : ℕ)
    {q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S}
    (hν : 0 ≤ ν) (hq : q ∈ smallJointWideRoom G g Y κ.cutoff κ.slot ν false p)
    (poleδ : ℝ) (hpoleδ : 0 < poleδ)
    (hpole : (smallPoleLattices S ν).Separated ((fastPoleRatio g E).value q.1) poleδ) :
    ‖smallRetainedSum S ν l (fastCutoff κ.cutoff p)
        (smallInverseRatio g E q.1, (fastSlotAt g q.1.1 .shift trivial, q.2))‖ ≤
      max 1 (mixedRetainedComponentPrefactor S ν
          (poleδ * ‖smallInverseRatio g E q.1‖ / (mixedRateDenominator S : ℝ)) /
        mixedSmallComponentPrefactor S ν) *
        ∑' i : MixedSmallActualIndex S, mixedSmallActualMajorant G ν i := by
  rcases hq with ⟨_hordinary, hcoeff, hslots, hnum, hden, hstage, _hfloor⟩
  rcases hstage rfl with ⟨hinvSlot, hHnorm, hHsector, hbudget, -⟩
  have hQeq : (fastPoleRatio g E).value q.1 = (smallInverseRatio g E q.1)⁻¹ :=
    smallSumBound_ratioValue_eq_inverse g hnum hinvSlot hden
  have hQne : (fastPoleRatio g E).value q.1 ≠ 0 := by
    change _ / _ ≠ 0
    exact div_ne_zero hnum (mul_ne_zero hinvSlot hden)
  have hHne : smallInverseRatio g E q.1 ≠ 0 := by
    intro hzero
    apply hQne
    rw [hQeq, hzero]
    exact inv_zero
  have hHpos : 0 < ‖smallInverseRatio g E q.1‖ := norm_pos_iff.mpr hHne
  have hDpos : 0 < (mixedRateDenominator S : ℝ) := by
    exact_mod_cast I.costs.denominator_positive
  have hsep : (smallPoleLattices S ν).Separated (smallInverseRatio g E q.1)⁻¹ poleδ := by
    rw [← hQeq]
    exact hpole
  let δ : ℝ := poleδ * ‖smallInverseRatio g E q.1‖ / (mixedRateDenominator S : ℝ)
  have hδ : 0 < δ := div_pos (mul_pos hpoleδ hHpos) hDpos
  let Cret : ℝ := max 1 (mixedRetainedComponentPrefactor S ν δ / mixedSmallComponentPrefactor S ν)
  have hCret : 0 ≤ Cret := le_trans zero_le_one (le_max_left _ _)
  have hslotRadius : 2 * κ.slot ≤ 1 / 8 := by nlinarith [κ.slot_le]
  have hslowNorm : ‖fastSlotAt g q.1.1 .shift trivial‖ ≤ 1 / 2 := by
    have hshiftSlot := hslots (fastSlotEquiv g ⟨.shift, trivial⟩)
    calc
      ‖fastSlotAt g q.1.1 .shift trivial‖ ≤ 1 / 8 :=
        le_of_lt (lt_of_lt_of_le hshiftSlot hslotRadius)
      _ ≤ 1 / 2 := by norm_num
  have hweightRoom := mixedTree_weight_small_room_bound G
    (64 * mixedContourBase (mixedRoomData S)) I.normal.factor_large
    mixedTree_weight_scale mixedTree_eventCount_le_fastDegree
  have htermBound : ∀ i : MixedSmallActualIndex S,
      ‖(if i.1 ≤ fastCutoff κ.cutoff p then
        mixedSmallActualTerm S ν l i
          (smallInverseRatio g E q.1, (fastSlotAt g q.1.1 .shift trivial, q.2))
      else 0)‖ ≤ Cret * mixedSmallActualMajorant G ν i := by
    intro i
    by_cases hi : i.1 ≤ fastCutoff κ.cutoff p
    · rcases i with ⟨m, T⟩
      rw [if_pos hi]
      by_cases hcharge : ν ∈ mixedMainCharges T.cost 0
      · let B := mixedSmallSlopeIndex S ν m
        by_cases hgroup : (mixedSlopeGroup T.cost 0 ν B).Nonempty
        · have hsector : MixedRetainedSector S B (smallInverseRatio g E q.1) := by
            refine ⟨hHne, le_of_lt hHnorm, le_of_lt hHsector, ?_⟩
            exact smallSumBound_slope_product_bound I ν (fastCutoff κ.cutoff p) m
              (smallInverseRatio g E q.1) hi hbudget
          have hlow : MixedRetainedLowMargin T ν B (smallInverseRatio g E q.1) δ :=
            smallSumBound_admissible_low_margin I hν T m hgroup
              (smallInverseRatio g E q.1) hHne poleδ hpoleδ hsep
          have hregularized := smallSumBound_regularized_bound_of_low_margin I hν T B
            (smallInverseRatio g E q.1) δ hδ hsector hlow hgroup l
          have hregularized' : ‖mixedSmallRegularized S ν T B l (smallInverseRatio g E q.1)‖ ≤
              (mixedSmallClusterBound S ν : ℝ) *
                (mixedRetainedComponentPrefactor S ν δ *
                  (mixedSmallResidueBase S ^ (T.eventCount + 1) /
                    (T.eventCount.factorial : ℝ))) := by
            simpa [mul_assoc] using hregularized
          have hweight : ‖T.weight q.2‖ ≤ G.majorant T /
              (64 * (1 + 4 / S.fastLower)) ^ T.eventCount := by
            have hweightActual := hweightRoom T q.2 hcoeff
            let k : ℝ := 1 + 4 / S.fastLower
            have hk : 0 < k := by dsimp [k]; have := S.fastLower_positive; positivity
            have hscale : 64 ≤ 64 * mixedContourBase (mixedRoomData S) := by
              exact I.normal.factor_large
            have hden' : 64 * k ≤ (64 * mixedContourBase (mixedRoomData S)) * k :=
              mul_le_mul_of_nonneg_right hscale hk.le
            have hpow : (64 * k) ^ T.eventCount ≤
                ((64 * mixedContourBase (mixedRoomData S)) * k) ^ T.eventCount :=
              pow_le_pow_left₀ (by positivity) hden' _
            have hbound := div_le_div_of_nonneg_left (G.majorant_nonnegative T)
              (pow_pos (mul_pos (by norm_num) hk) _) hpow
            change ‖T.weight q.2‖ ≤ G.majorant T /
              (64 * mixedContourBase (mixedRoomData S) * (1 + 4 / S.fastLower)) ^ T.eventCount
              at hweightActual
            dsimp [k] at hpow hbound ⊢
            exact hweightActual.trans hbound
          have hactual := smallSumBound_actual_term_norm_bound (ν := ν) (δ := δ) I
            (i := (m, T)) (x := q.2) (z := fastSlotAt g q.1.1 .shift trivial)
            (f := mixedSmallRegularized S ν T B l (smallInverseRatio g E q.1))
            hweight hregularized' hslowNorm
          have hactualBound : ‖mixedSmallActualTerm S ν l (m, T)
              (smallInverseRatio g E q.1, (fastSlotAt g q.1.1 .shift trivial, q.2))‖ ≤
              Cret * mixedSmallActualMajorant G ν (m, T) := by
            simpa [mixedSmallActualTerm, hcharge, B, Cret] using hactual
          exact hactualBound
        · have hgroupEmpty : mixedSlopeGroup T.cost 0 ν B = ∅ :=
            Finset.not_nonempty_iff_eq_empty.mp hgroup
          have hzero : mixedSmallRegularized S ν T B l (smallInverseRatio g E q.1) = 0 := by
            simp [mixedSmallRegularized, hgroupEmpty]
          have hactualZero : mixedSmallActualTerm S ν l (m, T)
              (smallInverseRatio g E q.1, (fastSlotAt g q.1.1 .shift trivial, q.2)) = 0 := by
            simp [mixedSmallActualTerm, hcharge, B, hzero]
          rw [hactualZero, norm_zero]
          exact mul_nonneg hCret (I.actual.majorant_nonnegative ν (m, T))
      · have hactualZero : mixedSmallActualTerm S ν l (m, T)
            (smallInverseRatio g E q.1, (fastSlotAt g q.1.1 .shift trivial, q.2)) = 0 := by
          simp [mixedSmallActualTerm, hcharge]
        rw [hactualZero, norm_zero]
        exact mul_nonneg hCret (I.actual.majorant_nonnegative ν (m, T))
    · rw [if_neg hi, norm_zero]
      exact mul_nonneg hCret (I.actual.majorant_nonnegative ν i)
  have hmajorantHasSum : HasSum (fun i : MixedSmallActualIndex S =>
      Cret * mixedSmallActualMajorant G ν i) (Cret * ∑' i, mixedSmallActualMajorant G ν i) :=
    ((I.actual.majorant_summable ν).mul_left Cret).hasSum.congr_fun (fun _ => rfl) |>.trans_eq
      (by rw [tsum_mul_left])
  unfold smallRetainedSum
  exact tsum_of_norm_bounded hmajorantHasSum htermBound


end Hilbert16.MixedLayers
