import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.InputCount
import Hilbert16.Blueprint.Elimination.MixedTrees.Mass
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedEventCoefficient
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Weight
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.GeometricGevrey
import Hilbert16.MixedLayers.GeometricGevreyDefs
import Hilbert16.MixedLayers.Pending.SmallWeightRoomNorm
import Hilbert16.MixedLayers.RetainedMeromorphicDefs
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallActualDefs
import Hilbert16.MixedLayers.SmallActualSumDefs
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
import Hilbert16.MixedLayers.SmallNormalDefs
import Hilbert16.MixedLayers.SmallOptimalReplacement
import Hilbert16.MixedLayers.SmallPreChartBase
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.SmallResidueDefs
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastJetCauchy
import Hilbert16.MixedLayers.Weighted.Pending.FastJetParamAnalytic
import Hilbert16.MixedLayers.Weighted.Pending.FastTrueAnalyticWide
import Hilbert16.MixedLayers.Weighted.Pending.SmallExtractSmall
import Hilbert16.MixedLayers.Weighted.Pending.SmallPoleInverseFirst
import Hilbert16.MixedLayers.Weighted.Pending.SmallPrefixBall
import Hilbert16.MixedLayers.Weighted.Pending.SmallRoomOpen
import Hilbert16.MixedLayers.Weighted.Pending.SmallRoomSubWide
import Hilbert16.MixedLayers.Weighted.Pending.SmallStageClose.Basic
import Hilbert16.MixedLayers.Weighted.Pending.SmallStageClose.FalseBaseBound
import Hilbert16.MixedLayers.Weighted.Pending.SmallStageClose.InverseUnitMotion
import Hilbert16.MixedLayers.Weighted.Pending.SmallStageClose.LateMotion
import Hilbert16.MixedLayers.Weighted.Pending.SmallStageClose.PrefactorBound
import Hilbert16.MixedLayers.Weighted.Pending.SmallStageClose.ShiftedMotion
import Hilbert16.MixedLayers.Weighted.Pending.SmallStageClose.SlotShift
import Hilbert16.MixedLayers.Weighted.Pending.SmallTaylorOff
import Hilbert16.MixedLayers.Weighted.Pending.SmallValueAnalytic
import Hilbert16.MixedLayers.Weighted.Pending.SmallWideRoomOpen
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
import Hilbert16.OneRateLayers.Pending.ExtractSum
import Hilbert16.OneRateLayers.Pending.MatchesFinite
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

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

private theorem smallValue_fastMonomial_scale {S : MixedSpec} (z : ℂ)
    (xL : ComplexSpace S.left.count) (xR : ComplexSpace S.right.count)
    (μ : MixedFastIndex S) :
    fastMonomial (Fin.append (z • xL) (z • xR)) μ =
      z ^ additiveFastDegree μ * fastMonomial (Fin.append xL xR) μ := by
  simp only [fastMonomial, Fin.prod_univ_add, Fin.append_left, Fin.append_right,
    Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
  simp only [additiveFastDegree, Fin.sum_univ_add]
  ring

private theorem smallValue_tree_eventCount_le_fastDegree {S : MixedSpec}
    (T : OrderedMixedTree S) : T.eventCount ≤ ∑ p, additiveFastDegree (T.index p) := by
  have hdegree : ∀ p : Fin T.eventCount, 1 ≤ additiveFastDegree (T.index p) := by
    intro p
    rcases T.fast_event p with ⟨j, hj, hpos⟩ | ⟨j, hj, hpos⟩
    · have hsingle : T.index p (Fin.castAdd S.right.count j) ≤
          additiveFastDegree (T.index p) := by
        unfold additiveFastDegree
        exact Finset.single_le_sum (f := T.index p) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ _)
      exact (Nat.succ_le_iff.mpr hpos).trans hsingle
    · have hsingle : T.index p (Fin.natAdd S.left.count j) ≤
          additiveFastDegree (T.index p) := by
        unfold additiveFastDegree
        exact Finset.single_le_sum (f := T.index p) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ _)
      exact (Nat.succ_le_iff.mpr hpos).trans hsingle
  calc
    T.eventCount = ∑ _p : Fin T.eventCount, 1 := by simp
    _ ≤ ∑ p, additiveFastDegree (T.index p) :=
      Finset.sum_le_sum fun p _ => hdegree p

private theorem smallValue_tree_weight_scale {S : MixedSpec} (T : OrderedMixedTree S)
    (z : ℂ) (x : MixedCoefficientPoint S) :
    T.weight (z • x.1, z • x.2.1, x.2.2.1, x.2.2.2) =
      z ^ (∑ p, additiveFastDegree (T.index p)) * T.weight x := by
  let xs : MixedCoefficientPoint S := (z • x.1, z • x.2.1, x.2.2.1, x.2.2.2)
  have hcoeff (p : Fin T.eventCount) :
      mixedEventCoefficient S (T.index p) (T.children p).length xs =
        mixedEventCoefficient S (T.index p) (T.children p).length x := by
    rfl
  have hmonomial (p : Fin T.eventCount) :
      fastMonomial (Fin.append (xs.1) (xs.2.1)) (T.index p) =
        z ^ additiveFastDegree (T.index p) *
          fastMonomial (Fin.append x.1 x.2.1) (T.index p) := by
    simpa [xs] using smallValue_fastMonomial_scale z x.1 x.2.1 (T.index p)
  let coeff : Fin T.eventCount → ℂ := fun p =>
    mixedEventCoefficient S (T.index p) (T.children p).length x
  let mono : Fin T.eventCount → ℂ := fun p =>
    fastMonomial (Fin.append x.1 x.2.1) (T.index p)
  let degree : Fin T.eventCount → ℕ := fun p => additiveFastDegree (T.index p)
  have hprod : ∏ p, coeff p * (z ^ degree p * mono p) =
      (∏ p, z ^ degree p) * (∏ p, coeff p * mono p) := by
    calc
      ∏ p, coeff p * (z ^ degree p * mono p) =
          (∏ p, coeff p) * ∏ p, z ^ degree p * mono p := Finset.prod_mul_distrib
      _ = (∏ p, coeff p) * ((∏ p, z ^ degree p) * ∏ p, mono p) := by
        rw [Finset.prod_mul_distrib]
      _ = (∏ p, z ^ degree p) * ((∏ p, coeff p) * ∏ p, mono p) := by ring
      _ = (∏ p, z ^ degree p) * ∏ p, coeff p * mono p := by
        rw [Finset.prod_mul_distrib]
  have hpow : (∏ p, z ^ degree p) = z ^ (∑ p, degree p) := by
    rw [Finset.prod_pow_eq_pow_sum]
  change x.2.2.1 ^ T.inputCount *
      (∏ p, mixedEventCoefficient S (T.index p) (T.children p).length xs *
        fastMonomial (Fin.append xs.1 xs.2.1) (T.index p)) =
    z ^ (∑ p, additiveFastDegree (T.index p)) *
      (x.2.2.1 ^ T.inputCount *
        (∏ p, mixedEventCoefficient S (T.index p) (T.children p).length x *
          fastMonomial (Fin.append x.1 x.2.1) (T.index p)) )
  simp_rw [hcoeff, hmonomial]
  rw [hprod, hpow]
  ring

/-- On the stage-`false` joint wide room the retained cutoff sum of every clock power is a summable series. -/
private theorem smallStage_retainedSum_summable {A : PrimitiveFlagMap (.mixed S C) D} {E : FlagChartExtension D}
    (G : MixedTreeCoefficients S) (g : MixedUnbalancedGeometry A 0) (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G) (Y : MixedChartData A E) (ν : ℝ) (p : ℤ) (l : ℕ)
    {q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S}
    (hν : 0 ≤ ν) (hq : q ∈ smallJointWideRoom G g Y κ.cutoff κ.slot ν false p) :
    Summable (fun i : MixedSmallActualIndex S =>
      if i.1 ≤ fastCutoff κ.cutoff p then
        mixedSmallActualTerm S ν l i (smallInverseRatio g E q.1, (fastSlotAt g q.1.1 .shift trivial, q.2))
      else 0) := by
  rcases hq with ⟨_hordinary, hcoeff, hslots, hnum, hden, hstage, _hfloor⟩
  rcases hstage rfl with ⟨hinvSlot, hHnorm, hHsector, hbudget, hadmissible⟩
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
  obtain ⟨poleδ, hpoleδ, hpole⟩ := hadmissible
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
    smallValue_tree_weight_scale smallValue_tree_eventCount_le_fastDegree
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
  have hmajorantSummable : Summable (fun i : MixedSmallActualIndex S =>
      Cret * mixedSmallActualMajorant G ν i) :=
    (I.actual.majorant_summable ν).mul_left Cret
  exact Summable.of_norm_bounded hmajorantSummable htermBound

private theorem smallStage_poleUnit_ne_zero {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (w : ComplexSpace n) :
    g.ratioUnit (fastExtension D) w ≠ 0 := by
  unfold MixedUnbalancedGeometry.ratioUnit
  apply mul_ne_zero
  · exact_mod_cast div_ne_zero (ne_of_gt (g.leading_pos 0)) (ne_of_gt (g.leading_pos 1))
  · exact Complex.exp_ne_zero _

private theorem smallStage_ratioUnit_lower {A : PrimitiveFlagMap (.mixed S C) D}
    {G : MixedTreeCoefficients S} (g : MixedUnbalancedGeometry A 0) (κ : MixedSmallConstants g G)
    (w : ComplexSpace n) (hw : w ∈ κ.box) :
    g.leadingCoeff 0 / g.leadingCoeff 1 * Real.exp (-3 * κ.backgroundBound) ≤
      ‖g.ratioUnit (fastExtension D) w‖ := by
  have hc : 0 < g.leadingCoeff 0 / g.leadingCoeff 1 :=
    div_pos (g.leading_pos 0) (g.leading_pos 1)
  have hc0 : 0 < g.leadingCoeff 0 := g.leading_pos 0
  have hc1 : 0 < g.leadingCoeff 1 := g.leading_pos 1
  have hb0 := κ.box_background w hw (g.leadingNode 0)
  have hb1 := κ.box_background w hw (g.leadingNode 1)
  have hbk := κ.box_background w hw g.ratioNode
  have hb0' : -κ.backgroundBound ≤ ((fastExtension D).background w (g.leadingNode 0)).re ∧
      ((fastExtension D).background w (g.leadingNode 0)).re ≤ κ.backgroundBound :=
    abs_le.mp ((Complex.abs_re_le_norm _).trans hb0)
  have hb1' : -κ.backgroundBound ≤ ((fastExtension D).background w (g.leadingNode 1)).re ∧
      ((fastExtension D).background w (g.leadingNode 1)).re ≤ κ.backgroundBound :=
    abs_le.mp ((Complex.abs_re_le_norm _).trans hb1)
  have hbk' : ((fastExtension D).background w g.ratioNode).re ≤ κ.backgroundBound :=
    (abs_le.mp ((Complex.abs_re_le_norm _).trans hbk)).2
  have hre : -3 * κ.backgroundBound ≤
      ((fastExtension D).background w (g.leadingNode 0) -
        (fastExtension D).background w (g.leadingNode 1) -
        (fastExtension D).background w g.ratioNode).re := by
    simp only [Complex.sub_re]
    linarith
  have hnorm : ‖g.ratioUnit (fastExtension D) w‖ =
      (g.leadingCoeff 0 / g.leadingCoeff 1) * Real.exp
        ((fastExtension D).background w (g.leadingNode 0) -
          (fastExtension D).background w (g.leadingNode 1) -
          (fastExtension D).background w g.ratioNode).re := by
    rw [MixedUnbalancedGeometry.ratioUnit]
    rw [norm_mul, Complex.norm_real, Complex.norm_exp]
    simp [otherMixedClock]
    rw [abs_of_pos hc0, abs_of_pos hc1]
  rw [hnorm]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) hc.le

private theorem smallStage_ratioUnit_upper {A : PrimitiveFlagMap (.mixed S C) D}
    {G : MixedTreeCoefficients S} (g : MixedUnbalancedGeometry A 0) (κ : MixedSmallConstants g G)
    (w : ComplexSpace n) (hw : w ∈ κ.box) :
    ‖g.ratioUnit (fastExtension D) w‖ ≤
      (g.leadingCoeff 0 / g.leadingCoeff 1) * Real.exp (3 * κ.backgroundBound) := by
  have hc : 0 < g.leadingCoeff 0 / g.leadingCoeff 1 :=
    div_pos (g.leading_pos 0) (g.leading_pos 1)
  have hc0 : 0 < g.leadingCoeff 0 := g.leading_pos 0
  have hc1 : 0 < g.leadingCoeff 1 := g.leading_pos 1
  have hb0 := κ.box_background w hw (g.leadingNode 0)
  have hb1 := κ.box_background w hw (g.leadingNode 1)
  have hbk := κ.box_background w hw g.ratioNode
  have hb0' : -κ.backgroundBound ≤ ((fastExtension D).background w (g.leadingNode 0)).re ∧
      ((fastExtension D).background w (g.leadingNode 0)).re ≤ κ.backgroundBound :=
    abs_le.mp ((Complex.abs_re_le_norm _).trans hb0)
  have hb1' : -κ.backgroundBound ≤ ((fastExtension D).background w (g.leadingNode 1)).re ∧
      ((fastExtension D).background w (g.leadingNode 1)).re ≤ κ.backgroundBound :=
    abs_le.mp ((Complex.abs_re_le_norm _).trans hb1)
  have hbk' : -κ.backgroundBound ≤ ((fastExtension D).background w g.ratioNode).re :=
    (abs_le.mp ((Complex.abs_re_le_norm _).trans hbk)).1
  have hre :
      ((fastExtension D).background w (g.leadingNode 0) -
        (fastExtension D).background w (g.leadingNode 1) -
        (fastExtension D).background w g.ratioNode).re ≤ 3 * κ.backgroundBound := by
    simp only [Complex.sub_re]
    linarith
  have hnorm : ‖g.ratioUnit (fastExtension D) w‖ =
      (g.leadingCoeff 0 / g.leadingCoeff 1) * Real.exp
        ((fastExtension D).background w (g.leadingNode 0) -
          (fastExtension D).background w (g.leadingNode 1) -
          (fastExtension D).background w g.ratioNode).re := by
    rw [MixedUnbalancedGeometry.ratioUnit]
    rw [norm_mul, Complex.norm_real, Complex.norm_exp]
    simp [otherMixedClock]
    rw [abs_of_pos hc0, abs_of_pos hc1]
  rw [hnorm]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) hc.le

private theorem smallStage_corrections_small {A : PrimitiveFlagMap (.mixed S C) D}
    {G : MixedTreeCoefficients S} (g : MixedUnbalancedGeometry A 0) (κ : MixedSmallConstants g G)
    (y : Fin (Fintype.card (FastSlotIndex g)) → ℂ)
    (hy : ∀ t, ‖y t‖ ≤ 2 * κ.slot) (w : ComplexSpace n) :
    ‖∑ t, (fastPoleRatio g (fastExtension D)).numerator t w * y t‖ ≤ 1 / 4 ∧
      ‖∑ t, (fastPoleRatio g (fastExtension D)).denominator t w * y t‖ ≤ 1 / 4 := by
  classical
  let e := fastSlotEquiv g
  let T : ℝ := ∑ s : FastSlotIndex g,
    (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖)
  have hT : 0 ≤ T := by
    dsimp [T]
    positivity
  have hsmall : κ.slot * T ≤ 1 / 8 := by
    dsimp [T]
    have hsum : 0 ≤ ∑ s : FastSlotIndex g,
        (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖) := by positivity
    nlinarith [κ.slot_small, κ.slot_pos.le, hsum]
  have hcoeff (c : Fin 2) (s : FastSlotIndex g) :
      ‖fastThetaCoeff g c s.1‖ ≤
        ‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖ := by
    by_cases hc : c = 0
    · subst c
      exact le_add_of_nonneg_right (norm_nonneg _)
    · have hc' : c = 1 := by fin_cases c <;> simp_all
      subst c
      simpa [add_comm] using
        (le_add_of_nonneg_right (norm_nonneg (fastThetaCoeff g 0 s.1)))
  have hcoeff_sum (c : Fin 2) :
      (∑ s : FastSlotIndex g, ‖fastThetaCoeff g c s.1‖) ≤ T := by
    dsimp [T]
    exact Finset.sum_le_sum (fun s _ => hcoeff c s)
  have hsum_reindex (c : Fin 2) :
      (∑ t : Fin (Fintype.card (FastSlotIndex g)),
          fastThetaCoeff g c (e.symm t).1 * y t) =
        ∑ s : FastSlotIndex g, fastThetaCoeff g c s.1 * y (e s) := by
    simpa [e] using (e.symm.sum_comp
      (fun s : FastSlotIndex g => fastThetaCoeff g c s.1 * y (e s)))
  have hcor (c : Fin 2) :
      ‖∑ t : Fin (Fintype.card (FastSlotIndex g)),
          fastThetaCoeff g c (e.symm t).1 * y t‖ ≤ 1 / 4 := by
    rw [hsum_reindex c]
    calc
      ‖∑ s : FastSlotIndex g, fastThetaCoeff g c s.1 * y (e s)‖ ≤
          ∑ s : FastSlotIndex g, ‖fastThetaCoeff g c s.1 * y (e s)‖ := norm_sum_le _ _
      _ ≤ ∑ s : FastSlotIndex g, ‖fastThetaCoeff g c s.1‖ * (2 * κ.slot) := by
        apply Finset.sum_le_sum
        intro s hs
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hy (e s)) (norm_nonneg _)
      _ = (2 * κ.slot) * ∑ s : FastSlotIndex g, ‖fastThetaCoeff g c s.1‖ := by
        calc
          _ = ∑ s : FastSlotIndex g, (2 * κ.slot) * ‖fastThetaCoeff g c s.1‖ := by
            apply Finset.sum_congr rfl
            intro s hs
            ring
          _ = (2 * κ.slot) * ∑ s : FastSlotIndex g, ‖fastThetaCoeff g c s.1‖ := by
            rw [Finset.mul_sum]
      _ ≤ (2 * κ.slot) * T :=
        mul_le_mul_of_nonneg_left (hcoeff_sum c) (mul_nonneg (by norm_num) κ.slot_pos.le)
      _ ≤ 1 / 4 := by nlinarith [hsmall]
  constructor
  · change ‖∑ t : Fin (Fintype.card (FastSlotIndex g)),
        fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1 * y t‖ ≤ 1 / 4
    exact hcor 0
  · change ‖∑ t : Fin (Fintype.card (FastSlotIndex g)),
        fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 * y t‖ ≤ 1 / 4
    exact hcor 1

private theorem smallStage_mixedOutputJet_zero (word : List (Fin a)) :
    mixedOutputJet C (fun _ => (0 : ℂ)) word = fun _ => 0 := by
  induction word with
  | nil => rfl
  | cons j rest ih =>
      funext x
      simp [mixedOutputJet, ih]

private theorem smallStage_value_zero_of_not_charge {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (word : List (Fin a))
    (ε ε' ν : ℝ) (stage : Bool) (p : ℤ) (hν : ν ∉ smallChargeSet S) :
    ∀ y, smallValue g (fastChartData A) word ε ε' ν stage p y = 0 := by
  intro y
  change mixedOutputJet C (smallValueShift g (fastChartData A) ε ε' ν stage p y) word 0 = 0
  have hshift : smallValueShift g (fastChartData A) ε ε' ν stage p y = fun _ => (0 : ℂ) := by
    funext v
    simp [smallValueShift, smallBaseValueAt, hν]
  rw [hshift]
  simpa using congrFun (smallStage_mixedOutputJet_zero word) 0

private theorem smallStage_smallTaylorCoeff_zero {p n : ℕ}
    (y : (Fin p → ℂ) × ComplexSpace n) (β : Fin p → ℕ) :
    smallTaylorCoeff (fun _ : (Fin p → ℂ) × ComplexSpace n => (0 : ℂ)) y β = 0 := by
  simp [smallTaylorCoeff]

private theorem smallStage_complexIndependentJet_zero {d : ℕ}
    (word : List (ComplexDerivativeSlot d)) :
    complexIndependentJet word (fun _ : ComplexSpace d => (0 : ℂ)) = fun _ => 0 := by
  induction word with
  | nil => rfl
  | cons slot rest ih =>
      funext x
      simp [Hilbert16.Blueprint.complexIndependentJet, ih]

private theorem smallStage_extract_zero {E : FlagChartExtension D}
    (P : FlagPresentation E) (hP : P.value = fun _ => (0 : ℂ))
    (j : ℕ) (hj : j ≤ m) (α : Space j) : P.extract j hj α = fun _ => 0 := by
  classical
  funext x
  simp [FlagPresentation.extract, hP, smallStage_smallTaylorCoeff_zero]

private theorem smallStage_negativeSlopeConstant_one_le (S : MixedSpec) :
    1 ≤ mixedNegativeSlopeConstant S := by
  unfold mixedNegativeSlopeConstant
  have h1 : 0 ≤ ∑ j, (if 0 < S.left.intercept j then
      max 0 (-(S.left.slope j : ℝ) / (S.left.intercept j : ℝ)) else 0) :=
    Finset.sum_nonneg (fun j _ => by split_ifs <;> simp)
  have h2 : 0 ≤ ∑ j, (if 0 < S.right.intercept j then
      max 0 (-(S.right.slope j : ℝ) / (S.right.intercept j : ℝ)) else 0) :=
    Finset.sum_nonneg (fun j _ => by split_ifs <;> simp)
  linarith

private theorem smallStage_poleInverseRadius_lt_one (S : MixedSpec) (ν : ℝ) :
    smallPoleInverseRadius S ν < 1 := by
  have hc := smallStage_negativeSlopeConstant_one_le S
  have hR : mixedRetainedRadius S ≤ 1 / 8 := by
    unfold mixedRetainedRadius
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hσ : (0 : ℝ) ≤ (mixedSmallSlopeShift S ν : ℝ) := Nat.cast_nonneg _
  unfold smallPoleInverseRadius
  rw [div_lt_one (by linarith)]
  linarith

/-- The inverse of a nonzero retained ratio value lies in the small transverse cone: the sector gives
`‖h‖ < 1` and the transversality premise gives `‖h‖ / 2 < |Im h|`. -/
private theorem smallStage_inverseRatio_mem_transverse {A : PrimitiveFlagMap (.mixed S C) D}
    {E : FlagChartExtension D} (g : MixedUnbalancedGeometry A 0) (ν : ℝ)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (hsec : poleRatioSector (smallPoleInverseRadius S ν) ((fastPoleRatio g E).value y))
    (htr : poleRatioTransverse ((fastPoleRatio g E).value y)) :
    smallInverseRatio g E y ∈ mixedSmallTransverse := by
  unfold poleRatioSector at hsec
  unfold poleRatioTransverse at htr
  obtain ⟨hC0, hCinv, -⟩ := hsec
  have hvalue : (fastPoleRatio g E).value y =
      (g.ratioUnit E y.2 * (1 + ∑ t, (fastPoleRatio g E).numerator t y.2 * y.1 t)) /
        (y.1 (fastPoleRatio g E).inverseSlot * (1 + ∑ t, (fastPoleRatio g E).denominator t y.2 * y.1 t)) := by
    simp [RationalPoleRatio.value, fastPoleRatio]
  have hA₀ : g.ratioUnit E y.2 * (1 + ∑ t, (fastPoleRatio g E).numerator t y.2 * y.1 t) ≠ 0 := by
    intro h0
    apply hC0
    rw [hvalue, h0, zero_div]
  have hB₀ : y.1 (fastPoleRatio g E).inverseSlot *
      (1 + ∑ t, (fastPoleRatio g E).denominator t y.2 * y.1 t) ≠ 0 := by
    intro h0
    apply hC0
    rw [hvalue, h0, div_zero]
  have hinv : y.1 (fastPoleRatio g E).inverseSlot ≠ 0 := fun h0 => hB₀ (by rw [h0, zero_mul])
  have hden : 1 + ∑ t, (fastPoleRatio g E).denominator t y.2 * y.1 t ≠ 0 :=
    fun h0 => hB₀ (by rw [h0, mul_zero])
  have hid := smallSumBound_ratioValue_eq_inverse g hA₀ hinv hden
  have hh0 : smallInverseRatio g E y ≠ 0 := by
    intro h0
    apply hC0
    rw [hid, h0, inv_zero]
  rw [hid, inv_inv] at hCinv htr
  have hpos : 0 < ‖smallInverseRatio g E y‖ := norm_pos_iff.mpr hh0
  show ‖smallInverseRatio g E y‖ < 1 ∧ ‖smallInverseRatio g E y‖ / 2 < |(smallInverseRatio g E y).im|
  exact ⟨lt_of_le_of_lt hCinv (smallStage_poleInverseRadius_lt_one S ν), by linarith⟩

/-- The geometric tail of the slow-exponential index: `∑_{j > M} 2^{-j} = 2^{-M}`. -/
private theorem smallStage_geometric_tail (M : ℕ) :
    ∑' j : ℕ, (if j ≤ M then (0 : ℝ) else (1 / 2 : ℝ) ^ j) = (1 / 2 : ℝ) ^ M := by
  have hsum : Summable (fun j : ℕ => (if j ≤ M then (0 : ℝ) else (1 / 2 : ℝ) ^ j)) := by
    refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) summable_geometric_two
    · split_ifs <;> positivity
    · split_ifs <;> first | positivity | exact le_rfl
  have hshift := hsum.sum_add_tsum_nat_add (M + 1)
  have hfirst : ∑ i ∈ Finset.range (M + 1), (if i ≤ M then (0 : ℝ) else (1 / 2 : ℝ) ^ i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hiM : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp [hiM]
  have htail : ∑' i : ℕ, (if i + (M + 1) ≤ M then (0 : ℝ) else (1 / 2 : ℝ) ^ (i + (M + 1))) =
      (1 / 2 : ℝ) ^ M := by
    have h1 : ∀ i : ℕ, (if i + (M + 1) ≤ M then (0 : ℝ) else (1 / 2 : ℝ) ^ (i + (M + 1))) =
        (1 / 2 : ℝ) ^ (M + 1) * (1 / 2 : ℝ) ^ i := by
      intro i
      have hnle : ¬ (i + (M + 1) ≤ M) := by omega
      simp only [hnle, ↓reduceIte]
      rw [← pow_add, add_comm i (M + 1)]
    simp_rw [h1]
    rw [tsum_mul_left, tsum_geometric_two, pow_succ]
    ring
  rw [hfirst, zero_add, htail] at hshift
  exact hshift.symm

private theorem smallStage_tail_summable {lamRoom : ℝ} {G : MixedTreeCoefficients S}
    (AData : MixedSmallNormalActual G lamRoom) (ν : ℝ) (M : ℕ) :
    Summable (fun i : MixedSmallActualIndex S =>
      if i.1 ≤ M then (0 : ℝ) else mixedSmallActualMajorant G ν i) := by
  refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) (AData.majorant_summable ν)
  · split_ifs
    · exact le_rfl
    · exact AData.majorant_nonnegative ν i
  · split_ifs
    · exact AData.majorant_nonnegative ν i
    · exact le_rfl

/-- The total majorant beyond the slow-exponential index `M`: `c Y 2^{-M}`, with `c` the actual scale and
`Y` the total tree mass `∑ G.majorant T / T.eventCount!`. -/
private theorem smallStage_majorant_tail_sum {lamRoom : ℝ} {G : MixedTreeCoefficients S}
    (AData : MixedSmallNormalActual G lamRoom) (ν : ℝ) (M : ℕ) :
    ∑' i : MixedSmallActualIndex S, (if i.1 ≤ M then (0 : ℝ) else mixedSmallActualMajorant G ν i) =
      (mixedSmallActualScale S ν * ∑' T : OrderedMixedTree S,
        G.majorant T / (T.eventCount.factorial : ℝ)) * (1 / 2 : ℝ) ^ M := by
  have hsum := smallStage_tail_summable AData ν M
  rw [hsum.tsum_prod' (fun j => hsum.prod_factor j)]
  have hslice : ∀ j : ℕ, ∑' T : OrderedMixedTree S,
      (if j ≤ M then (0 : ℝ) else mixedSmallActualMajorant G ν (j, T)) =
      (if j ≤ M then (0 : ℝ) else (1 / 2 : ℝ) ^ j) *
        (mixedSmallActualScale S ν * ∑' T : OrderedMixedTree S,
          G.majorant T / (T.eventCount.factorial : ℝ)) := by
    intro j
    by_cases hj : j ≤ M
    · simp [hj]
    · have hmaj : ∀ T : OrderedMixedTree S, mixedSmallActualMajorant G ν (j, T) =
          (1 / 2 : ℝ) ^ j * (mixedSmallActualScale S ν *
            (G.majorant T / (T.eventCount.factorial : ℝ))) := by
        intro T
        unfold mixedSmallActualMajorant
        ring
      simp only [hj, ↓reduceIte]
      simp_rw [hmaj]
      rw [tsum_mul_left, tsum_mul_left]
  dsimp only
  simp_rw [hslice]
  rw [tsum_mul_right, smallStage_geometric_tail M]
  ring

/-- Omitting the slow-exponential slopes above `M` costs at most the majorant tail on the actual room: the
retained cutoff sum and the full actual sum differ by at most `c Y 2^{-M}`. Source: `08-mixed.tex:707–768`. -/
private theorem smallStage_retained_tail_bound {lamRoom : ℝ} {G : MixedTreeCoefficients S}
    (AData : MixedSmallNormalActual G lamRoom) (ν : ℝ) (hν : 0 ≤ ν) (l M : ℕ)
    (w : ℂ × (ℂ × MixedCoefficientPoint S)) (hw : w ∈ mixedSmallActualRoom G lamRoom) :
    ‖smallRetainedSum S ν l M w - mixedSmallActualSum S ν l w‖ ≤
      (mixedSmallActualScale S ν * ∑' T : OrderedMixedTree S,
        G.majorant T / (T.eventCount.factorial : ℝ)) * (1 / 2 : ℝ) ^ M := by
  have hbound : ∀ i : MixedSmallActualIndex S,
      ‖mixedSmallActualTerm S ν l i w‖ ≤ mixedSmallActualMajorant G ν i :=
    fun i => AData.term_cone ν hν l i w hw
  have hTsum : Summable (fun i : MixedSmallActualIndex S => mixedSmallActualTerm S ν l i w) :=
    Summable.of_norm_bounded (AData.majorant_summable ν) hbound
  have hRsum : Summable (fun i : MixedSmallActualIndex S =>
      if i.1 ≤ M then mixedSmallActualTerm S ν l i w else 0) := by
    refine Summable.of_norm_bounded (AData.majorant_summable ν) (fun i => ?_)
    split_ifs
    · exact hbound i
    · rw [norm_zero]
      exact AData.majorant_nonnegative ν i
  unfold smallRetainedSum mixedSmallActualSum
  rw [← hRsum.tsum_sub hTsum]
  refine (tsum_of_norm_bounded (smallStage_tail_summable AData ν M).hasSum (fun i => ?_)).trans
    (le_of_eq (smallStage_majorant_tail_sum AData ν M))
  split_ifs with hi
  · simp
  · rw [zero_sub, norm_neg]
    exact hbound i

/-- The full actual sum and its optimal polynomial of degree `J` differ by the geometric Gevrey bound on the
transverse cone, as long as the degree budget `J ‖h‖ ≤ geometricGevreyCutoff` holds (the explicit budget of the
geometric control, not the existential budget of `MixedSmallOptimalReplacement.frozen`). Source:
`08-mixed.tex:755–768,1166–1183`. -/
private theorem smallStage_full_polynomial_comparison {lamRoom : ℝ} {G : MixedTreeCoefficients S}
    (P : MixedSmallDiskControl S) (AData : MixedSmallNormalActual G lamRoom) (ν : ℝ) (hν : 0 ≤ ν)
    (eps : ℝ) (heps : 0 < eps) (l : ℕ) (y : ℂ × MixedCoefficientPoint S)
    (hy : y ∈ mixedSmallDampingRoom G lamRoom) (h : ℂ) (hh : h ∈ mixedSmallTransverse)
    (hsmall : ‖h‖ < geometricGevreySmallRadius (mixedSmallRatioRadius S)) (J : ℕ)
    (hJ1 : eps / ‖h‖ ≤ ((J + 1 : ℕ) : ℝ))
    (hJ2 : (J : ℝ) * ‖h‖ ≤ geometricGevreyCutoff (mixedSmallRatioRadius S) G.ratio) :
    ‖mixedSmallActualSum S ν l (h, y) - mixedSmallFullPolynomial S ν l J (h, y)‖ ≤
      geometricGevreyBound (mixedSmallGevreyData G lamRoom P AData ν) *
        Real.exp (-geometricGevreyBudgetRate (mixedSmallRatioRadius S) G.ratio eps / ‖h‖) := by
  have hc := (geometricGevreyControl (mixedSmallGevreyData G lamRoom P AData ν)).comparison eps heps
    (fun i h => mixedSmallActualTerm S ν l i (h, y))
    { analytic := fun i => (AData.term_disk ν hν l i y hy).1
      disk_bound := fun i => (AData.term_disk ν hν l i y hy).2
      cone_bound := fun i h hh => AData.term_cone ν hν l i (h, y) ⟨hh, hy⟩ }
    h hh hsmall J hJ1 hJ2
  have hpoly : gevreySumPolynomial (fun i h => mixedSmallActualTerm S ν l i (h, y)) J h =
      mixedSmallFullPolynomial S ν l J (h, y) := by
    unfold gevreySumPolynomial mixedSmallFullPolynomial
    apply Finset.sum_congr rfl
    intro q _
    change mixedSmallActualCoefficient S ν l q y * h ^ q = _
    rw [AData.coefficient_eq ν hν l q y hy]
  rw [hpoly] at hc
  exact hc

/-- The retained ratio unit is comparable to the leading-coefficient ratio on the box: its modulus lies in
`[(L0/L1) e^{-3B}, (L0/L1) e^{3B}]`, where `B` is the background bound. Source: `08-mixed.tex:525–553`. -/
private theorem smallStage_ratioUnit_norm_bounds {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {G : MixedTreeCoefficients S} (κ : MixedSmallConstants g G)
    (w : ComplexSpace n) (hw : w ∈ κ.box) :
    (g.leadingCoeff 0 / g.leadingCoeff 1) * Real.exp (-3 * κ.backgroundBound) ≤
        ‖g.ratioUnit (fastExtension D) w‖ ∧
      ‖g.ratioUnit (fastExtension D) w‖ ≤
        (g.leadingCoeff 0 / g.leadingCoeff 1) * Real.exp (3 * κ.backgroundBound) := by
  have h0 : 0 < g.leadingCoeff 0 := g.leading_pos 0
  have h1 : 0 < g.leadingCoeff 1 := g.leading_pos 1
  have hB0 := κ.box_background w hw (g.leadingNode 0)
  have hB1 := κ.box_background w hw (g.leadingNode 1)
  have hBk := κ.box_background w hw g.ratioNode
  have hnorm : ‖(fastExtension D).background w (g.leadingNode 0) -
      (fastExtension D).background w (g.leadingNode 1) -
      (fastExtension D).background w g.ratioNode‖ ≤ 3 * κ.backgroundBound := by
    have e1 := norm_sub_le ((fastExtension D).background w (g.leadingNode 0) -
      (fastExtension D).background w (g.leadingNode 1)) ((fastExtension D).background w g.ratioNode)
    have e2 := norm_sub_le ((fastExtension D).background w (g.leadingNode 0))
      ((fastExtension D).background w (g.leadingNode 1))
    linarith
  have hre := abs_le.mp ((Complex.abs_re_le_norm _).trans hnorm)
  dsimp [MixedUnbalancedGeometry.ratioUnit, otherMixedClock]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos h0 h1), Complex.norm_exp]
  constructor
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hre.1])) (div_pos h0 h1).le
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hre.2])) (div_pos h0 h1).le

/-- Upper bound of a modulus of a quotient `a B / (U A)` from upper bounds of `‖a‖`, `‖B‖` and lower bounds of
`‖U‖`, `‖A‖`. -/
private theorem smallStage_quot_norm_le {a B U A : ℂ} {α β u γ : ℝ} (hu : 0 < u) (hγ : 0 < γ)
    (ha : ‖a‖ ≤ α) (hB : ‖B‖ ≤ β) (hU : u ≤ ‖U‖) (hA : γ ≤ ‖A‖) :
    ‖a * B / (U * A)‖ ≤ α * β / (u * γ) := by
  rw [norm_div, norm_mul, norm_mul]
  have hα : 0 ≤ α := (norm_nonneg a).trans ha
  have hβ : 0 ≤ β := (norm_nonneg B).trans hB
  exact div_le_div₀ (mul_nonneg hα hβ) (mul_le_mul ha hB (norm_nonneg _) hα)
    (mul_pos hu hγ) (mul_le_mul hU hA hγ.le (norm_nonneg _))

/-- Lower bound of a modulus of a quotient `a B / (U A)` from lower bounds of `‖a‖`, `‖B‖` and upper bounds of
`‖U‖`, `‖A‖`, the latter positive. -/
private theorem smallStage_quot_norm_ge {a B U A : ℂ} {α β u γ : ℝ} (hu : 0 < u) (hγ : 0 < γ)
    (hU0 : 0 < ‖U‖) (hA0 : 0 < ‖A‖) (ha : α ≤ ‖a‖) (hB : β ≤ ‖B‖) (hU : ‖U‖ ≤ u) (hA : ‖A‖ ≤ γ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    α * β / (u * γ) ≤ ‖a * B / (U * A)‖ := by
  rw [norm_div, norm_mul, norm_mul]
  exact div_le_div₀ (mul_nonneg (hα.trans ha) (hβ.trans hB)) (mul_le_mul ha hB hβ (norm_nonneg _))
    (mul_pos hU0 hA0) (mul_le_mul hU hA hA0.le hu.le)

/-- A theta-coefficient sum against slot values of radius `slot` is at most `1/8` (from `slot_small`). -/
private theorem smallStage_theta_sum_bound {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {G : MixedTreeCoefficients S} (κ : MixedSmallConstants g G)
    (c : Fin 2) (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (hz : ∀ t, ‖z t‖ < κ.slot) :
    ‖∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * z t‖ ≤ 1 / 8 := by
  have hterm : ∀ s : FastSlotIndex g,
      ‖fastThetaCoeff g c s.1‖ ≤ ‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖ := by
    intro s
    fin_cases c
    · simp only [Fin.zero_eta, Fin.isValue]
      linarith [norm_nonneg (fastThetaCoeff g 1 s.1)]
    · simp only [Fin.mk_one, Fin.isValue]
      linarith [norm_nonneg (fastThetaCoeff g 0 s.1)]
  have hsum_eq : ∑ t, ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖ =
      ∑ s : FastSlotIndex g, ‖fastThetaCoeff g c s.1‖ :=
    Equiv.sum_comp (fastSlotEquiv g).symm (fun s : FastSlotIndex g => ‖fastThetaCoeff g c s.1‖)
  have hcomp : ∑ s : FastSlotIndex g, ‖fastThetaCoeff g c s.1‖ ≤
      ∑ s : FastSlotIndex g, (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖) :=
    Finset.sum_le_sum fun s _ => hterm s
  have hslot : 0 < κ.slot := κ.slot_pos
  have hsmall := κ.slot_small
  calc ‖∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * z t‖
      ≤ ∑ t, ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * z t‖ := norm_sum_le _ _
    _ ≤ ∑ t, ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖ * κ.slot :=
        Finset.sum_le_sum fun t _ => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hz t).le (norm_nonneg _)
    _ = (∑ s : FastSlotIndex g, ‖fastThetaCoeff g c s.1‖) * κ.slot := by
        rw [← hsum_eq, Finset.sum_mul]
    _ ≤ (∑ s : FastSlotIndex g, (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖)) * κ.slot :=
        mul_le_mul_of_nonneg_right hcomp hslot.le
    _ ≤ 1 / 8 := by nlinarith [hsmall, hslot]

/-- The inverse ratio of a point of the box inside the slot polydisc: its modulus is comparable to the inverse
argument `|Z_k|⁻¹` times the leading-coefficient ratio, with the correction factors within `1/8` of one.
Source: `08-mixed.tex:120–126,525–553`. -/
private theorem smallStage_inverseRatio_bin_bounds {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {G : MixedTreeCoefficients S} (κ : MixedSmallConstants g G)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) (hy : y.2 ∈ κ.box)
    (hslot : ∀ t, ‖y.1 t‖ < κ.slot) (p : ℤ)
    (ha_lo : (2 : ℝ) ^ (-p) / 4 ≤ ‖y.1 (fastPoleRatio g (fastExtension D)).inverseSlot‖)
    (ha_up : ‖y.1 (fastPoleRatio g (fastExtension D)).inverseSlot‖ ≤ 4 * (2 : ℝ) ^ (-p)) :
    (2 : ℝ) ^ (-p) / 4 * (7 / 8) /
        ((g.leadingCoeff 0 / g.leadingCoeff 1) * Real.exp (3 * κ.backgroundBound) * (9 / 8)) ≤
          ‖smallInverseRatio g (fastExtension D) y‖ ∧
      ‖smallInverseRatio g (fastExtension D) y‖ ≤
        16 * (2 : ℝ) ^ (-p) / ((g.leadingCoeff 0 / g.leadingCoeff 1) * Real.exp (-3 * κ.backgroundBound)) := by
  have hU := smallStage_ratioUnit_norm_bounds g κ y.2 hy
  have hLr : 0 < g.leadingCoeff 0 / g.leadingCoeff 1 :=
    div_pos (g.leading_pos 0) (g.leading_pos 1)
  have hBn : ‖(1 + ∑ t, (fastPoleRatio g (fastExtension D)).denominator t y.2 * y.1 t) - 1‖ ≤ 1 / 8 := by
    have hθ := smallStage_theta_sum_bound g κ (otherMixedClock 0) y.1 hslot
    have hBe : (1 + ∑ t, (fastPoleRatio g (fastExtension D)).denominator t y.2 * y.1 t) - 1 =
        ∑ t, fastThetaCoeff g (otherMixedClock 0) ((fastSlotEquiv g).symm t).1 * y.1 t := by
      simp [fastPoleRatio]
    rw [hBe]
    exact hθ
  have hAn : ‖(1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t y.2 * y.1 t) - 1‖ ≤ 1 / 8 := by
    have hθ := smallStage_theta_sum_bound g κ 0 y.1 hslot
    have hAe : (1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t y.2 * y.1 t) - 1 =
        ∑ t, fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1 * y.1 t := by
      simp [fastPoleRatio]
    rw [hAe]
    exact hθ
  have hB1 : 7 / 8 ≤ ‖1 + ∑ t, (fastPoleRatio g (fastExtension D)).denominator t y.2 * y.1 t‖ ∧
      ‖1 + ∑ t, (fastPoleRatio g (fastExtension D)).denominator t y.2 * y.1 t‖ ≤ 9 / 8 := by
    have h1 := norm_sub_norm_le (1 : ℂ) (1 + ∑ t, (fastPoleRatio g (fastExtension D)).denominator t y.2 * y.1 t)
    have h2 := norm_sub_norm_le (1 + ∑ t, (fastPoleRatio g (fastExtension D)).denominator t y.2 * y.1 t) (1 : ℂ)
    rw [norm_sub_rev] at h1
    rw [norm_one] at h1 h2
    constructor <;> linarith
  have hA1 : 7 / 8 ≤ ‖1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t y.2 * y.1 t‖ ∧
      ‖1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t y.2 * y.1 t‖ ≤ 9 / 8 := by
    have h1 := norm_sub_norm_le (1 : ℂ) (1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t y.2 * y.1 t)
    have h2 := norm_sub_norm_le (1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t y.2 * y.1 t) (1 : ℂ)
    rw [norm_sub_rev] at h1
    rw [norm_one] at h1 h2
    constructor <;> linarith
  have hh : smallInverseRatio g (fastExtension D) y =
      y.1 (fastPoleRatio g (fastExtension D)).inverseSlot *
          (1 + ∑ t, (fastPoleRatio g (fastExtension D)).denominator t y.2 * y.1 t) /
        (g.ratioUnit (fastExtension D) y.2 *
          (1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t y.2 * y.1 t)) := rfl
  have hUpos : 0 < ‖g.ratioUnit (fastExtension D) y.2‖ :=
    lt_of_lt_of_le (mul_pos hLr (Real.exp_pos _)) hU.1
  have hApos : 0 < ‖1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t y.2 * y.1 t‖ :=
    lt_of_lt_of_le (by norm_num) hA1.1
  rw [hh]
  constructor
  · exact smallStage_quot_norm_ge (mul_pos hLr (Real.exp_pos (3 * κ.backgroundBound)))
      (by norm_num : (0 : ℝ) < 9 / 8) hUpos hApos ha_lo hB1.1 hU.2 hA1.2 (by positivity) (by norm_num)
  · have hup := smallStage_quot_norm_le (mul_pos hLr (Real.exp_pos (-3 * κ.backgroundBound)))
      (by norm_num : (0 : ℝ) < 1 / 2) ha_up (by linarith [hB1.2] : ‖1 + ∑ t, (fastPoleRatio g (fastExtension D)).denominator t y.2 * y.1 t‖ ≤ 2) hU.1
      (by linarith [hA1.1] : (1 : ℝ) / 2 ≤ ‖1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t y.2 * y.1 t‖)
    exact hup.trans_eq (by ring)

/-- Base-level stage comparison at a point of the transverse cone: the stage-false and stage-true values of a
charged main charge differ by the clock-power sum of the cutoff tail `c Y 2^{-M}` and the Gevrey remainder, both
weighted by the charge and clock prefactors. Source: `08-mixed.tex:707–768`. -/
private theorem smallStage_baseValue_diff_bound {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (E : FlagChartExtension D) (G : MixedTreeCoefficients S)
    (P : MixedSmallDiskControl S)
    (AData : MixedSmallNormalActual G (64 * mixedContourBase (mixedRoomData S)))
    (ε ε' ν : ℝ) (hν : 0 ≤ ν) (hcharge : ν ∈ smallChargeSet S) (p : ℤ)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) (pt : MixedCoefficientPoint S)
    (eps : ℝ) (heps : 0 < eps)
    (hshift : ‖fastSlotAt g y.1 .shift trivial‖ < 1 / 2)
    (hpt : pt ∈ mixedSmallCoefficientRoom G (64 * mixedContourBase (mixedRoomData S)))
    (htr : smallInverseRatio g E y ∈ mixedSmallTransverse)
    (hsmall : ‖smallInverseRatio g E y‖ < geometricGevreySmallRadius (mixedSmallRatioRadius S))
    (hJ1 : eps / ‖smallInverseRatio g E y‖ ≤ ((fastGevreyDegree ε' p + 1 : ℕ) : ℝ))
    (hJ2 : (fastGevreyDegree ε' p : ℝ) * ‖smallInverseRatio g E y‖ ≤
      geometricGevreyCutoff (mixedSmallRatioRadius S) G.ratio) :
    ‖smallBaseValueAt g E ε ε' ν false p y pt - smallBaseValueAt g E ε ε' ν true p y pt‖ ≤
      ‖smallChargeFactor g ν y.1‖ * (∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
          ‖smallClockPrefactor g ν l y.1‖) *
        ((mixedSmallActualScale S ν * ∑' T : OrderedMixedTree S,
            G.majorant T / (T.eventCount.factorial : ℝ)) * (1 / 2 : ℝ) ^ (fastCutoff ε p) +
          geometricGevreyBound (mixedSmallGevreyData G (64 * mixedContourBase (mixedRoomData S)) P AData ν) *
            Real.exp (-geometricGevreyBudgetRate (mixedSmallRatioRadius S) G.ratio eps /
              ‖smallInverseRatio g E y‖)) := by
  set h := smallInverseRatio g E y with hh
  have hdamp : (fastSlotAt g y.1 .shift trivial, pt) ∈
      mixedSmallDampingRoom G (64 * mixedContourBase (mixedRoomData S)) := ⟨hshift, hpt⟩
  have hact : (h, (fastSlotAt g y.1 .shift trivial, pt)) ∈
      mixedSmallActualRoom G (64 * mixedContourBase (mixedRoomData S)) := ⟨htr, hdamp⟩
  have hdiff : smallBaseValueAt g E ε ε' ν false p y pt - smallBaseValueAt g E ε ε' ν true p y pt =
      smallChargeFactor g ν y.1 * ∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
        smallClockPrefactor g ν l y.1 *
          (smallRetainedSum S ν l (fastCutoff ε p) (h, (fastSlotAt g y.1 .shift trivial, pt)) -
            mixedSmallFullPolynomial S ν l (fastGevreyDegree ε' p) (h, (fastSlotAt g y.1 .shift trivial, pt))) := by
    unfold smallBaseValueAt
    simp only [if_pos hcharge, Bool.false_eq_true, if_false, if_true, Finset.mul_sum]
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hT : ∀ l : ℕ,
      ‖smallRetainedSum S ν l (fastCutoff ε p) (h, (fastSlotAt g y.1 .shift trivial, pt)) -
          mixedSmallFullPolynomial S ν l (fastGevreyDegree ε' p) (h, (fastSlotAt g y.1 .shift trivial, pt))‖ ≤
        (mixedSmallActualScale S ν * ∑' T : OrderedMixedTree S,
            G.majorant T / (T.eventCount.factorial : ℝ)) * (1 / 2 : ℝ) ^ (fastCutoff ε p) +
          geometricGevreyBound (mixedSmallGevreyData G (64 * mixedContourBase (mixedRoomData S)) P AData ν) *
            Real.exp (-geometricGevreyBudgetRate (mixedSmallRatioRadius S) G.ratio eps / ‖h‖) := by
    intro l
    have h2 := smallStage_retained_tail_bound AData ν hν l (fastCutoff ε p)
      (h, (fastSlotAt g y.1 .shift trivial, pt)) hact
    have h3 := smallStage_full_polynomial_comparison P AData ν hν eps heps l
      (fastSlotAt g y.1 .shift trivial, pt) hdamp h htr hsmall (fastGevreyDegree ε' p) hJ1 hJ2
    have hsplit : smallRetainedSum S ν l (fastCutoff ε p) (h, (fastSlotAt g y.1 .shift trivial, pt)) -
        mixedSmallFullPolynomial S ν l (fastGevreyDegree ε' p) (h, (fastSlotAt g y.1 .shift trivial, pt)) =
        (smallRetainedSum S ν l (fastCutoff ε p) (h, (fastSlotAt g y.1 .shift trivial, pt)) -
          mixedSmallActualSum S ν l (h, (fastSlotAt g y.1 .shift trivial, pt))) +
        (mixedSmallActualSum S ν l (h, (fastSlotAt g y.1 .shift trivial, pt)) -
          mixedSmallFullPolynomial S ν l (fastGevreyDegree ε' p) (h, (fastSlotAt g y.1 .shift trivial, pt))) := by
      ring
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add h2 h3)
  rw [hdiff, norm_mul]
  set Tb : ℝ := (mixedSmallActualScale S ν * ∑' T : OrderedMixedTree S,
      G.majorant T / (T.eventCount.factorial : ℝ)) * (1 / 2 : ℝ) ^ (fastCutoff ε p) +
    geometricGevreyBound (mixedSmallGevreyData G (64 * mixedContourBase (mixedRoomData S)) P AData ν) *
      Real.exp (-geometricGevreyBudgetRate (mixedSmallRatioRadius S) G.ratio eps / ‖h‖) with hTb
  have hfin : ∀ l ∈ Finset.range (mixedSmallClusterBound S ν),
      ‖smallClockPrefactor g ν l y.1 *
          (smallRetainedSum S ν l (fastCutoff ε p) (h, (fastSlotAt g y.1 .shift trivial, pt)) -
            mixedSmallFullPolynomial S ν l (fastGevreyDegree ε' p) (h, (fastSlotAt g y.1 .shift trivial, pt)))‖ ≤
        ‖smallClockPrefactor g ν l y.1‖ * Tb := fun l _ => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hT l) (norm_nonneg _)
  calc ‖smallChargeFactor g ν y.1‖ * ‖∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
        smallClockPrefactor g ν l y.1 *
          (smallRetainedSum S ν l (fastCutoff ε p) (h, (fastSlotAt g y.1 .shift trivial, pt)) -
            mixedSmallFullPolynomial S ν l (fastGevreyDegree ε' p) (h, (fastSlotAt g y.1 .shift trivial, pt)))‖
      ≤ ‖smallChargeFactor g ν y.1‖ * ∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
          ‖smallClockPrefactor g ν l y.1‖ * Tb :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum hfin)) (norm_nonneg _)
    _ = ‖smallChargeFactor g ν y.1‖ * (∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
          ‖smallClockPrefactor g ν l y.1‖) * Tb := by
        rw [← Finset.sum_mul]
        ring


/-- The unit direction of one real or imaginary coordinate. -/
private def smallStageClose_slotDirection {d : ℕ} (slot : ComplexDerivativeSlot d) : ComplexSpace d :=
  Pi.single slot.1 (if slot.2 then Complex.I else 1)

private theorem smallStageClose_deriv_affine_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {G : E → ℂ} {y v : E} (hG : DifferentiableAt ℂ G y) :
    deriv (fun t : ℂ => G (y + t • v)) 0 = fderiv ℂ G y v := by
  let L : ℂ → E := fun t => y + t • v
  have hL : HasDerivAt L v 0 := by
    dsimp [L]
    simpa [add_comm] using ((hasDerivAt_id (0 : ℂ)).smul_const v).add_const y
  have hG' : HasFDerivAt G (fderiv ℂ G y) (L 0) := by
    simpa [L] using hG.hasFDerivAt
  have hcomp := HasFDerivAt.comp (x := (0 : ℂ)) hG' hL.hasFDerivAt
  calc
    deriv (fun t : ℂ => G (y + t • v)) 0 = deriv (G ∘ L) 0 := rfl
    _ = fderiv ℂ G y v := by
      rw [hcomp.hasDerivAt.deriv]
      simp

private theorem smallStageClose_fderiv_real_eq_complex_apply {d : ℕ} {g : ComplexSpace d → ℂ} {y v : ComplexSpace d}
    (hg : DifferentiableAt ℂ g y) : (fderiv ℝ g y) v = (fderiv ℂ g y) v := by
  have hrr : fderiv ℝ g y = (fderiv ℂ g y).restrictScalars ℝ := hg.fderiv_restrictScalars ℝ
  rw [hrr]
  exact congrFun (ContinuousLinearMap.coe_restrictScalars' (fderiv ℂ g y)) v

private theorem smallStageClose_norm_slot_direction {d : ℕ} (slot : ComplexDerivativeSlot d) :
    ‖smallStageClose_slotDirection slot‖ = 1 := by
  obtain ⟨j, im⟩ := slot
  simp only [smallStageClose_slotDirection, Pi.norm_single]
  by_cases h : im <;> simp [h, Complex.norm_I]

private theorem smallStageClose_complexIndependentJet_cons_slice {d : ℕ} {f : ComplexSpace d → ℂ}
    {x : ComplexSpace d} {slot : ComplexDerivativeSlot d}
    {word : List (ComplexDerivativeSlot d)}
    (hf : DifferentiableAt ℂ (complexIndependentJet word f) x) :
    complexIndependentJet (slot :: word) f x =
      deriv (fun w : ℂ => complexIndependentJet word f (x + w • smallStageClose_slotDirection slot)) 0 := by
  obtain ⟨j, im⟩ := slot
  simp only [complexIndependentJet, smallStageClose_slotDirection]
  rw [smallStageClose_fderiv_real_eq_complex_apply hf]
  exact (smallStageClose_deriv_affine_apply hf).symm

private theorem smallStageClose_analyticOnNhd_complexIndependentJet {d : ℕ} {f : ComplexSpace d → ℂ}
    {U : Set (ComplexSpace d)} (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U)
    (word : List (ComplexDerivativeSlot d)) :
    AnalyticOnNhd ℂ (complexIndependentJet word f) U := by
  induction word with
  | nil => simpa only [complexIndependentJet] using hf
  | cons slot word ih =>
    obtain ⟨j, im⟩ := slot
    have hdiff : ∀ y ∈ U, DifferentiableAt ℂ (complexIndependentJet word f) y :=
      fun y hy => (ih y hy).differentiableAt
    have hCval : ∀ y ∈ U, (fderiv ℂ (complexIndependentJet word f) y) (smallStageClose_slotDirection (j, im)) =
        complexIndependentJet ((j, im) :: word) f y := by
      intro y hy
      simp only [complexIndependentJet, smallStageClose_slotDirection]
      exact (smallStageClose_fderiv_real_eq_complex_apply (hdiff y hy)).symm
    have hfull : AnalyticOnNhd ℂ (fderiv ℂ (complexIndependentJet word f)) U := ih.fderiv
    have happ : AnalyticOnNhd ℂ
        (fun y => (fderiv ℂ (complexIndependentJet word f) y) (smallStageClose_slotDirection (j, im))) U :=
      (ContinuousLinearMap.apply ℂ ℂ (smallStageClose_slotDirection (j, im))).comp_analyticOnNhd hfull
    have heq : Set.EqOn
        (fun y => (fderiv ℂ (complexIndependentJet word f) y) (smallStageClose_slotDirection (j, im)))
        (complexIndependentJet ((j, im) :: word) f) U :=
      fun y hy => hCval y hy
    exact AnalyticOnNhd.congr' happ (Filter.eventuallyEq_of_mem hU.mem_nhdsSet_self heq)

/-- An independent jet on a ball costs one radius share per derivative order. -/
private theorem smallStageClose_complexIndependentJet_bound_of_ball {d : ℕ} {f : ComplexSpace d → ℂ}
    {x : ComplexSpace d} {R M : ℝ} (hana : AnalyticOnNhd ℂ f (Metric.ball x R))
    (hbnd : ∀ y ∈ Metric.ball x R, ‖f y‖ ≤ M) (word : List (ComplexDerivativeSlot d))
    {δ : ℝ} (hδ : 0 < δ) {y : ComplexSpace d}
    (hy : y ∈ Metric.ball x (R - word.length * δ)) :
    ‖complexIndependentJet word f y‖ ≤ M / δ ^ word.length := by
  induction word generalizing y with
  | nil =>
    simp only [complexIndependentJet, List.length_nil, Nat.cast_zero, zero_mul, sub_zero,
      pow_zero, div_one] at hy ⊢
    exact hbnd y hy
  | cons slot word ih =>
    obtain ⟨j, im⟩ := slot
    have hlen : ((((j, im) :: word).length : ℕ) : ℝ) = (word.length : ℝ) + 1 := by
      rw [List.length_cons]; push_cast; ring
    rw [hlen] at hy
    have hvn : ‖smallStageClose_slotDirection (j, im)‖ = 1 := smallStageClose_norm_slot_direction (j, im)
    have hjetana : AnalyticOnNhd ℂ (complexIndependentJet word f) (Metric.ball x R) :=
      smallStageClose_analyticOnNhd_complexIndependentJet Metric.isOpen_ball hana word
    have hmem0 : dist y x < R - ((word.length : ℝ) + 1) * δ := Metric.mem_ball.mp hy
    have hUmem : y ∈ Metric.ball x R := by
      refine Metric.mem_ball.mpr ?_
      have hnonneg : 0 ≤ ((word.length : ℝ) + 1) * δ :=
        mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) hδ.le
      exact lt_of_lt_of_le hmem0 (sub_le_self R hnonneg)
    have hdiffAt : DifferentiableAt ℂ (complexIndependentJet word f) y :=
      (hjetana.differentiableOn).differentiableAt (Metric.isOpen_ball.mem_nhds hUmem)
    have hstep : complexIndependentJet ((j, im) :: word) f y =
        deriv (fun w : ℂ => complexIndependentJet word f
          (y + w • smallStageClose_slotDirection (j, im))) 0 :=
      smallStageClose_complexIndependentJet_cons_slice hdiffAt
    rw [hstep]
    have hSana : AnalyticOnNhd ℂ
        (fun t : ℂ => complexIndependentJet word f (y + t • smallStageClose_slotDirection (j, im)))
        ((fun t : ℂ => y + t • smallStageClose_slotDirection (j, im)) ⁻¹' Metric.ball x R) := by
      intro t ht
      have hline : AnalyticAt ℂ (fun u : ℂ => y + u • smallStageClose_slotDirection (j, im)) t :=
        analyticAt_const.add (analyticAt_id.smul analyticAt_const)
      exact AnalyticAt.comp_of_eq (hjetana (y + t • smallStageClose_slotDirection (j, im)) ht) hline rfl
    have hsub : Metric.closedBall (0 : ℂ) δ ⊆
        (fun t : ℂ => y + t • smallStageClose_slotDirection (j, im)) ⁻¹' Metric.ball x R := by
      intro t ht
      have htnorm : ‖t‖ ≤ δ := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp ht
      have htri : dist (y + t • smallStageClose_slotDirection (j, im)) x ≤
          dist y x + ‖t‖ * ‖smallStageClose_slotDirection (j, im)‖ := by
        have e2 : (y + t • smallStageClose_slotDirection (j, im)) - x =
            (y - x) + t • smallStageClose_slotDirection (j, im) := by abel
        calc
          dist (y + t • smallStageClose_slotDirection (j, im)) x
              = ‖(y + t • smallStageClose_slotDirection (j, im)) - x‖ := dist_eq_norm _ _
          _ = ‖(y - x) + t • smallStageClose_slotDirection (j, im)‖ := by rw [e2]
          _ ≤ ‖y - x‖ + ‖t • smallStageClose_slotDirection (j, im)‖ := norm_add_le _ _
          _ = dist y x + ‖t‖ * ‖smallStageClose_slotDirection (j, im)‖ := by rw [dist_eq_norm, norm_smul]
      rw [hvn] at htri
      have hdist : dist (y + t • smallStageClose_slotDirection (j, im)) x < R := by
        have hle : dist (y + t • smallStageClose_slotDirection (j, im)) x ≤ dist y x + δ := by
          calc
            dist (y + t • smallStageClose_slotDirection (j, im)) x ≤ dist y x + ‖t‖ := by simpa using htri
            _ ≤ dist y x + δ := add_le_add_right htnorm (dist y x)
        have hnonneg : 0 ≤ (word.length : ℝ) * δ :=
          mul_nonneg (Nat.cast_nonneg _) hδ.le
        have hlt : dist y x + δ < R := by
          calc
            dist y x + δ < R - ((word.length : ℝ) + 1) * δ + δ := add_lt_add_left hmem0 δ
            _ = R - (word.length : ℝ) * δ := by ring
            _ ≤ R := sub_le_self _ hnonneg
        exact lt_of_le_of_lt hle hlt
      exact Metric.mem_ball.mpr hdist
    have hdiffCl : DiffContOnCl ℂ
        (fun t : ℂ => complexIndependentJet word f (y + t • smallStageClose_slotDirection (j, im)))
        (Metric.ball (0 : ℂ) δ) :=
      (hSana.differentiableOn).diffContOnCl_ball hsub
    have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) δ,
        ‖complexIndependentJet word f (y + z • smallStageClose_slotDirection (j, im))‖ ≤
          M / δ ^ word.length := by
      intro z hz
      have hznorm : ‖z‖ = δ := by simpa [dist_eq_norm] using Metric.mem_sphere.mp hz
      have hzmem : y + z • smallStageClose_slotDirection (j, im) ∈ Metric.ball x (R - word.length * δ) := by
        apply Metric.mem_ball.mpr
        have htri : dist (y + z • smallStageClose_slotDirection (j, im)) x ≤
            dist y x + ‖z‖ * ‖smallStageClose_slotDirection (j, im)‖ := by
          have e2 : (y + z • smallStageClose_slotDirection (j, im)) - x =
              (y - x) + z • smallStageClose_slotDirection (j, im) := by abel
          calc
            dist (y + z • smallStageClose_slotDirection (j, im)) x
                = ‖(y + z • smallStageClose_slotDirection (j, im)) - x‖ := dist_eq_norm _ _
            _ = ‖(y - x) + z • smallStageClose_slotDirection (j, im)‖ := by rw [e2]
            _ ≤ ‖y - x‖ + ‖z • smallStageClose_slotDirection (j, im)‖ := norm_add_le _ _
            _ = dist y x + ‖z‖ * ‖smallStageClose_slotDirection (j, im)‖ := by rw [dist_eq_norm, norm_smul]
        rw [hvn, hznorm] at htri
        calc
          dist (y + z • smallStageClose_slotDirection (j, im)) x ≤ dist y x + δ := by simpa using htri
          _ < R - ((word.length : ℝ) + 1) * δ + δ := add_lt_add_left hmem0 δ
          _ = R - (word.length : ℝ) * δ := by ring
      exact ih hzmem
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ hdiffCl hsphere
    have hpow : (M / δ ^ word.length) / δ = M / δ ^ (word.length + 1) := by
      rw [pow_succ, div_div]
    rw [hpow] at hcauchy
    rw [List.length_cons]
    exact hcauchy

/-- A power of `t` against `exp (-(a t))` is at most a factorial constant times `exp (-(a/2) t)`. -/
private theorem smallStageClose_pow_mul_exp_le (L : ℕ) {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    t ^ L * Real.exp (-(a * t)) ≤ (Nat.factorial L : ℝ) * (2 / a) ^ L * Real.exp (-(a / 2 * t)) := by
  have hx : 0 ≤ a / 2 * t := by positivity
  have hfac : (0 : ℝ) < (Nat.factorial L : ℝ) := by exact_mod_cast Nat.factorial_pos L
  have h1 : (a / 2 * t) ^ L / (Nat.factorial L : ℝ) ≤ Real.exp (a / 2 * t) :=
    Real.pow_div_factorial_le_exp (a / 2 * t) hx L
  have h2 : (a / 2 * t) ^ L ≤ (Nat.factorial L : ℝ) * Real.exp (a / 2 * t) := by
    rw [div_le_iff₀ hfac] at h1
    linarith
  have hsc : t = (a / 2 * t) * (2 / a) := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
  have h3 : t ^ L = (a / 2 * t) ^ L * (2 / a) ^ L := by
    rw [← mul_pow, ← hsc]
  have hpos : (0 : ℝ) ≤ (2 / a) ^ L := by positivity
  have h4 : t ^ L ≤ (Nat.factorial L : ℝ) * (2 / a) ^ L * Real.exp (a / 2 * t) := by
    rw [h3]
    calc (a / 2 * t) ^ L * (2 / a) ^ L ≤ ((Nat.factorial L : ℝ) * Real.exp (a / 2 * t)) * (2 / a) ^ L :=
          mul_le_mul_of_nonneg_right h2 hpos
      _ = (Nat.factorial L : ℝ) * (2 / a) ^ L * Real.exp (a / 2 * t) := by ring
  have h5 : t ^ L * Real.exp (-(a * t)) ≤
      (Nat.factorial L : ℝ) * (2 / a) ^ L * Real.exp (a / 2 * t) * Real.exp (-(a * t)) :=
    mul_le_mul_of_nonneg_right h4 (Real.exp_nonneg _)
  have h6 : Real.exp (a / 2 * t) * Real.exp (-(a * t)) = Real.exp (-(a / 2 * t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc t ^ L * Real.exp (-(a * t))
      ≤ (Nat.factorial L : ℝ) * (2 / a) ^ L * Real.exp (a / 2 * t) * Real.exp (-(a * t)) := h5
    _ = (Nat.factorial L : ℝ) * (2 / a) ^ L * (Real.exp (a / 2 * t) * Real.exp (-(a * t))) := by ring
    _ = (Nat.factorial L : ℝ) * (2 / a) ^ L * Real.exp (-(a / 2 * t)) := by rw [h6]

/-- Constant bookkeeping of the charged-charge bound: the Cauchy radius `c₀ δ / (W t)` and the ball bound
`K exp (-(a t))` give the claimed bound with `N = L`, `ac = a / 2`, `Kc = K (L+1)^L c₀^{-L} L! (2/a)^L`. -/
private theorem smallStageClose_bound_arith (K a c₀ δ W t : ℝ) (L : ℕ) (hK : 0 ≤ K) (ha : 0 < a)
    (hc : 0 < c₀) (hδ : 0 < δ) (hW : 1 ≤ W) (ht : 0 < t) :
    K * Real.exp (-(a * t)) / ((c₀ * δ / (W * t)) / ((L : ℝ) + 1)) ^ L ≤
      K * ((L : ℝ) + 1) ^ L * c₀⁻¹ ^ L * ((Nat.factorial L : ℝ) * (2 / a) ^ L) * δ⁻¹ ^ L * W ^ L *
        Real.exp (-(a / 2 * t)) := by
  have hW0 : 0 < W := by linarith
  have hL : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  have hpow := smallStageClose_pow_mul_exp_le L ha ht.le
  have hc' : c₀ ≠ 0 := hc.ne'
  have hδ' : δ ≠ 0 := hδ.ne'
  have hW' : W ≠ 0 := hW0.ne'
  have ht' : t ≠ 0 := ht.ne'
  have hL' : (L : ℝ) + 1 ≠ 0 := hL.ne'
  have heq : K * Real.exp (-(a * t)) / ((c₀ * δ / (W * t)) / ((L : ℝ) + 1)) ^ L =
      K * ((L : ℝ) + 1) ^ L * c₀⁻¹ ^ L * δ⁻¹ ^ L * W ^ L * (t ^ L * Real.exp (-(a * t))) := by
    simp only [div_div, div_pow, mul_pow, inv_pow, div_div_eq_mul_div]
    first
      | (field_simp; ring1)
      | (field_simp; done)
  rw [heq]
  have hK' : 0 ≤ K * ((L : ℝ) + 1) ^ L * c₀⁻¹ ^ L * δ⁻¹ ^ L * W ^ L := by positivity
  have hmul := mul_le_mul_of_nonneg_left hpow hK'
  calc K * ((L : ℝ) + 1) ^ L * c₀⁻¹ ^ L * δ⁻¹ ^ L * W ^ L * (t ^ L * Real.exp (-(a * t)))
      ≤ K * ((L : ℝ) + 1) ^ L * c₀⁻¹ ^ L * δ⁻¹ ^ L * W ^ L *
          ((Nat.factorial L : ℝ) * (2 / a) ^ L * Real.exp (-(a / 2 * t))) := hmul
    _ = K * ((L : ℝ) + 1) ^ L * c₀⁻¹ ^ L * ((Nat.factorial L : ℝ) * (2 / a) ^ L) * δ⁻¹ ^ L * W ^ L *
          Real.exp (-(a / 2 * t)) := by ring

/-- A point whose inverse ratio is within `‖h₀‖/8` of a transverse sector point `h₀` of bin size, with slots below
`7/4` of the slot radius over the doubled chart ball, lies in the joint wide stage-false room; its inverse ratio is in
the transverse cone and comparable to `h₀`. Source: `08-mixed.tex:529–570,664–675,728–733`. -/
private theorem smallStage_good {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (G : MixedTreeCoefficients S) (κ : MixedSmallConstants g G) (ν : ℝ) (p : ℤ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (w : ComplexSpace n) (pt : MixedCoefficientPoint S) (h₀ : ℂ)
    (hden : 0 < mixedRateDenominator S)
    (hw : w ∈ (fastChartData A).ordinaryDomain)
    (hwb : w ∈ Metric.closedBall (fun j => (b j : ℂ)) (2 * κ.radius))
    (hpt : pt ∈ mixedSmallCoefficientRoom G (64 * mixedContourBase (mixedRoomData S)))
    (hz : ∀ t, ‖z t‖ ≤ 7 / 4 * κ.slot)
    (htr : 3 * ‖h₀‖ / 4 < |h₀.im|) (hre : -‖h₀‖ / 4 ≤ h₀.re) (hρ : ‖h₀‖ ≤ smallPoleInverseRadius S ν)
    (hhi : ‖h₀‖ ≤ 16 * (2 : ℝ) ^ (-p) /
      ((g.leadingCoeff 0 / g.leadingCoeff 1) * Real.exp (-3 * κ.backgroundBound)))
    (hclose : ‖smallInverseRatio g (fastExtension D) (z, w) - h₀‖ ≤ ‖h₀‖ / 8) :
    ((z, w), pt) ∈ smallJointWideRoom G g (fastChartData A) κ.cutoff κ.slot ν false p ∧
      smallInverseRatio g (fastExtension D) (z, w) ∈ mixedSmallTransverse ∧
      7 / 8 * ‖h₀‖ ≤ ‖smallInverseRatio g (fastExtension D) (z, w)‖ ∧
      ‖smallInverseRatio g (fastExtension D) (z, w)‖ ≤ 9 / 8 * ‖h₀‖ := by
  set E := fastExtension D with hE
  set h := smallInverseRatio g E (z, w) with hhdef
  obtain ⟨h1, h2, h3, h4, h5⟩ := smallStage_transfer htr hre hclose
  have hslot := κ.slot_pos
  have hslotle := κ.slot_le
  have hcut := κ.cutoff_pos
  obtain ⟨_, _, hU⟩ := smallStage_ratioUnit_ball g κ w hwb
  have hUpos : 0 < ‖g.ratioUnit E w‖ := lt_of_lt_of_le (by positivity) hU
  have hU0 : g.ratioUnit E w ≠ 0 := norm_pos_iff.mp hUpos
  have hθ : ∀ c : Fin 2, ‖smallTheta g c z‖ ≤ 7 / 32 := by
    intro c
    have := smallStage_theta_le g κ c z hz
    calc ‖smallTheta g c z‖ ≤ 7 / 4 * κ.slot / (8 * κ.slot) := this
      _ = 7 / 32 := by field_simp; ring
  have hone : ∀ c : Fin 2, 1 + smallTheta g c z ≠ 0 := by
    intro c h0
    have e : smallTheta g c z = -1 := by linear_combination h0
    have := hθ c
    rw [e, norm_neg, norm_one] at this
    norm_num at this
  -- the retained radius
  have hcneg := smallStage_negativeSlopeConstant_one_le S
  have hretpos : 0 < mixedRetainedRadius S := by
    unfold mixedRetainedRadius; positivity
  have hret : mixedRetainedRadius S ≤ 1 / 8 := by
    unfold mixedRetainedRadius
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hσ : (0 : ℝ) ≤ (mixedSmallSlopeShift S ν : ℝ) := Nat.cast_nonneg _
  have hρdef : smallPoleInverseRadius S ν * (8 * (1 + (mixedSmallSlopeShift S ν : ℝ))) =
      mixedRetainedRadius S := by
    unfold smallPoleInverseRadius
    field_simp
  have hhρ : ‖h‖ * (8 * (1 + (mixedSmallSlopeShift S ν : ℝ))) ≤ 9 / 8 * mixedRetainedRadius S := by
    rw [← hρdef]
    have : ‖h‖ ≤ 9 / 8 * smallPoleInverseRadius S ν := h4.trans (by linarith)
    nlinarith
  have hhret : ‖h‖ < mixedRetainedRadius S := by nlinarith
  have hh1 : ‖h‖ < 1 := by linarith
  -- the budget
  have hq : (1 : ℝ) ≤ (mixedRateDenominator S : ℝ) := by exact_mod_cast hden
  set R := g.leadingCoeff 0 / g.leadingCoeff 1 * Real.exp (-3 * κ.backgroundBound) with hRdef
  have hRpos : 0 < R := mul_pos (div_pos (g.leading_pos 0) (g.leading_pos 1)) (Real.exp_pos _)
  have hcutR : 4096 * κ.cutoff ≤ R := κ.cutoff_small
  have hpow : (2 : ℝ) ^ p * (2 : ℝ) ^ (-p) = 1 := by
    rw [zpow_neg, mul_inv_cancel₀ (by positivity)]
  have hfc : ((fastCutoff κ.cutoff p : ℕ) : ℝ) ≤ κ.cutoff * (2 : ℝ) ^ p + 1 := by
    unfold fastCutoff
    push_cast
    have := Nat.floor_le (show 0 ≤ κ.cutoff * (2 : ℝ) ^ p by positivity)
    linarith
  have hbud1 : 4 * (κ.cutoff * (2 : ℝ) ^ p) * ‖h‖ ≤ 72 / 4096 := by
    have hh' : ‖h‖ ≤ 9 / 8 * (16 * (2 : ℝ) ^ (-p) / R) := h4.trans (by linarith)
    have e : 4 * (κ.cutoff * (2 : ℝ) ^ p) * (9 / 8 * (16 * (2 : ℝ) ^ (-p) / R)) =
        72 * κ.cutoff / R * ((2 : ℝ) ^ p * (2 : ℝ) ^ (-p)) := by ring
    have hle : 72 * κ.cutoff / R ≤ 72 / 4096 := by
      rw [div_le_div_iff₀ hRpos (by norm_num)]
      linarith
    calc 4 * (κ.cutoff * (2 : ℝ) ^ p) * ‖h‖ ≤ 4 * (κ.cutoff * (2 : ℝ) ^ p) * (9 / 8 * (16 * (2 : ℝ) ^ (-p) / R)) :=
          mul_le_mul_of_nonneg_left hh' (by positivity)
      _ = 72 * κ.cutoff / R := by rw [e, hpow, mul_one]
      _ ≤ 72 / 4096 := hle
  have hbud2 : 4 * (1 + (mixedSmallSlopeShift S ν : ℝ)) * ‖h‖ ≤ 9 / 128 := by
    nlinarith
  have hbudget : 4 * (((fastCutoff κ.cutoff p : ℕ) : ℝ) + (mixedSmallSlopeShift S ν : ℝ)) * ‖h‖ <
      (mixedRateDenominator S : ℝ) := by
    have : 4 * (((fastCutoff κ.cutoff p : ℕ) : ℝ) + (mixedSmallSlopeShift S ν : ℝ)) * ‖h‖ ≤
        4 * (κ.cutoff * (2 : ℝ) ^ p) * ‖h‖ + 4 * (1 + (mixedSmallSlopeShift S ν : ℝ)) * ‖h‖ := by
      nlinarith [norm_nonneg h]
    linarith
  -- admissibility
  have him0 : h.im ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at h1
    linarith [norm_nonneg h]
  have hadm : (smallPoleLattices S ν).Admissible ((fastPoleRatio g E).value (z, w)) := by
    rw [smallStage_value_eq_inv]
    apply smallStage_admissible_of_im
    rw [Complex.inv_im]
    have hns : 0 < Complex.normSq h := Complex.normSq_pos.mpr h5
    exact div_ne_zero (neg_ne_zero.mpr him0) hns.ne'
  have hinv : z (fastPoleRatio g E).inverseSlot ≠ 0 := by
    intro h0
    apply h5
    rw [hhdef, smallStage_inverseRatio_eq]
    simp [h0]
  refine ⟨⟨hw, hpt, fun t => lt_of_le_of_lt (hz t) (by linarith), ?_, ?_, fun _ => ⟨hinv, hhret, h2, hbudget, hadm⟩,
    by linarith⟩, ⟨hh1, h1⟩, h3, h4⟩
  · rw [smallStage_numerator_eq g E (z, w)]
    exact mul_ne_zero hU0 (hone 0)
  · rw [smallStage_denominator_eq g E (z, w)]
    exact hone 1

private theorem smallStage_jet_analytic_on
    {U : Set (((ℂ × ℂ) × MixedCoefficientPoint S))} (hU : IsOpen U)
    (f : ((ℂ × ℂ) × MixedCoefficientPoint S) → ℂ)
    (hf : AnalyticOnNhd ℂ f U) (word : List (Fin a)) :
    AnalyticOnNhd ℂ (mixedOutputJet C f word) U := by
  have h := analyticOnNhd_mixedOutputJet_param (X := Unit) C word (F := fun q => f q.2)
    (U := Set.univ ×ˢ U) (isOpen_univ.prod hU) (fun q hq => (hf q.2 hq.2).comp analyticAt_snd)
  intro x hx
  have hmap : AnalyticAt ℂ (fun v : (ℂ × ℂ) × MixedCoefficientPoint S => (((), v) : Unit × _)) x :=
    analyticAt_const.prod analyticAt_id
  exact (h ((), x) ⟨trivial, hx⟩).comp hmap

private theorem smallStage_jet_sub_on
    {U : Set (((ℂ × ℂ) × MixedCoefficientPoint S))} (hU : IsOpen U)
    (f g : ((ℂ × ℂ) × MixedCoefficientPoint S) → ℂ)
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (word : List (Fin a)) :
    ∀ x ∈ U, mixedOutputJet C (fun y => f y - g y) word x =
      mixedOutputJet C f word x - mixedOutputJet C g word x := by
  induction word with
  | nil => intro x hx; rfl
  | cons j rest ih =>
      have hF : AnalyticOnNhd ℂ (mixedOutputJet C (fun y => f y - g y) rest) U :=
        smallStage_jet_analytic_on hU _ (hf.sub hg) rest
      have hG : AnalyticOnNhd ℂ (mixedOutputJet C f rest) U :=
        smallStage_jet_analytic_on hU f hf rest
      have hH : AnalyticOnNhd ℂ (mixedOutputJet C g rest) U :=
        smallStage_jet_analytic_on hU g hg rest
      intro x hx
      let F := mixedOutputJet C (fun y => f y - g y) rest
      let G := mixedOutputJet C f rest
      let H := mixedOutputJet C g rest
      have hnear : F =ᶠ[nhds x] (fun y => G y - H y) := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact ih y hy
      have hright : HasFDerivAt (fun y => G y - H y)
          (fderiv ℂ G x - fderiv ℂ H x) x :=
        ((hG x hx).differentiableAt.hasFDerivAt).sub (hH x hx).differentiableAt.hasFDerivAt
      have hleft := hright.congr_of_eventuallyEq hnear
      have hderiv : fderiv ℂ F x = fderiv ℂ G x - fderiv ℂ H x := hleft.fderiv
      let e := mixedDirection (C.layout (Pi.single j 1))
      change fderiv ℂ F x e = fderiv ℂ G x e - fderiv ℂ H x e
      rw [hderiv]
      simp

/-- `(1/2)^N ≤ exp (-(x log 2))` when `x ≤ N`. -/
private theorem smallStage_half_pow_le (N : ℕ) {x : ℝ} (hx : x ≤ N) :
    (1 / 2 : ℝ) ^ N ≤ Real.exp (-(x * Real.log 2)) := by
  have h1 : (1 / 2 : ℝ) ^ N = Real.exp (-((N : ℝ) * Real.log 2)) := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow, ← Real.exp_log (by positivity : (0 : ℝ) < 2 ^ N),
      ← Real.exp_neg, Real.log_pow]
  rw [h1]
  apply Real.exp_le_exp.mpr
  have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  nlinarith

set_option maxHeartbeats 4000000 in
/-- The word-jet stage difference at a point near a transverse sector point `h₀` of bin size: off the small bins it is
the Cauchy transfer of the base-level comparison (`smallStage_baseValue_diff_bound`) on the shift ball; on the finitely
many small bins both word jets are bounded. Source: `08-mixed.tex:707–768,1130–1135,1166–1183`. -/
private theorem smallStage_wordDiff {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (G : MixedTreeCoefficients S) (I : MixedSmallInputs G) (κ : MixedSmallConstants g G)
    (aword : List (Fin a)) (ν : ℝ) (hν : 0 ≤ ν) (hcharge : ν ∈ smallChargeSet S) :
    ∃ (K₂ a₂ : ℝ), 0 ≤ K₂ ∧ 0 < a₂ ∧ ∀ (p : ℤ)
      (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) (h₀ : ℂ),
      y.2 ∈ (fastChartData A).ordinaryDomain →
      y.2 ∈ Metric.ball (fun j => (b j : ℂ)) (2 * κ.radius) →
      (∀ t, ‖y.1 t‖ ≤ 3 / 2 * κ.slot) →
      ‖y.1 (fastPoleRatio g (fastExtension D)).inverseSlot‖ ≤ 8 * (2 : ℝ) ^ (-p) →
      3 * ‖h₀‖ / 4 < |h₀.im| → -‖h₀‖ / 4 ≤ h₀.re → ‖h₀‖ ≤ smallPoleInverseRadius S ν →
      (2 : ℝ) ^ (-p) / 4 * (7 / 8) /
          ((g.leadingCoeff 0 / g.leadingCoeff 1) * Real.exp (3 * κ.backgroundBound) * (9 / 8)) ≤ ‖h₀‖ →
      ‖h₀‖ ≤ 16 * (2 : ℝ) ^ (-p) /
          ((g.leadingCoeff 0 / g.leadingCoeff 1) * Real.exp (-3 * κ.backgroundBound)) →
      ‖smallInverseRatio g (fastExtension D) y - h₀‖ ≤ ‖h₀‖ / 16 →
      y ∈ smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν false p ∧
      ‖smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν false p y -
          smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν true p y‖ ≤
        K₂ * Real.exp (-(a₂ * 2 ^ p)) := by
  classical
  set β := mixedContourBase (mixedRoomData S) with hβdef
  have hβ : 0 < β := lt_of_lt_of_le (by norm_num) (one_le_mixedContourBase (mixedRoomData S))
  have hslot := κ.slot_pos
  have hslotle := κ.slot_le
  have hcut := κ.cutoff_pos
  have hgev := κ.gevrey_pos
  have hden := I.costs.denominator_positive
  set R0 := g.leadingCoeff 0 / g.leadingCoeff 1 with hR0
  have hR0 : 0 < R0 := div_pos (g.leading_pos 0) (g.leading_pos 1)
  set Bb := κ.backgroundBound with hBb
  set cL : ℝ := 1 / 4 * (7 / 8) / (R0 * Real.exp (3 * Bb) * (9 / 8)) with hcL
  set cH : ℝ := 16 / (R0 * Real.exp (-3 * Bb)) with hcH
  have hcL0 : 0 < cL := by positivity
  have hcH0 : 0 < cH := by positivity
  set gsr := geometricGevreySmallRadius (mixedSmallRatioRadius S) with hgsr
  have hratioR : 0 < mixedSmallRatioRadius S := by
    unfold mixedSmallRatioRadius mixedMassSlopeConstant
    have : (0 : ℝ) < min 1 (1 / (mixedRateDenominator S : ℝ)) :=
      lt_min one_pos (div_pos one_pos (by exact_mod_cast hden))
    positivity
  have hgsr0 : 0 < gsr := by
    unfold geometricGevreySmallRadius at hgsr
    rw [hgsr]
    exact lt_min one_pos (by positivity)
  set gcut := geometricGevreyCutoff (mixedSmallRatioRadius S) G.ratio with hgcut
  have hlogr : 0 < -Real.log G.ratio := by
    have := Real.log_neg G.ratio_positive G.ratio_small
    linarith
  have hgcut0 : 0 ≤ gcut := by
    rw [hgcut]; unfold geometricGevreyCutoff
    exact le_min zero_le_one (by positivity)
  set T₁ : ℝ := 9 / 4 * cH / gsr with hT₁
  set eps : ℝ := 7 / 8 * cL * κ.gevrey with heps
  have heps0 : 0 < eps := by positivity
  set rate := geometricGevreyBudgetRate (mixedSmallRatioRadius S) G.ratio eps with hrate
  have hrate0 : 0 < rate := by
    rw [hrate]; unfold geometricGevreyBudgetRate
    exact lt_min (mul_pos heps0 (Real.log_pos (by norm_num))) (by positivity)
  set a₂ : ℝ := min (κ.cutoff * Real.log 2) (rate / (9 / 8 * cH)) with ha₂
  have ha₂0 : 0 < a₂ := lt_min (mul_pos hcut (Real.log_pos (by norm_num))) (by positivity)
  set cY := mixedSmallActualScale S ν * ∑' T : OrderedMixedTree S,
      G.majorant T / (T.eventCount.factorial : ℝ) with hcY
  set gB := geometricGevreyBound (mixedSmallGevreyData G (64 * β) I.disks I.actual ν) with hgB
  obtain ⟨Ks, hKs0, hKs⟩ := smallSlotShift_sub_le g ν
  obtain ⟨Kp, hKp0, hKp⟩ := smallClockPrefactor_sum_le g ν
  obtain ⟨MF, hMF0, hMF⟩ := smallStage_falseBase_bound g (fastExtension D) G I.actual ν hν
  obtain ⟨MT, hMT0, hMT⟩ := smallValue_true_uniform_bound g G I κ aword ν hν
  obtain ⟨K₀, hK₀0, hjet⟩ := norm_mixedOutputJet_le C aword
  set rpt : ℝ := min G.amplitude (min G.inputRadius G.parameterRadius) / (64 * β) with hrpt
  have hrpt0 : 0 < rpt := by
    have := G.amplitude_positive; have := G.input_positive; have := G.parameter_positive
    positivity
  set r : ℝ := min (1 / 2) (min rpt (1 / (64 * (Ks + 1)))) with hr
  have hr0 : 0 < r := lt_min (by norm_num) (lt_min hrpt0 (by positivity))
  have hr1 : r ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hrpt' : r ≤ rpt := (min_le_right _ _).trans (min_le_left _ _)
  have hKsr : Ks * r ≤ 1 / 64 := by
    have h1 : r ≤ 1 / (64 * (Ks + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : Ks * r ≤ (Ks + 1) * r := by nlinarith
    calc Ks * r ≤ (Ks + 1) * r := h2
      _ ≤ (Ks + 1) * (1 / (64 * (Ks + 1))) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = 1 / 64 := by field_simp
  set L := aword.length
  set K₂ : ℝ := K₀ * (Kp * (|cY| + |gB|)) / r ^ L + (K₀ * MF / r ^ L + MT) * Real.exp (a₂ * T₁) with hK₂
  have hK₂0 : 0 ≤ K₂ := by positivity
  refine ⟨K₂, a₂, hK₂0, ha₂0, ?_⟩
  intro p y h₀ hy2 hyb hyz hyinv htr hre hρ hlo hhi hclose
  have hTp : (0 : ℝ) < 2 ^ p := by positivity
  have hpow : (2 : ℝ) ^ p * (2 : ℝ) ^ (-p) = 1 := by
    rw [zpow_neg, mul_inv_cancel₀ hTp.ne']
  have hTm : (0 : ℝ) < 2 ^ (-p) := by positivity
  have hlo' : cL * (2 : ℝ) ^ (-p) ≤ ‖h₀‖ := by
    have e : (2 : ℝ) ^ (-p) / 4 * (7 / 8) / (R0 * Real.exp (3 * Bb) * (9 / 8)) = cL * (2 : ℝ) ^ (-p) := by
      rw [hcL]; ring
    rw [← e]; exact hlo
  have hhi' : ‖h₀‖ ≤ cH * (2 : ℝ) ^ (-p) := by
    have e : 16 * (2 : ℝ) ^ (-p) / (R0 * Real.exp (-3 * Bb)) = cH * (2 : ℝ) ^ (-p) := by
      rw [hcH]; ring
    rw [← e]; exact hhi
  have hybc : y.2 ∈ Metric.closedBall (fun j => (b j : ℂ)) (2 * κ.radius) := Metric.ball_subset_closedBall hyb
  obtain ⟨hUlo, _, hU4096⟩ := smallStage_ratioUnit_ball g κ y.2 hybc
  have hUpos : 0 < ‖g.ratioUnit (fastExtension D) y.2‖ := lt_of_lt_of_le (by positivity) hU4096
  have hU0 : g.ratioUnit (fastExtension D) y.2 ≠ 0 := norm_pos_iff.mp hUpos
  have hcover : fastCoefficientPoint (fastChartData A) y.2 ∈ smallCoefficientRoom G := κ.coefficient_cover y.2 hyb
  -- facts at the shifted points
  have hθy : ∀ c : Fin 2, ‖smallTheta g c y.1‖ ≤ 3 / 16 := by
    intro c
    have := smallStage_theta_le g κ c y.1 hyz
    calc ‖smallTheta g c y.1‖ ≤ 3 / 2 * κ.slot / (8 * κ.slot) := this
      _ = 3 / 16 := by field_simp; ring
  have hshiftpt : ∀ v : (ℂ × ℂ) × MixedCoefficientPoint S, ‖v‖ < r →
      (∀ t, ‖smallSlotShift g ν v.1 y.1 t‖ ≤ 7 / 4 * κ.slot) ∧
      (∀ c : Fin 2, ‖smallTheta g c (smallSlotShift g ν v.1 y.1)‖ ≤ 1 / 2) ∧
      fastCoefficientPoint (fastChartData A) y.2 + v.2 ∈ mixedSmallCoefficientRoom G (64 * β) ∧
      ‖smallInverseRatio g (fastExtension D) (smallSlotShift g ν v.1 y.1, y.2) - h₀‖ ≤ ‖h₀‖ / 8 ∧
      ‖fastSlotAt g (smallSlotShift g ν v.1 y.1) .shift trivial‖ < 1 / 2 := by
    intro v hv
    set zQ := smallSlotShift g ν v.1 y.1 with hzQ
    have hv1 : ‖v.1‖ ≤ r := (norm_fst_le v).trans hv.le
    have hv2 : ‖v.2‖ < rpt := ((norm_snd_le v).trans_lt hv).trans_le hrpt'
    have hmove : ∀ t, ‖zQ t - y.1 t‖ ≤ 3 / 128 * κ.slot := by
      intro t
      have := hKs r (3 / 2 * κ.slot) hr0.le hr1 (by positivity) v.1 y.1 hv1 hyz t
      calc ‖zQ t - y.1 t‖ ≤ Ks * r * (3 / 2 * κ.slot) := this
        _ ≤ 1 / 64 * (3 / 2 * κ.slot) := mul_le_mul_of_nonneg_right hKsr (by positivity)
        _ = 3 / 128 * κ.slot := by ring
    have hzQb : ∀ t, ‖zQ t‖ ≤ 7 / 4 * κ.slot := by
      intro t
      have h1 := norm_le_norm_add_norm_sub' (zQ t) (y.1 t)
      have h2 := hyz t
      have h3 := hmove t
      linarith
    have hθQ : ∀ c : Fin 2, ‖smallTheta g c zQ‖ ≤ 1 / 2 := by
      intro c
      have := smallStage_theta_le g κ c zQ hzQb
      calc ‖smallTheta g c zQ‖ ≤ 7 / 4 * κ.slot / (8 * κ.slot) := this
        _ = 7 / 32 := by field_simp; ring
        _ ≤ 1 / 2 := by norm_num
    have hθd : ∀ c : Fin 2, ‖(1 + smallTheta g c zQ) - (1 + smallTheta g c y.1)‖ ≤ 3 / 1024 := by
      intro c
      have := smallStage_theta_sub_le g κ c zQ y.1 hmove
      rw [add_sub_add_left_eq_sub]
      calc ‖smallTheta g c zQ - smallTheta g c y.1‖ ≤ 3 / 128 * κ.slot / (8 * κ.slot) := this
        _ = 3 / 1024 := by field_simp; ring
    have hθ1 : ∀ c : Fin 2, 1 / 2 ≤ ‖1 + smallTheta g c y.1‖ := by
      intro c
      have h1 := norm_sub_norm_le (1 : ℂ) (-(smallTheta g c y.1))
      rw [norm_one, norm_neg, sub_neg_eq_add] at h1
      linarith [hθy c]
    have hpert := smallStage_quotient_perturb (a := y.1 (fastPoleRatio g (fastExtension D)).inverseSlot)
      (a' := y.1 (fastPoleRatio g (fastExtension D)).inverseSlot) (u := g.ratioUnit (fastExtension D) y.2) (u' := g.ratioUnit (fastExtension D) y.2)
      (b := 1 + smallTheta g 1 y.1) (b' := 1 + smallTheta g 1 zQ)
      (c := 1 + smallTheta g 0 y.1) (c' := 1 + smallTheta g 0 zQ) (η := 3 / 1024) (by norm_num) (by norm_num)
      (by simp) (by simp) (hθd 1) (hθd 0) (hθ1 1) (hθ1 0) hU0
    have hinvQ : zQ (fastPoleRatio g (fastExtension D)).inverseSlot = y.1 (fastPoleRatio g (fastExtension D)).inverseSlot :=
      smallStage_slotShift_inverse g (fastExtension D) ν v.1 y.1
    have hhQ : smallInverseRatio g (fastExtension D) (zQ, y.2) = y.1 (fastPoleRatio g (fastExtension D)).inverseSlot *
        (1 + smallTheta g 1 zQ) / (g.ratioUnit (fastExtension D) y.2 * (1 + smallTheta g 0 zQ)) := by
      rw [smallStage_inverseRatio_eq]
      simp only
      rw [hinvQ]
    have hhy : smallInverseRatio g (fastExtension D) y = y.1 (fastPoleRatio g (fastExtension D)).inverseSlot *
        (1 + smallTheta g 1 y.1) / (g.ratioUnit (fastExtension D) y.2 * (1 + smallTheta g 0 y.1)) :=
      smallStage_inverseRatio_eq g (fastExtension D) y
    rw [← hhQ, ← hhy] at hpert
    have hny : ‖smallInverseRatio g (fastExtension D) y‖ ≤ 17 / 16 * ‖h₀‖ := by
      have := norm_le_norm_add_norm_sub' (smallInverseRatio g (fastExtension D) y) h₀
      linarith
    refine ⟨hzQb, hθQ, smallStage_coefficientRoom_add G hcover hv2, ?_, ?_⟩
    swap
    · change ‖zQ (fastSlotEquiv g ⟨.shift, trivial⟩)‖ < 1 / 2
      have := hzQb (fastSlotEquiv g ⟨.shift, trivial⟩)
      nlinarith
    have htri := norm_sub_le_norm_sub_add_norm_sub (smallInverseRatio g (fastExtension D) (zQ, y.2)) (smallInverseRatio g (fastExtension D) y) h₀
    have : 16 * (3 / 1024 : ℝ) * ‖smallInverseRatio g (fastExtension D) y‖ ≤ ‖h₀‖ / 16 := by
      nlinarith [norm_nonneg h₀]
    linarith
  -- membership of the shifted points in the joint wide rooms
  have hgoodQ : ∀ v : (ℂ × ℂ) × MixedCoefficientPoint S, ‖v‖ < r →
      ((smallSlotShift g ν v.1 y.1, y.2), fastCoefficientPoint (fastChartData A) y.2 + v.2) ∈
          smallJointWideRoom G g (fastChartData A) κ.cutoff κ.slot ν false p ∧
        smallInverseRatio g (fastExtension D) (smallSlotShift g ν v.1 y.1, y.2) ∈ mixedSmallTransverse ∧
        7 / 8 * ‖h₀‖ ≤ ‖smallInverseRatio g (fastExtension D) (smallSlotShift g ν v.1 y.1, y.2)‖ ∧
        ‖smallInverseRatio g (fastExtension D) (smallSlotShift g ν v.1 y.1, y.2)‖ ≤ 9 / 8 * ‖h₀‖ := by
    intro v hv
    obtain ⟨hz, _, hpt, hcl, _⟩ := hshiftpt v hv
    exact smallStage_good g G κ ν p _ y.2 _ h₀ hden hy2 hybc hpt hz htr hre hρ hhi hcl
  have hwideT : ∀ q, q ∈ smallJointWideRoom G g (fastChartData A) κ.cutoff κ.slot ν false p →
      q ∈ smallJointWideRoom G g (fastChartData A) κ.cutoff κ.slot ν true p := by
    intro q hq
    obtain ⟨h1, h2, h3, h4, h5, _, h7⟩ := hq
    exact ⟨h1, h2, h3, h4, h5, fun h => absurd h (by decide), h7⟩
  have hroom : y ∈ smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν false p := by
    have hpt0 := smallStage_coefficientRoom_add G hcover (q := 0) (by simpa using hrpt0)
    rw [add_zero] at hpt0
    exact (smallStage_good g G κ ν p y.1 y.2 _ h₀ hden hy2 hybc hpt0 (fun t => (hyz t).trans (by linarith : 3 / 2 * κ.slot ≤ 7 / 4 * κ.slot)) htr hre
      hρ hhi (hclose.trans (by linarith [norm_nonneg h₀]))).1
  have hanaS : ∀ s : Bool, ∀ v : (ℂ × ℂ) × MixedCoefficientPoint S,
      ((smallSlotShift g ν v.1 y.1, y.2), fastCoefficientPoint (fastChartData A) y.2 + v.2) ∈
        smallJointWideRoom G g (fastChartData A) κ.cutoff κ.slot ν s p →
      AnalyticAt ℂ (smallValueShift g (fastChartData A) κ.cutoff κ.gevrey ν s p y) v := by
    intro s v hv
    have h1 := smallBaseValueAt_analyticOnNhd_joint G g I κ (fastChartData A) ν s p _ hv
    have h2 := smallValue_shiftPoint_analyticAt g (fastChartData A) ν (q := (y, v)) hy2
    have h3 : AnalyticAt ℂ (fun v' : (ℂ × ℂ) × MixedCoefficientPoint S => (y, v')) v :=
      analyticAt_const.prod analyticAt_id
    exact (h1.comp_of_eq h2 rfl).comp h3
  have hanaF : AnalyticOnNhd ℂ (smallValueShift g (fastChartData A) κ.cutoff κ.gevrey ν false p y)
      (Metric.ball 0 r) :=
    fun v hv => hanaS false v (hgoodQ v (mem_ball_zero_iff.mp hv)).1
  have hanaT : AnalyticOnNhd ℂ (smallValueShift g (fastChartData A) κ.cutoff κ.gevrey ν true p y)
      (Metric.ball 0 r) :=
    fun v hv => hanaS true v (hwideT _ (hgoodQ v (mem_ball_zero_iff.mp hv)).1)
  refine ⟨hroom, ?_⟩
  have hvalF : smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν false p y =
      mixedOutputJet C (smallValueShift g (fastChartData A) κ.cutoff κ.gevrey ν false p y) aword 0 := rfl
  have hvalT : smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν true p y =
      mixedOutputJet C (smallValueShift g (fastChartData A) κ.cutoff κ.gevrey ν true p y) aword 0 := rfl
  have hKfirst : 0 ≤ (K₀ * MF / r ^ L + MT) * Real.exp (a₂ * T₁) := by positivity
  by_cases hbin : T₁ ≤ (2 : ℝ) ^ p
  · -- large bins: the base comparison on the shift ball
    have hsub := smallStage_jet_sub_on (C := C) Metric.isOpen_ball _ _ hanaF hanaT aword 0
      (Metric.mem_ball_self hr0)
    rw [hvalF, hvalT, ← hsub]
    have hbd : ∀ v ∈ Metric.ball (0 : (ℂ × ℂ) × MixedCoefficientPoint S) r,
        ‖smallValueShift g (fastChartData A) κ.cutoff κ.gevrey ν false p y v -
          smallValueShift g (fastChartData A) κ.cutoff κ.gevrey ν true p y v‖ ≤
          Kp * (|cY| + |gB|) * Real.exp (-(a₂ * 2 ^ p)) := by
      intro v hv
      have hv' := mem_ball_zero_iff.mp hv
      obtain ⟨hzQ, hθQ, hpt, _, hshift⟩ := hshiftpt v hv'
      obtain ⟨_, htrQ, hloQ, hhiQ⟩ := hgoodQ v hv'
      set zQ := smallSlotShift g ν v.1 y.1 with hzQdef
      set hQ := smallInverseRatio g (fastExtension D) (zQ, y.2) with hhQdef
      have hl : 7 / 8 * cL * (2 : ℝ) ^ (-p) ≤ ‖hQ‖ := by nlinarith
      have hQpos : 0 < ‖hQ‖ := lt_of_lt_of_le (by positivity) hl
      have hhQup : ‖hQ‖ ≤ 9 / 8 * cH * (2 : ℝ) ^ (-p) := by nlinarith
      have hm2 : (2 : ℝ) ^ (-p) ≤ gsr / (9 / 4 * cH) := by
        rw [zpow_neg, inv_le_comm₀ hTp (by positivity), inv_div]
        exact hbin
      have hsmall : ‖hQ‖ < gsr := by
        calc ‖hQ‖ ≤ 9 / 8 * cH * (2 : ℝ) ^ (-p) := hhQup
          _ ≤ 9 / 8 * cH * (gsr / (9 / 4 * cH)) := mul_le_mul_of_nonneg_left hm2 (by positivity)
          _ = gsr / 2 := by field_simp; ring
          _ < gsr := by linarith
      have hJ1 : eps / ‖hQ‖ ≤ ((fastGevreyDegree κ.gevrey p + 1 : ℕ) : ℝ) := by
        have h1 : eps / ‖hQ‖ ≤ κ.gevrey * (2 : ℝ) ^ p := by
          rw [div_le_iff₀ hQpos]
          calc eps = 7 / 8 * cL * κ.gevrey * ((2 : ℝ) ^ p * (2 : ℝ) ^ (-p)) := by rw [hpow, mul_one]
            _ = κ.gevrey * (2 : ℝ) ^ p * (7 / 8 * cL * (2 : ℝ) ^ (-p)) := by ring
            _ ≤ κ.gevrey * (2 : ℝ) ^ p * ‖hQ‖ := mul_le_mul_of_nonneg_left hl (by positivity)
        have h2 : κ.gevrey * (2 : ℝ) ^ p ≤ ((fastGevreyDegree κ.gevrey p + 1 : ℕ) : ℝ) := by
          unfold fastGevreyDegree
          push_cast
          exact (Nat.lt_floor_add_one _).le
        linarith
      have hgs := κ.gevrey_small
      have h4 : 64 * κ.gevrey * Real.exp (3 * Bb) * Real.exp (-3 * Bb) ≤ R0 * gcut * Real.exp (-3 * Bb) :=
        mul_le_mul_of_nonneg_right hgs (Real.exp_pos _).le
      have h5 : 64 * κ.gevrey * Real.exp (3 * Bb) * Real.exp (-3 * Bb) = 64 * κ.gevrey := by
        rw [mul_assoc, ← Real.exp_add]
        ring_nf
        simp
      have hkey : 18 * κ.gevrey ≤ gcut * (R0 * Real.exp (-3 * Bb)) := by nlinarith
      have hcHg : 9 / 8 * cH * κ.gevrey ≤ gcut := by
        have e : 9 / 8 * cH * κ.gevrey = 18 * κ.gevrey / (R0 * Real.exp (-3 * Bb)) := by
          rw [hcH]; field_simp; ring
        rw [e, div_le_iff₀ (by positivity)]
        exact hkey
      have hJ2 : (fastGevreyDegree κ.gevrey p : ℝ) * ‖hQ‖ ≤ gcut := by
        have h1 : (fastGevreyDegree κ.gevrey p : ℝ) ≤ κ.gevrey * (2 : ℝ) ^ p := by
          unfold fastGevreyDegree
          exact Nat.floor_le (by positivity)
        calc (fastGevreyDegree κ.gevrey p : ℝ) * ‖hQ‖ ≤ κ.gevrey * (2 : ℝ) ^ p * (9 / 8 * cH * (2 : ℝ) ^ (-p)) :=
              mul_le_mul h1 hhQup (norm_nonneg _) (by positivity)
          _ = 9 / 8 * cH * κ.gevrey * ((2 : ℝ) ^ p * (2 : ℝ) ^ (-p)) := by ring
          _ = 9 / 8 * cH * κ.gevrey := by rw [hpow, mul_one]
          _ ≤ gcut := hcHg
      have hL4 := smallStage_baseValue_diff_bound g (fastExtension D) G I.disks I.actual κ.cutoff κ.gevrey ν hν
        hcharge p (zQ, y.2) (fastCoefficientPoint (fastChartData A) y.2 + v.2) eps heps0 hshift hpt htrQ hsmall
        hJ1 hJ2
      have hfx : smallValueShift g (fastChartData A) κ.cutoff κ.gevrey ν false p y v -
          smallValueShift g (fastChartData A) κ.cutoff κ.gevrey ν true p y v =
          smallBaseValueAt g (fastExtension D) κ.cutoff κ.gevrey ν false p (zQ, y.2)
              (fastCoefficientPoint (fastChartData A) y.2 + v.2) -
            smallBaseValueAt g (fastExtension D) κ.cutoff κ.gevrey ν true p (zQ, y.2)
              (fastCoefficientPoint (fastChartData A) y.2 + v.2) := rfl
      rw [hfx]
      refine hL4.trans ?_
      have hpre := hKp zQ (fun t => (hzQ t).trans (by nlinarith : 7 / 4 * κ.slot ≤ 1)) (hθQ 0) (hθQ 1)
      have hA : (1 / 2 : ℝ) ^ (fastCutoff κ.cutoff p) ≤ Real.exp (-(a₂ * 2 ^ p)) := by
        have hN : κ.cutoff * (2 : ℝ) ^ p ≤ (fastCutoff κ.cutoff p : ℝ) := by
          unfold fastCutoff
          push_cast
          exact (Nat.lt_floor_add_one _).le
        refine (smallStage_half_pow_le (fastCutoff κ.cutoff p) hN).trans (Real.exp_le_exp.mpr ?_)
        have : a₂ ≤ κ.cutoff * Real.log 2 := min_le_left _ _
        nlinarith
      have hB : Real.exp (-rate / ‖hQ‖) ≤ Real.exp (-(a₂ * 2 ^ p)) := by
        apply Real.exp_le_exp.mpr
        have ha : a₂ ≤ rate / (9 / 8 * cH) := min_le_right _ _
        have h1 : rate / (9 / 8 * cH) * (2 : ℝ) ^ p ≤ rate / ‖hQ‖ := by
          rw [le_div_iff₀ hQpos]
          calc rate / (9 / 8 * cH) * (2 : ℝ) ^ p * ‖hQ‖ ≤
                rate / (9 / 8 * cH) * (2 : ℝ) ^ p * (9 / 8 * cH * (2 : ℝ) ^ (-p)) :=
                mul_le_mul_of_nonneg_left hhQup (by positivity)
            _ = rate * ((2 : ℝ) ^ p * (2 : ℝ) ^ (-p)) := by field_simp
            _ = rate := by rw [hpow, mul_one]
        have h2 : a₂ * (2 : ℝ) ^ p ≤ rate / (9 / 8 * cH) * (2 : ℝ) ^ p :=
          mul_le_mul_of_nonneg_right ha hTp.le
        rw [neg_div]
        linarith
      have hX : cY * (1 / 2 : ℝ) ^ (fastCutoff κ.cutoff p) + gB * Real.exp (-rate / ‖hQ‖) ≤
          (|cY| + |gB|) * Real.exp (-(a₂ * 2 ^ p)) := by
        have e1 : cY * (1 / 2 : ℝ) ^ (fastCutoff κ.cutoff p) ≤ |cY| * Real.exp (-(a₂ * 2 ^ p)) := by
          calc cY * (1 / 2 : ℝ) ^ (fastCutoff κ.cutoff p) ≤ |cY| * (1 / 2 : ℝ) ^ (fastCutoff κ.cutoff p) :=
                mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
            _ ≤ |cY| * Real.exp (-(a₂ * 2 ^ p)) := mul_le_mul_of_nonneg_left hA (abs_nonneg _)
        have e2 : gB * Real.exp (-rate / ‖hQ‖) ≤ |gB| * Real.exp (-(a₂ * 2 ^ p)) := by
          calc gB * Real.exp (-rate / ‖hQ‖) ≤ |gB| * Real.exp (-rate / ‖hQ‖) :=
                mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
            _ ≤ |gB| * Real.exp (-(a₂ * 2 ^ p)) := mul_le_mul_of_nonneg_left hB (abs_nonneg _)
        linarith
      have hnn : 0 ≤ ‖smallChargeFactor g ν zQ‖ *
          ∑ l ∈ Finset.range (mixedSmallClusterBound S ν), ‖smallClockPrefactor g ν l zQ‖ := by positivity
      calc ‖smallChargeFactor g ν zQ‖ *
            (∑ l ∈ Finset.range (mixedSmallClusterBound S ν), ‖smallClockPrefactor g ν l zQ‖) *
            (cY * (1 / 2 : ℝ) ^ (fastCutoff κ.cutoff p) + gB * Real.exp (-rate / ‖hQ‖))
          ≤ ‖smallChargeFactor g ν zQ‖ *
            (∑ l ∈ Finset.range (mixedSmallClusterBound S ν), ‖smallClockPrefactor g ν l zQ‖) *
            ((|cY| + |gB|) * Real.exp (-(a₂ * 2 ^ p))) := mul_le_mul_of_nonneg_left hX hnn
        _ ≤ Kp * ((|cY| + |gB|) * Real.exp (-(a₂ * 2 ^ p))) :=
            mul_le_mul_of_nonneg_right hpre (by positivity)
        _ = Kp * (|cY| + |gB|) * Real.exp (-(a₂ * 2 ^ p)) := by ring
    have hj := hjet _ r _ hr0 (hanaF.sub hanaT) hbd
    refine hj.trans ?_
    have e : K₀ * (Kp * (|cY| + |gB|) * Real.exp (-(a₂ * 2 ^ p))) / r ^ L =
        K₀ * (Kp * (|cY| + |gB|)) / r ^ L * Real.exp (-(a₂ * 2 ^ p)) := by ring
    rw [e, hK₂]
    have : 0 ≤ (K₀ * MF / r ^ L + MT) * Real.exp (a₂ * T₁) * Real.exp (-(a₂ * 2 ^ p)) := by positivity
    nlinarith
  · -- small bins: both word jets are bounded
    push_neg at hbin
    have hF : ‖smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν false p y‖ ≤ K₀ * MF / r ^ L := by
      rw [hvalF]
      refine hjet _ r MF hr0 hanaF ?_
      intro v hv
      have hv' := mem_ball_zero_iff.mp hv
      obtain ⟨hzQ, hθQ, hpt, _, hshift⟩ := hshiftpt v hv'
      obtain ⟨_, htrQ, _, _⟩ := hgoodQ v hv'
      exact hMF κ.cutoff κ.gevrey p (smallSlotShift g ν v.1 y.1, y.2) _
        (fun t => (hzQ t).trans (by nlinarith : 7 / 4 * κ.slot ≤ 1)) (hθQ 0) (hθQ 1) hshift hpt htrQ
    have hgs := κ.gevrey_small
    have h4 : 64 * κ.gevrey * Real.exp (3 * Bb) * Real.exp (-3 * Bb) ≤ R0 * gcut * Real.exp (-3 * Bb) :=
      mul_le_mul_of_nonneg_right hgs (Real.exp_pos _).le
    have h5 : 64 * κ.gevrey * Real.exp (3 * Bb) * Real.exp (-3 * Bb) = 64 * κ.gevrey := by
      rw [mul_assoc, ← Real.exp_add]
      ring_nf
      simp
    have hbudget : (fastGevreyDegree κ.gevrey p : ℝ) * ‖y.1 (fastPoleRatio g (fastExtension D)).inverseSlot‖ *
        (5 / 3) ≤ ‖g.ratioUnit (fastExtension D) y.2‖ * gcut := by
      have h1 : (fastGevreyDegree κ.gevrey p : ℝ) ≤ κ.gevrey * (2 : ℝ) ^ p := by
        unfold fastGevreyDegree
        exact Nat.floor_le (by positivity)
      have h2 : (fastGevreyDegree κ.gevrey p : ℝ) * ‖y.1 (fastPoleRatio g (fastExtension D)).inverseSlot‖ ≤
          κ.gevrey * (2 : ℝ) ^ p * (8 * (2 : ℝ) ^ (-p)) := mul_le_mul h1 hyinv (norm_nonneg _) (by positivity)
      have h3 : κ.gevrey * (2 : ℝ) ^ p * (8 * (2 : ℝ) ^ (-p)) = 8 * κ.gevrey := by
        calc κ.gevrey * (2 : ℝ) ^ p * (8 * (2 : ℝ) ^ (-p)) = 8 * κ.gevrey * ((2 : ℝ) ^ p * (2 : ℝ) ^ (-p)) := by ring
          _ = 8 * κ.gevrey := by rw [hpow, mul_one]
      have h6 : R0 * Real.exp (-3 * Bb) * gcut ≤ ‖g.ratioUnit (fastExtension D) y.2‖ * gcut :=
        mul_le_mul_of_nonneg_right hUlo hgcut0
      nlinarith
    have hT := hMT p y hy2 hcover (fun t => (hyz t).trans (by linarith : 3 / 2 * κ.slot ≤ 7 / 4 * κ.slot))
      (by linarith : 2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) y.2‖) hbudget
    calc ‖smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν false p y -
          smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν true p y‖
        ≤ K₀ * MF / r ^ L + MT := (norm_sub_le _ _).trans (add_le_add hF hT)
      _ = (K₀ * MF / r ^ L + MT) * Real.exp (a₂ * T₁) * Real.exp (-(a₂ * T₁)) := by
          rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ (K₀ * MF / r ^ L + MT) * Real.exp (a₂ * T₁) * Real.exp (-(a₂ * 2 ^ p)) := by
          have hexp : Real.exp (-(a₂ * T₁)) ≤ Real.exp (-(a₂ * 2 ^ p)) :=
            Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hbin.le ha₂0.le))
          exact mul_le_mul_of_nonneg_left hexp hKfirst
      _ ≤ K₂ * Real.exp (-(a₂ * 2 ^ p)) := by
          have hK : (K₀ * MF / r ^ L + MT) * Real.exp (a₂ * T₁) ≤ K₂ := by
            have : 0 ≤ K₀ * (Kp * (|cY| + |gB|)) / r ^ L := by positivity
            rw [hK₂]
            linarith
          exact mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le

private theorem smallStage_taylorCoeff_sub {p n : ℕ}
    {f g : (Fin p → ℂ) × ComplexSpace n → ℂ} {y : (Fin p → ℂ) × ComplexSpace n}
    (hf : AnalyticAt ℂ f y) (hg : AnalyticAt ℂ g y) (β : Fin p → ℕ) :
    smallTaylorCoeff (fun z => f z - g z) y β =
      smallTaylorCoeff f y β - smallTaylorCoeff g y β := by
  unfold smallTaylorCoeff
  have hfun : (fun z => f z - g z) = f - g := by
    funext z
    rfl
  rw [hfun]
  rw [iteratedFDeriv_sub_apply (i := (multiIndexList β).length)
    (hf.contDiffAt.of_le le_top) (hg.contDiffAt.of_le le_top)]
  simp only [ContinuousMultilinearMap.sub_apply, sub_div]

/-- The Taylor coefficients, in the small arguments other than the inverse argument, of the stage difference at a point
whose frozen polydisc satisfies the hypotheses of the word-jet comparison. Source: `08-mixed.tex:646–675,707–768`. -/
private theorem smallStage_coeffDiff {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (G : MixedTreeCoefficients S) (I : MixedSmallInputs G) (κ : MixedSmallConstants g G)
    (aword : List (Fin a)) (ν : ℝ) (hν : 0 ≤ ν) (hcharge : ν ∈ smallChargeSet S) :
    ∃ (K₂ a₂ : ℝ), 0 ≤ K₂ ∧ 0 < a₂ ∧ ∀ (p : ℤ)
      (Y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) (h₀ : ℂ) (ρc : ℝ), 0 < ρc →
      3 * ‖h₀‖ / 4 < |h₀.im| → -‖h₀‖ / 4 ≤ h₀.re → ‖h₀‖ ≤ smallPoleInverseRadius S ν →
      (2 : ℝ) ^ (-p) / 4 * (7 / 8) /
          ((g.leadingCoeff 0 / g.leadingCoeff 1) * Real.exp (3 * κ.backgroundBound) * (9 / 8)) ≤ ‖h₀‖ →
      ‖h₀‖ ≤ 16 * (2 : ℝ) ^ (-p) /
          ((g.leadingCoeff 0 / g.leadingCoeff 1) * Real.exp (-3 * κ.backgroundBound)) →
      (∀ Y' : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n, Y'.2 = Y.2 →
        Y'.1 (fastPoleRatio g (fastExtension D)).inverseSlot = Y.1 (fastPoleRatio g (fastExtension D)).inverseSlot →
        (∀ t, ‖Y'.1 t - Y.1 t‖ ≤ ρc) →
        Y'.2 ∈ (fastChartData A).ordinaryDomain ∧
        Y'.2 ∈ Metric.ball (fun j => (b j : ℂ)) (2 * κ.radius) ∧
        (∀ t, ‖Y'.1 t‖ ≤ 3 / 2 * κ.slot) ∧
        ‖Y'.1 (fastPoleRatio g (fastExtension D)).inverseSlot‖ ≤ 8 * (2 : ℝ) ^ (-p) ∧
        ‖smallInverseRatio g (fastExtension D) Y' - h₀‖ ≤ ‖h₀‖ / 16) →
      Y ∈ smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν false p ∧
      ∀ β : Fin (Fintype.card (FastSlotIndex g)) → ℕ, β (fastPoleRatio g (fastExtension D)).inverseSlot = 0 →
        ‖smallTaylorCoeff (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν false p) Y β -
            smallTaylorCoeff (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν true p) Y β‖ ≤
          K₂ * Real.exp (-(a₂ * 2 ^ p)) * ρc⁻¹ ^ (∑ t, β t) := by
  obtain ⟨K₂, a₂, hK₂, ha₂, hwd⟩ := smallStage_wordDiff g G I κ aword ν hν hcharge
  refine ⟨K₂, a₂, hK₂, ha₂, ?_⟩
  intro p Y h₀ ρc hρc htr hre hρ hlo hhi hpoly
  obtain ⟨d1, d2, d3, d4, d5⟩ := hpoly Y rfl rfl (fun t => by simp [hρc.le])
  have hroomY := (hwd p Y h₀ d1 d2 d3 d4 htr hre hρ hlo hhi d5).1
  refine ⟨hroomY, ?_⟩
  intro β hβ
  have hopen : IsOpen (smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν false p) :=
    smallPresWideRoom_isOpen G g _ _ _ _ _ _
  have hsubT : smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν false p ⊆
      smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν true p := by
    intro q hq
    obtain ⟨h1, h2, h3, h4, h5, _, h7⟩ := hq
    exact ⟨h1, h2, h3, h4, h5, fun h => absurd h (by decide), h7⟩
  have hF := smallValue_analytic_wide G g I κ aword ν false p
  have hT := (smallValue_analytic_wide G g I κ aword ν true p).mono hsubT
  have hv : AnalyticOnNhd ℂ (fun z => smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν false p z -
      smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν true p z)
      (smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν false p) := hF.sub hT
  have hcoef := smallTaylorCoeff_norm_le_frozen hopen hv (M := K₂ * Real.exp (-(a₂ * 2 ^ p))) hρc
    (fastPoleRatio g (fastExtension D)).inverseSlot (fun Y' h1 h2 h3 => by
      obtain ⟨e1, e2, e3, e4, e5⟩ := hpoly Y' h1 h2 h3
      exact hwd p Y' h₀ e1 e2 e3 e4 htr hre hρ hlo hhi e5) β hβ
  rw [smallStage_taylorCoeff_sub (hF Y hroomY) (hT Y hroomY)] at hcoef
  exact hcoef

/-- The inverse argument is not extracted at the band after the ratio node. -/
private theorem smallStage_inverse_not_early {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (ν : ℝ) (hν : 0 ≤ ν) :
    ¬ (smallBasePres g (fastChartData A) ν hν).Early (g.ratioNode.val + 1)
      (fastPoleRatio g (fastExtension D)).inverseSlot := by
  intro h
  unfold FlagPresentation.Early at h
  rw [smallPreChart_pole_inverse_first g ν hν] at h
  have h2 : g.ratioNode.val < g.retirementNode.val := g.ratio_lt_retirement
  omega

/-- On bin `p` the inverse argument has modulus in `[2^{-p}/4, 4 · 2^{-p}]`. -/
private theorem smallStage_inverse_bin {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (ν : ℝ) (hν : 0 ≤ ν) (p : ℤ) (x : ComplexSpace (n + k))
    (hbin : binModulus (fastExtension D) g.ratioNode x ∈ binRange p) :
    (2 : ℝ) ^ (-p) / 4 ≤ ‖(smallBasePres g (fastChartData A) ν hν).argument
        (fastPoleRatio g (fastExtension D)).inverseSlot x‖ ∧
      ‖(smallBasePres g (fastChartData A) ν hν).argument
        (fastPoleRatio g (fastExtension D)).inverseSlot x‖ ≤ 4 * (2 : ℝ) ^ (-p) := by
  have hmul := smallPreChart_inverse_mul_scale g ν hν x
  set u := (smallBasePres g (fastChartData A) ν hν).argument (fastPoleRatio g (fastExtension D)).inverseSlot x
  set Z := flagScales (fastExtension D) x g.ratioNode
  have hn : ‖u‖ * ‖Z‖ = 1 := by rw [← norm_mul, hmul, norm_one]
  obtain ⟨hlo, hhi⟩ := hbin
  change (2 : ℝ) ^ (p - 2) ≤ ‖Z‖ at hlo
  change ‖Z‖ ≤ (2 : ℝ) ^ (p + 2) at hhi
  have hTp : (0 : ℝ) < 2 ^ p := by positivity
  have e1 : (2 : ℝ) ^ (p - 2) = 2 ^ p / 4 := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  have e2 : (2 : ℝ) ^ (p + 2) = 2 ^ p * 4 := by
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  have e3 : (2 : ℝ) ^ (-p) = (2 ^ p)⁻¹ := zpow_neg _ _
  rw [e1] at hlo
  rw [e2] at hhi
  rw [e3]
  have hZpos : 0 < ‖Z‖ := lt_of_lt_of_le (by positivity) hlo
  have hu : ‖u‖ = ‖Z‖⁻¹ := by
    field_simp
    linarith
  rw [hu]
  constructor
  · have h1 := inv_anti₀ hZpos hhi
    have e : ((2 : ℝ) ^ p * 4)⁻¹ = (2 ^ p)⁻¹ / 4 := by rw [mul_inv]; ring
    rw [e] at h1
    exact h1
  · have h1 := inv_anti₀ (by positivity : (0 : ℝ) < 2 ^ p / 4) hlo
    have e : ((2 : ℝ) ^ p / 4)⁻¹ = 4 * (2 ^ p)⁻¹ := by rw [inv_div]; ring
    rw [e] at h1
    exact h1

set_option maxHeartbeats 8000000 in
/-- Charged-charge closure on a ball: the difference of the two stage extractions at the band after the ratio node is
analytic on the ball of radius `c₀ δ / (W^{m+1} 2^p)` about `x` and bounded there by `K δ^{-N₁} W^{N₁} exp (-(a' 2^p))`.
Source: `08-mixed.tex:646–675,707–768,1056–1137`. -/
private theorem smallPreChart_charged_ball_bound {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (G : MixedTreeCoefficients S) (I : MixedSmallInputs G) (κ : MixedSmallConstants g G) (aword : List (Fin a))
    (ν : ℝ) (hν : 0 ≤ ν) (hcharge : ν ∈ smallChargeSet S) (α : Space (g.ratioNode.val + 1)) :
    ∃ (K : ℝ) (a' : ℝ) (c₀ : ℝ) (N₁ : ℕ), 0 ≤ K ∧ 0 < a' ∧ 0 < c₀ ∧
      ∀ (p : ℤ) (W delta : ℝ) (x : ComplexSpace (n + k)),
        1 ≤ W → 0 < delta → delta ≤ 1 →
        ((fastPoleRatio g (fastExtension D)).Regular
            ((smallBasePres g (fastChartData A) ν hν).pointAt (g.ratioNode.val + 1) x) ∧
          poleRatioSector (smallPoleInverseRadius S ν)
            ((fastPoleRatio g (fastExtension D)).value
              ((smallBasePres g (fastChartData A) ν hν).pointAt (g.ratioNode.val + 1) x)) ∧
          (smallPoleLattices S ν).Separated
            ((fastPoleRatio g (fastExtension D)).value
              ((smallBasePres g (fastChartData A) ν hν).pointAt (g.ratioNode.val + 1) x)) delta) →
        poleRatioTransverse
          ((fastPoleRatio g (fastExtension D)).value
            ((smallBasePres g (fastChartData A) ν hν).pointAt (g.ratioNode.val + 1) x)) →
        complexOrdinaryPart x ∈ κ.box →
        x ∈ ((smallBasePres g (fastChartData A) ν hν).withRoomValue
              (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν false p)
              (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν false p)
              (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν false p)
              (AnalyticOnNhd.mono (smallValue_analytic_wide G g I κ aword ν false p)
                (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν false p))).extractDomain (g.ratioNode.val + 1) →
        binModulus (fastExtension D) g.ratioNode x ∈ binRange p →
        (∀ l : Fin m, g.ratioNode.val + 1 ≤ l.val → ‖flagScales (fastExtension D) x l‖ ≤ W) →
        (∀ (t : Fin (smallBasePres g (fastChartData A) ν hν).count),
          ‖(smallBasePres g (fastChartData A) ν hν).shifted (g.ratioNode.val + 1) t x‖ ≤ W) →
        AnalyticOnNhd ℂ (fun y : ComplexSpace (n + k) =>
            ((smallBasePres g (fastChartData A) ν hν).withRoomValue
              (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν false p)
              (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν false p)
              (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν false p)
              (AnalyticOnNhd.mono (smallValue_analytic_wide G g I κ aword ν false p)
                (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν false p))).extract (g.ratioNode.val + 1) g.ratioNode.isLt α y -
              ((smallBasePres g (fastChartData A) ν hν).withRoomValue
              (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν true p)
              (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν true p)
              (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν true p)
              (AnalyticOnNhd.mono (smallValue_analytic_wide G g I κ aword ν true p)
                (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν true p))).extract (g.ratioNode.val + 1) g.ratioNode.isLt α y)
          (Metric.ball x (c₀ * delta / (W ^ (m + 1) * 2 ^ p))) ∧
        ∀ y ∈ Metric.ball x (c₀ * delta / (W ^ (m + 1) * 2 ^ p)),
          ‖((smallBasePres g (fastChartData A) ν hν).withRoomValue
              (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν false p)
              (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν false p)
              (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν false p)
              (AnalyticOnNhd.mono (smallValue_analytic_wide G g I κ aword ν false p)
                (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν false p))).extract (g.ratioNode.val + 1) g.ratioNode.isLt α y -
              ((smallBasePres g (fastChartData A) ν hν).withRoomValue
              (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν true p)
              (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν true p)
              (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν true p)
              (AnalyticOnNhd.mono (smallValue_analytic_wide G g I κ aword ν true p)
                (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν true p))).extract (g.ratioNode.val + 1) g.ratioNode.isLt α y‖ ≤
            K * delta⁻¹ ^ N₁ * W ^ N₁ * Real.exp (-(a' * 2 ^ p)) := by
  classical
  obtain ⟨C₁, κ₄, hC₁, hκ₄, hlate⟩ := smallLateArgument_relative_motion g κ ν hν
  obtain ⟨C₂, κ₆, hC₂, hκ₆, hshm⟩ := smallShifted_relative_motion g κ ν hν
  obtain ⟨C₃, κ₃, hC₃, hκ₃, hinvm⟩ := smallInverseUnit_relative_motion g κ ν hν
  obtain ⟨K₂, a₂, hK₂, ha₂, hcoef⟩ := smallStage_coeffDiff g G I κ aword ν hν hcharge
  set B := smallBasePres g (fastChartData A) ν hν with hB
  set Ĉ : ℝ := max C₁ (max C₂ C₃) with hĈ
  have hC₁Ĉ : C₁ ≤ Ĉ := le_max_left _ _
  have hC₂Ĉ : C₂ ≤ Ĉ := (le_max_left _ _).trans (le_max_right _ _)
  have hC₃Ĉ : C₃ ≤ Ĉ := (le_max_right _ _).trans (le_max_right _ _)
  have hĈ1 : 1 ≤ Ĉ := hC₁.trans hC₁Ĉ
  set card : ℝ := (Fintype.card (FastSlotIndex g) : ℝ) with hcard
  have hcard0 : 0 ≤ card := Nat.cast_nonneg _
  have hrad := κ.radius_pos
  have hslot := κ.slot_pos
  set ε₀ : ℝ := min 1 (min (κ.radius / 2) (min (1 / (256 * (κ₃ + 1))) (1 / (64 * (κ₄ * card + 1)))))
    with hε₀
  have hε₀pos : 0 < ε₀ := lt_min one_pos (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hε₀1 : ε₀ ≤ 1 := min_le_left _ _
  have hε₀r : ε₀ ≤ κ.radius / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε₀3 : ε₀ * κ₃ ≤ 1 / 256 := by
    have h1 : ε₀ ≤ 1 / (256 * (κ₃ + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    calc ε₀ * κ₃ ≤ ε₀ * (κ₃ + 1) := by nlinarith
      _ ≤ 1 / (256 * (κ₃ + 1)) * (κ₃ + 1) := mul_le_mul_of_nonneg_right h1 (by linarith)
      _ = 1 / 256 := by field_simp
  have hε₀4 : ε₀ * κ₄ * card ≤ 1 / 64 := by
    have h1 : ε₀ ≤ 1 / (64 * (κ₄ * card + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h0 : 0 ≤ κ₄ * card := mul_nonneg hκ₄ hcard0
    calc ε₀ * κ₄ * card = ε₀ * (κ₄ * card) := by ring
      _ ≤ ε₀ * (κ₄ * card + 1) := by nlinarith
      _ ≤ 1 / (64 * (κ₄ * card + 1)) * (κ₄ * card + 1) := mul_le_mul_of_nonneg_right h1 (by linarith)
      _ = 1 / 64 := by field_simp
  set R0 := g.leadingCoeff 0 / g.leadingCoeff 1 with hR0
  have hR0pos : 0 < R0 := div_pos (g.leading_pos 0) (g.leading_pos 1)
  set cL : ℝ := 1 / 4 * (7 / 8) / (R0 * Real.exp (3 * κ.backgroundBound) * (9 / 8)) with hcL
  have hcL0 : 0 < cL := by positivity
  set ρinv := smallPoleInverseRadius S ν with hρinv
  have hσ : (0 : ℝ) ≤ (mixedSmallSlopeShift S ν : ℝ) := Nat.cast_nonneg _
  have hcneg := smallStage_negativeSlopeConstant_one_le S
  have hρinv0 : 0 < ρinv := by
    rw [hρinv]; unfold smallPoleInverseRadius mixedRetainedRadius
    positivity
  set t₀ : ℝ := cL / ρinv with ht₀def
  have ht₀pos : 0 < t₀ := by positivity
  set c₀ : ℝ := ε₀ * t₀ / Ĉ ^ (m + 1) with hc₀
  have hc₀pos : 0 < c₀ := by positivity
  set ρc : ℝ := κ.slot / 64 with hρc
  have hρc0 : 0 < ρc := by positivity
  set K₆ : ℝ := 1 + κ₆ * card with hK₆
  have hK₆1 : 1 ≤ K₆ := by nlinarith
  have hfin := B.matches_finite (g.ratioNode.val + 1) g.ratioNode.isLt α
  set T := hfin.toFinset with hT
  set N₁ : ℕ := ∑ β ∈ T, ∑ t, β t with hN₁
  set Kc : ℝ := ∑ β ∈ T, K₂ * ρc⁻¹ ^ (∑ t, β t) * K₆ ^ (∑ t, β t) with hKc
  have hKc0 : 0 ≤ Kc := Finset.sum_nonneg fun β _ => by positivity
  refine ⟨Kc, a₂, c₀, N₁, hKc0, ha₂, hc₀pos, ?_⟩
  intro p W delta x hW hdelta hdelta1 hpole htrans hbox hx hbin hscale hshift
  obtain ⟨_hreg, hsec, _hsep⟩ := hpole
  have hWpos : 0 < W := by linarith
  have hTp : (0 : ℝ) < 2 ^ p := by positivity
  have hpow : (2 : ℝ) ^ p * (2 : ℝ) ^ (-p) = 1 := by
    rw [zpow_neg, mul_inv_cancel₀ hTp.ne']
  set X := B.pointAt (g.ratioNode.val + 1) x with hX
  have hXroom : X ∈ smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν false p := hx.2
  have hXslot : ∀ t, ‖X.1 t‖ < κ.slot := hXroom.2.2.1
  have hX2 : X.2 = complexOrdinaryPart x := rfl
  set h₀ := smallInverseRatio g (fastExtension D) X with hh₀
  have hCinv : ((fastPoleRatio g (fastExtension D)).value X)⁻¹ = h₀ := by
    rw [smallStage_value_eq_inv g (fastExtension D) X, inv_inv]
  obtain ⟨_, hsecρ, hsecre⟩ := hsec
  rw [hCinv] at hsecρ hsecre
  have htr : 3 * ‖h₀‖ / 4 < |h₀.im| := by
    have h := htrans
    unfold poleRatioTransverse at h
    rwa [hCinv] at h
  have hnotE : ¬ B.Early (g.ratioNode.val + 1) (fastPoleRatio g (fastExtension D)).inverseSlot :=
    smallStage_inverse_not_early g ν hν
  have hXinv : X.1 (fastPoleRatio g (fastExtension D)).inverseSlot =
      B.argument (fastPoleRatio g (fastExtension D)).inverseSlot x := by
    simp [hX, FlagPresentation.pointAt, hnotE]
  obtain ⟨hinvlo, hinvhi⟩ := smallStage_inverse_bin g ν hν p x hbin
  rw [← hXinv] at hinvlo hinvhi
  obtain ⟨hlo, hhi⟩ := smallStage_inverseRatio_bin_bounds g κ X hbox hXslot p hinvlo hinvhi
  have hlo' : cL * (2 : ℝ) ^ (-p) ≤ ‖h₀‖ := by
    have e : (2 : ℝ) ^ (-p) / 4 * (7 / 8) / (R0 * Real.exp (3 * κ.backgroundBound) * (9 / 8)) =
        cL * (2 : ℝ) ^ (-p) := by rw [hcL]; ring
    rw [← e]; exact hlo
  have ht₀ : t₀ ≤ 2 ^ p := by
    rw [ht₀def, div_le_iff₀ hρinv0]
    have h1 : cL * (2 : ℝ) ^ (-p) ≤ ρinv := hlo'.trans hsecρ
    have h2 : cL = cL * (2 : ℝ) ^ (-p) * 2 ^ p := by
      rw [mul_assoc, mul_comm ((2 : ℝ) ^ (-p)), hpow, mul_one]
    rw [h2]
    exact (mul_le_mul_of_nonneg_right h1 hTp.le).trans_eq (mul_comm _ _)
  -- the ball lies in the motion balls
  have hbox' : complexOrdinaryPart x ∈ Metric.ball (fun i => (b i : ℂ)) (κ.radius / 2) := κ.box_inner hbox
  have hboxr : complexOrdinaryPart x ∈ Metric.ball (fun i => (b i : ℂ)) κ.radius :=
    Metric.ball_subset_ball (by linarith) hbox'
  have hxcl : complexOrdinaryPart x ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius) :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hbox')
  have hCW : ∀ C' : ℝ, 1 ≤ C' → C' ≤ Ĉ → ε₀ / (Ĉ * W) ^ (m + 1) ≤ ε₀ / (C' * W) ^ (m + 1) := by
    intro C' hC' hC'Ĉ
    apply div_le_div_of_nonneg_left hε₀pos.le (by positivity)
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hC'Ĉ hWpos.le) _
  have hyx : ∀ y ∈ Metric.ball x (c₀ * delta / (W ^ (m + 1) * 2 ^ p)), ‖y - x‖ < ε₀ / (Ĉ * W) ^ (m + 1) := by
    intro y hy
    have h1 : ‖y - x‖ < c₀ * delta / (W ^ (m + 1) * 2 ^ p) := by rw [← dist_eq_norm]; exact hy
    refine h1.trans_le ?_
    rw [hc₀, mul_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : t₀ * delta ≤ 2 ^ p := (mul_le_of_le_one_right ht₀pos.le hdelta1).trans ht₀
    have h3 : ε₀ * t₀ / Ĉ ^ (m + 1) * delta * (Ĉ ^ (m + 1) * W ^ (m + 1)) = ε₀ * (t₀ * delta) * W ^ (m + 1) := by
      field_simp
    rw [h3]
    have h4 : ε₀ * (t₀ * delta) * W ^ (m + 1) ≤ ε₀ * 2 ^ p * W ^ (m + 1) := by
      gcongr
    linarith [show ε₀ * 2 ^ p * W ^ (m + 1) = ε₀ * (W ^ (m + 1) * 2 ^ p) by ring]
  have hyx1 : ∀ y ∈ Metric.ball x (c₀ * delta / (W ^ (m + 1) * 2 ^ p)), ‖y - x‖ < ε₀ := by
    intro y hy
    refine (hyx y hy).trans_le ?_
    apply div_le_self hε₀pos.le
    exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le hĈ1 hW)
  -- facts at the extraction points of the ball
  have hlateSum : (∑ t', if B.Early (g.ratioNode.val + 1) t' then 0
      else ‖B.argument t' x‖) ≤ card * κ.slot := by
    calc (∑ t', if B.Early (g.ratioNode.val + 1) t' then 0 else ‖B.argument t' x‖)
        ≤ ∑ _t' : Fin B.count, κ.slot := by
          refine Finset.sum_le_sum fun t' _ => ?_
          split_ifs with hE
          · exact hslot.le
          · have h := hXslot t'
            have e : X.1 t' = B.argument t' x := by simp [hX, FlagPresentation.pointAt, hE]
            rw [e] at h
            exact h.le
      _ = card * κ.slot := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin]
          rfl
  have hshiftSum : (∑ t', ‖B.shifted (g.ratioNode.val + 1) t' x‖) ≤ card * W := by
    calc (∑ t', ‖B.shifted (g.ratioNode.val + 1) t' x‖) ≤ ∑ _t' : Fin B.count, W :=
          Finset.sum_le_sum fun t' _ => hshift t'
      _ = card * W := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin]
          rfl
  have hpts : ∀ y ∈ Metric.ball x (c₀ * delta / (W ^ (m + 1) * 2 ^ p)),
      complexOrdinaryPart y ∈ (fastChartData A).ordinaryDomain ∧
      complexOrdinaryPart y ∈ Metric.ball (fun j => (b j : ℂ)) (2 * κ.radius) ∧
      (∀ t, ‖(B.pointAt (g.ratioNode.val + 1) y).1 t - X.1 t‖ ≤ κ.slot / 64) ∧
      ‖(B.pointAt (g.ratioNode.val + 1) y).1 (fastPoleRatio g (fastExtension D)).inverseSlot -
          X.1 (fastPoleRatio g (fastExtension D)).inverseSlot‖ ≤
        1 / 256 * ‖X.1 (fastPoleRatio g (fastExtension D)).inverseSlot‖ ∧
      ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart y) - g.ratioUnit (fastExtension D) X.2‖ ≤
        1 / 256 * ‖g.ratioUnit (fastExtension D) X.2‖ ∧
      (∀ t, ‖B.shifted (g.ratioNode.val + 1) t y‖ ≤ K₆ * W) := by
    intro y hy
    have hy1 := hyx y hy
    have hyε := hyx1 y hy
    have hord : ‖complexOrdinaryPart y - complexOrdinaryPart x‖ < κ.radius / 2 :=
      (smallStage_ordinary_norm_sub_le y x).trans_lt (hyε.trans_le hε₀r)
    have hyb : complexOrdinaryPart y ∈ Metric.ball (fun j => (b j : ℂ)) κ.radius := by
      rw [Metric.mem_ball] at hbox' ⊢
      rw [dist_eq_norm] at hbox' ⊢
      have := norm_sub_le_norm_sub_add_norm_sub (complexOrdinaryPart y) (complexOrdinaryPart x)
        (fun j => (b j : ℂ))
      linarith
    have hdom : complexOrdinaryPart y ∈ (fastChartData A).ordinaryDomain :=
      κ.ball_inside (Metric.ball_subset_ball (by linarith) hyb)
    have hlt := hlate (g.ratioNode.val + 1) W ε₀ hW hε₀pos hε₀1 x y hboxr hscale
      (hy1.trans_le (hCW C₁ hC₁ hC₁Ĉ))
    have hsh := hshm (g.ratioNode.val + 1) W ε₀ hW hε₀pos hε₀1 x y hboxr hscale
      (hy1.trans_le (hCW C₂ hC₂ hC₂Ĉ))
    have hiu := hinvm (g.ratioNode.val + 1) W ε₀ (Nat.succ_le_of_lt g.ratio_lt_retirement) hW hε₀pos hε₀1 x y
      hboxr hscale (hy1.trans_le (hCW C₃ hC₃ hC₃Ĉ))
    refine ⟨hdom, Metric.ball_subset_ball (by linarith) hyb, ?_, ?_, ?_, ?_⟩
    · intro t
      by_cases hE : B.Early (g.ratioNode.val + 1) t
      · have e1 : (B.pointAt (g.ratioNode.val + 1) y).1 t = 0 := by simp [FlagPresentation.pointAt, hE]
        have e2 : X.1 t = 0 := by simp [hX, FlagPresentation.pointAt, hE]
        rw [e1, e2, sub_zero, norm_zero]
        positivity
      · have e1 : (B.pointAt (g.ratioNode.val + 1) y).1 t = B.argument t y := by
          simp [FlagPresentation.pointAt, hE]
        have e2 : X.1 t = B.argument t x := by simp [hX, FlagPresentation.pointAt, hE]
        rw [e1, e2]
        refine (hlt t hE).trans ?_
        calc ε₀ * κ₄ * (∑ t', if B.Early (g.ratioNode.val + 1) t' then 0 else ‖B.argument t' x‖)
            ≤ ε₀ * κ₄ * (card * κ.slot) := mul_le_mul_of_nonneg_left hlateSum (by positivity)
          _ = ε₀ * κ₄ * card * κ.slot := by ring
          _ ≤ 1 / 64 * κ.slot := mul_le_mul_of_nonneg_right hε₀4 hslot.le
          _ = κ.slot / 64 := by ring
    · have e1 : (B.pointAt (g.ratioNode.val + 1) y).1 (fastPoleRatio g (fastExtension D)).inverseSlot =
          B.argument (fastPoleRatio g (fastExtension D)).inverseSlot y := by
        simp [FlagPresentation.pointAt, hnotE]
      rw [e1, hXinv]
      refine hiu.1.trans ?_
      exact mul_le_mul_of_nonneg_right hε₀3 (norm_nonneg _)
    · rw [hX2]
      refine hiu.2.trans ?_
      exact mul_le_mul_of_nonneg_right hε₀3 (norm_nonneg _)
    · intro t
      have h1 := hsh t
      have h2 := norm_le_norm_add_norm_sub' (B.shifted (g.ratioNode.val + 1) t y)
        (B.shifted (g.ratioNode.val + 1) t x)
      have h3 : ε₀ * κ₆ * (∑ t', ‖B.shifted (g.ratioNode.val + 1) t' x‖) ≤ κ₆ * card * W := by
        calc ε₀ * κ₆ * (∑ t', ‖B.shifted (g.ratioNode.val + 1) t' x‖) ≤ ε₀ * κ₆ * (card * W) :=
              mul_le_mul_of_nonneg_left hshiftSum (by positivity)
          _ ≤ 1 * κ₆ * (card * W) := by gcongr
          _ = κ₆ * card * W := by ring
      have h4 := hshift t
      rw [hK₆]
      nlinarith
  -- the coefficient comparison at the extraction points of the ball
  have hθX : ∀ c : Fin 2, 1 / 2 ≤ ‖1 + smallTheta g c X.1‖ := by
    intro c
    have h := smallStage_theta_le g κ c X.1 (fun t => (hXslot t).le)
    have e : κ.slot / (8 * κ.slot) = 1 / 8 := by field_simp
    rw [e] at h
    have h1 := norm_sub_norm_le (1 : ℂ) (-(smallTheta g c X.1))
    rw [norm_one, norm_neg, sub_neg_eq_add] at h1
    linarith
  obtain ⟨_, _, hU4096x⟩ := smallStage_ratioUnit_ball g κ X.2 hxcl
  have hUx0 : g.ratioUnit (fastExtension D) X.2 ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by have := κ.cutoff_pos; positivity) hU4096x)
  have hY : ∀ y ∈ Metric.ball x (c₀ * delta / (W ^ (m + 1) * 2 ^ p)),
      B.pointAt (g.ratioNode.val + 1) y ∈ smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν false p ∧
      ∀ β : Fin (Fintype.card (FastSlotIndex g)) → ℕ, β (fastPoleRatio g (fastExtension D)).inverseSlot = 0 →
        ‖smallTaylorCoeff (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν false p)
              (B.pointAt (g.ratioNode.val + 1) y) β -
            smallTaylorCoeff (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν true p)
              (B.pointAt (g.ratioNode.val + 1) y) β‖ ≤
          K₂ * Real.exp (-(a₂ * 2 ^ p)) * ρc⁻¹ ^ (∑ t, β t) := by
    intro y hy
    obtain ⟨hdom, hyb, hmove, hinvm', hunit, _⟩ := hpts y hy
    refine hcoef p (B.pointAt (g.ratioNode.val + 1) y) h₀ ρc hρc0 htr hsecre hsecρ hlo hhi ?_
    intro Y' e2 einv hd
    have hYX : ∀ t, ‖Y'.1 t - X.1 t‖ ≤ κ.slot / 32 := by
      intro t
      have h1 := norm_sub_le_norm_sub_add_norm_sub (Y'.1 t) ((B.pointAt (g.ratioNode.val + 1) y).1 t) (X.1 t)
      have h2 := hd t
      have h3 := hmove t
      rw [hρc] at h2
      linarith
    refine ⟨by rw [e2]; exact hdom, by rw [e2]; exact hyb, ?_, ?_, ?_⟩
    · intro t
      have h1 := norm_le_norm_add_norm_sub' (Y'.1 t) (X.1 t)
      have h2 := hYX t
      have h3 := hXslot t
      linarith
    · rw [einv]
      have h1 := norm_le_norm_add_norm_sub' ((B.pointAt (g.ratioNode.val + 1) y).1
        (fastPoleRatio g (fastExtension D)).inverseSlot) (X.1 (fastPoleRatio g (fastExtension D)).inverseSlot)
      have h2 : (0 : ℝ) < 2 ^ (-p) := by positivity
      nlinarith [norm_nonneg (X.1 (fastPoleRatio g (fastExtension D)).inverseSlot)]
    · have hθd : ∀ c : Fin 2, ‖(1 + smallTheta g c Y'.1) - (1 + smallTheta g c X.1)‖ ≤ 1 / 256 := by
        intro c
        have h := smallStage_theta_sub_le g κ c Y'.1 X.1 hYX
        rw [add_sub_add_left_eq_sub]
        calc ‖smallTheta g c Y'.1 - smallTheta g c X.1‖ ≤ κ.slot / 32 / (8 * κ.slot) := h
          _ = 1 / 256 := by field_simp; ring
      have ha : ‖Y'.1 (fastPoleRatio g (fastExtension D)).inverseSlot -
          X.1 (fastPoleRatio g (fastExtension D)).inverseSlot‖ ≤
          1 / 256 * ‖X.1 (fastPoleRatio g (fastExtension D)).inverseSlot‖ := by rw [einv]; exact hinvm'
      have hu : ‖g.ratioUnit (fastExtension D) Y'.2 - g.ratioUnit (fastExtension D) X.2‖ ≤
          1 / 256 * ‖g.ratioUnit (fastExtension D) X.2‖ := by rw [e2]; exact hunit
      have hpert := smallStage_quotient_perturb (by norm_num : (0 : ℝ) ≤ 1 / 256) (by norm_num) ha hu
        (hθd 1) (hθd 0) (hθX 1) (hθX 0) hUx0
      rw [← smallStage_inverseRatio_eq g (fastExtension D) Y', ← smallStage_inverseRatio_eq g (fastExtension D) X]
        at hpert
      rw [← hh₀] at hpert
      linarith
  have hsubWT : smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν false p ⊆
      smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν true p := by
    intro q hq
    obtain ⟨h1, h2, h3, h4, h5, _, h7⟩ := hq
    exact ⟨h1, h2, h3, h4, h5, fun h => absurd h (by decide), h7⟩
  have hdF : Metric.ball x (c₀ * delta / (W ^ (m + 1) * 2 ^ p)) ⊆ (B.withRoomValue
      (smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν false p)
      (smallPresWideRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν false p)
      (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν false p)
      (smallValue_analytic_wide G g I κ aword ν false p)).extractDomain (g.ratioNode.val + 1) :=
    fun y hy => ⟨(hpts y hy).1, (hY y hy).1⟩
  have hdT : Metric.ball x (c₀ * delta / (W ^ (m + 1) * 2 ^ p)) ⊆ (B.withRoomValue
      (smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν true p)
      (smallPresWideRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν true p)
      (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν true p)
      (smallValue_analytic_wide G g I κ aword ν true p)).extractDomain (g.ratioNode.val + 1) :=
    fun y hy => ⟨(hpts y hy).1, hsubWT (hY y hy).1⟩
  refine ⟨(((B.withRoomValue
      (smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν false p)
      (smallPresWideRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν false p)
      (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν false p)
      (smallValue_analytic_wide G g I κ aword ν false p)).analyticOnNhd_extract _ g.ratioNode.isLt α).mono hdF).sub
    (((B.withRoomValue
      (smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν true p)
      (smallPresWideRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν true p)
      (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν true p)
      (smallValue_analytic_wide G g I κ aword ν true p)).analyticOnNhd_extract _ g.ratioNode.isLt α).mono hdT), ?_⟩
  intro y hy
  have hEF : (B.withRoomValue
      (smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν false p)
      (smallPresWideRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν false p)
      (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν false p)
      (smallValue_analytic_wide G g I κ aword ν false p)).extract (g.ratioNode.val + 1) g.ratioNode.isLt α y = ∑ β ∈ T,
      smallTaylorCoeff (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν false p)
        (B.pointAt (g.ratioNode.val + 1) y) β * ∏ t, B.shifted (g.ratioNode.val + 1) t y ^ β t :=
    (B.withRoomValue
      (smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν false p)
      (smallPresWideRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν false p)
      (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν false p)
      (smallValue_analytic_wide G g I κ aword ν false p)).extract_eq_sum _ g.ratioNode.isLt α hfin y
  have hET : (B.withRoomValue
      (smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν true p)
      (smallPresWideRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν true p)
      (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν true p)
      (smallValue_analytic_wide G g I κ aword ν true p)).extract (g.ratioNode.val + 1) g.ratioNode.isLt α y = ∑ β ∈ T,
      smallTaylorCoeff (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν true p)
        (B.pointAt (g.ratioNode.val + 1) y) β * ∏ t, B.shifted (g.ratioNode.val + 1) t y ^ β t :=
    (B.withRoomValue
      (smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν true p)
      (smallPresWideRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν true p)
      (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν true p)
      (smallValue_analytic_wide G g I κ aword ν true p)).extract_eq_sum _ g.ratioNode.isLt α hfin y
  change ‖(B.withRoomValue
      (smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν false p)
      (smallPresWideRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν false p)
      (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν false p)
      (smallValue_analytic_wide G g I κ aword ν false p)).extract (g.ratioNode.val + 1) g.ratioNode.isLt α y -
    (B.withRoomValue
      (smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν true p)
      (smallPresWideRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν true p)
      (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν true p)
      (smallValue_analytic_wide G g I κ aword ν true p)).extract (g.ratioNode.val + 1) g.ratioNode.isLt α y‖ ≤ _
  rw [hEF, hET, ← Finset.sum_sub_distrib]
  have hshy := (hpts y hy).2.2.2.2.2
  have hd1 : 1 ≤ delta⁻¹ := (one_le_inv₀ hdelta).mpr hdelta1
  have hterm : ∀ β ∈ T,
      ‖smallTaylorCoeff (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν false p)
            (B.pointAt (g.ratioNode.val + 1) y) β * ∏ t, B.shifted (g.ratioNode.val + 1) t y ^ β t -
          smallTaylorCoeff (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν true p)
            (B.pointAt (g.ratioNode.val + 1) y) β * ∏ t, B.shifted (g.ratioNode.val + 1) t y ^ β t‖ ≤
        K₂ * ρc⁻¹ ^ (∑ t, β t) * K₆ ^ (∑ t, β t) * W ^ N₁ * Real.exp (-(a₂ * 2 ^ p)) := by
    intro β hβT
    have hm : B.Matches (g.ratioNode.val + 1) g.ratioNode.isLt α β := (Set.Finite.mem_toFinset hfin).mp hβT
    have hβinv : β (fastPoleRatio g (fastExtension D)).inverseSlot = 0 := hm.1 _ hnotE
    have hc := (hY y hy).2 β hβinv
    have hprod : ‖∏ t, B.shifted (g.ratioNode.val + 1) t y ^ β t‖ ≤ (K₆ * W) ^ (∑ t, β t) := by
      rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod₀ (fun t _ => norm_nonneg _) fun t _ => ?_
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hshy t) _
    have hNle : ∑ t, β t ≤ N₁ := by
      have := Finset.single_le_sum (f := fun β : Fin (Fintype.card (FastSlotIndex g)) → ℕ => ∑ t, β t)
        (fun _ _ => Nat.zero_le _) hβT
      exact this
    have hWN : W ^ (∑ t, β t) ≤ W ^ N₁ := pow_le_pow_right₀ hW hNle
    rw [← sub_mul, norm_mul]
    calc ‖smallTaylorCoeff (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν false p)
            (B.pointAt (g.ratioNode.val + 1) y) β -
          smallTaylorCoeff (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν true p)
            (B.pointAt (g.ratioNode.val + 1) y) β‖ * ‖∏ t, B.shifted (g.ratioNode.val + 1) t y ^ β t‖
        ≤ K₂ * Real.exp (-(a₂ * 2 ^ p)) * ρc⁻¹ ^ (∑ t, β t) * (K₆ * W) ^ (∑ t, β t) :=
          mul_le_mul hc hprod (norm_nonneg _) (by positivity)
      _ = K₂ * ρc⁻¹ ^ (∑ t, β t) * K₆ ^ (∑ t, β t) * W ^ (∑ t, β t) * Real.exp (-(a₂ * 2 ^ p)) := by
          rw [mul_pow]; ring
      _ ≤ K₂ * ρc⁻¹ ^ (∑ t, β t) * K₆ ^ (∑ t, β t) * W ^ N₁ * Real.exp (-(a₂ * 2 ^ p)) := by
          gcongr
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← hKc]
  have hdN : 1 ≤ delta⁻¹ ^ N₁ := one_le_pow₀ hd1
  have : 0 ≤ Kc * W ^ N₁ * Real.exp (-(a₂ * 2 ^ p)) := by positivity
  calc Kc * W ^ N₁ * Real.exp (-(a₂ * 2 ^ p)) = 1 * (Kc * W ^ N₁ * Real.exp (-(a₂ * 2 ^ p))) := by ring
    _ ≤ delta⁻¹ ^ N₁ * (Kc * W ^ N₁ * Real.exp (-(a₂ * 2 ^ p))) := mul_le_mul_of_nonneg_right hdN this
    _ = Kc * delta⁻¹ ^ N₁ * W ^ N₁ * Real.exp (-(a₂ * 2 ^ p)) := by ring


/- Charged branch. As the natural branch of `fastPreChart_stage_close` (Weighted/Pending/FastStageClose.lean): a ball
bound (`smallPreChart_charged_ball_bound`) and Cauchy estimates for the jet in the ambient variables. The ball bound uses
the relative motion of the late arguments, the power bases, the inverse argument and the ratio unit on the ball of radius
`c₀ δ / (W^{m+1} 2^p)` (SmallStageClose/LateMotion.lean, ShiftedMotion.lean, InverseUnitMotion.lean); at the extraction
points the inverse ratio stays within `‖h₀‖/16` of its value `h₀` at `x`, so the transverse cone and the stage-false room
persist; the Taylor coefficients in the extracted slots are bounded by Cauchy estimates on a fixed polydisc with the
inverse argument frozen (`smallTaylorCoeff_norm_le_frozen`), and the word jets by Cauchy estimates in the shifts
(`norm_mixedOutputJet_le`) of the base-level comparison `smallStage_baseValue_diff_bound` on the bins where the inverse
ratio lies in the Gevrey radius, and of the uniform bounds of the two stages on the finitely many remaining bins.
Source: `08-mixed.tex:646–675,707–768,1056–1137`. -/
/-- The two stages agree at band `k + 1` up to `e^{-a 2^p}` on bin `p` (retained/full and Gevrey replacement at the ratio's fringe, `lem:mixed-small-formal`), with the finite pole-preserving loss `delta⁻¹ ^ N` of a separation margin `delta` of the ratio at the extraction point `pointAt (ratioNode + 1) x` (the stage-false value is meromorphic in the retained ratio `C`, `|C| ≍ 2^p` on the bin, so the Cauchy radius in the early-slot directions is `ρ ≍ delta / 2^p`, as `c₀ δ / W'` in `FastNeighbourClose.lean`; the loss `(2^p/δ)^N` is absorbed by `exp (-(a - ac) 2^p)`). Source: `08-mixed.tex:707–768,1056–1137`. -/
theorem smallPreChart_stage_close {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S) (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G) (aword : List (Fin a)) :
    ∀ (ν : ℝ) (hν : 0 ≤ ν) (α : Space (g.ratioNode.val + 1))
      (word : List (ComplexDerivativeSlot (n + k))),
      ∃ (Kc : ℝ) (ac : ℝ) (N : ℕ),
        0 < ac ∧
          ∀ (p : ℤ) (W delta : ℝ) (x : ComplexSpace (n + k)),
            1 ≤ W →
            0 < delta →
            delta ≤ 1 →
            ((fastPoleRatio g (fastExtension D)).Regular ((smallBasePres g (fastChartData A) ν hν).pointAt (g.ratioNode.val + 1) x) ∧
              poleRatioSector (smallPoleInverseRadius S ν)
                ((fastPoleRatio g (fastExtension D)).value ((smallBasePres g (fastChartData A) ν hν).pointAt (g.ratioNode.val + 1) x)) ∧
              (smallPoleLattices S ν).Separated
                ((fastPoleRatio g (fastExtension D)).value ((smallBasePres g (fastChartData A) ν hν).pointAt (g.ratioNode.val + 1) x)) delta) →
              poleRatioTransverse
                ((fastPoleRatio g (fastExtension D)).value ((smallBasePres g (fastChartData A) ν hν).pointAt (g.ratioNode.val + 1) x)) →
              complexOrdinaryPart x ∈ κ.box →
              x ∈
                  ((smallBasePres g (fastChartData A) ν hν).withRoomValue
                        (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν false p)
                        (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν false p)
                        (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν false p)
                        (AnalyticOnNhd.mono (smallValue_analytic_wide G g I κ aword ν false p)
                          (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν false
                            p))).extractDomain
                    (g.ratioNode.val + 1) →
                x ∈
                    ((smallBasePres g (fastChartData A) ν hν).withRoomValue
                          (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν true p)
                          (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν true p)
                          (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν true p)
                          (AnalyticOnNhd.mono (smallValue_analytic_wide G g I κ aword ν true p)
                            (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν true
                              p))).extractDomain
                      (g.ratioNode.val + 1) →
                  binModulus (fastExtension D) g.ratioNode x ∈ binRange p →
                  (∀ l : Fin m, g.ratioNode.val + 1 ≤ l.val → ‖flagScales (fastExtension D) x l‖ ≤ W) →
                    (∀ (t : Fin (smallBasePres g (fastChartData A) ν hν).count),
                        ‖(smallBasePres g (fastChartData A) ν hν).shifted (g.ratioNode.val + 1)
                              t x‖ ≤
                          W) →
                      ‖complexIndependentJet word
                            (fun (y : ComplexSpace (n + k)) =>
                              ((smallBasePres g (fastChartData A) ν hν).withRoomValue
                                      (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν
                                        false p)
                                      (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot
                                        ν false p)
                                      (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν false p)
                                      (AnalyticOnNhd.mono (smallValue_analytic_wide G g I κ aword ν false p)
                                        (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν false p))).extract
                                  (g.ratioNode.val + 1) g.ratioNode.isLt α y -
                                ((smallBasePres g (fastChartData A) ν hν).withRoomValue
                                      (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν true
                                        p)
                                      (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot
                                        ν true p)
                                      (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν true p)
                                      (AnalyticOnNhd.mono (smallValue_analytic_wide G g I κ aword ν true p)
                                        (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν true p))).extract
                                  (g.ratioNode.val + 1) g.ratioNode.isLt α y)
                            x‖ ≤
                        Kc * delta⁻¹ ^ N * W ^ N * Real.exp (-(ac * 2 ^ p)) := by
  intro ν hν α word
  by_cases hcharge : ν ∈ smallChargeSet S
  · obtain ⟨K, a', c₀, N₁, hK, ha', hc₀, hball⟩ :=
      smallPreChart_charged_ball_bound g G I κ aword ν hν hcharge α
    refine ⟨K * ((word.length : ℝ) + 1) ^ word.length * c₀⁻¹ ^ word.length *
        ((Nat.factorial word.length : ℝ) * (2 / a') ^ word.length), a' / 2, N₁ + (m + 1) * word.length,
        half_pos ha', ?_⟩
    intro p W delta x hW hdelta hdelta1 hpole htrans hbox hx _hx' hbin hscale hshift
    obtain ⟨hana, hbnd⟩ := hball p W delta x hW hdelta hdelta1 hpole htrans hbox hx hbin hscale hshift
    have hWpos : 0 < W := lt_of_lt_of_le one_pos hW
    have ht : (0 : ℝ) < 2 ^ p := by positivity
    have hRpos : 0 < c₀ * delta / (W ^ (m + 1) * 2 ^ p) :=
      div_pos (mul_pos hc₀ hdelta) (mul_pos (pow_pos hWpos _) ht)
    have hL1 : (0 : ℝ) < (word.length : ℝ) + 1 := by positivity
    have hL1' : (word.length : ℝ) + 1 ≠ 0 := hL1.ne'
    have hδ' : 0 < c₀ * delta / (W ^ (m + 1) * 2 ^ p) / ((word.length : ℝ) + 1) := div_pos hRpos hL1
    have hWne : W ≠ 0 := hWpos.ne'
    have hWmne : W ^ (m + 1) ≠ 0 := pow_ne_zero _ hWne
    have htne : (2 : ℝ) ^ p ≠ 0 := ht.ne'
    have hcne : c₀ ≠ 0 := hc₀.ne'
    have hdne : delta ≠ 0 := hdelta.ne'
    have hsub : c₀ * delta / (W ^ (m + 1) * 2 ^ p) - (word.length : ℝ) *
        (c₀ * delta / (W ^ (m + 1) * 2 ^ p) / ((word.length : ℝ) + 1)) =
          c₀ * delta / (W ^ (m + 1) * 2 ^ p) / ((word.length : ℝ) + 1) := by
      first
        | (field_simp; done)
        | (field_simp; ring1)
    have hy : x ∈ Metric.ball x (c₀ * delta / (W ^ (m + 1) * 2 ^ p) - (word.length : ℝ) *
        (c₀ * delta / (W ^ (m + 1) * 2 ^ p) / ((word.length : ℝ) + 1))) := by
      rw [Metric.mem_ball, dist_self, hsub]
      exact hδ'
    have hjet := smallStageClose_complexIndependentJet_bound_of_ball hana hbnd word hδ' hy
    have hK' : 0 ≤ K * delta⁻¹ ^ N₁ * W ^ N₁ :=
      mul_nonneg (mul_nonneg hK (pow_nonneg (inv_nonneg.mpr hdelta.le) _)) (pow_nonneg hWpos.le _)
    have harith := smallStageClose_bound_arith (K * delta⁻¹ ^ N₁ * W ^ N₁) a' c₀ delta (W ^ (m + 1))
      (2 ^ p) word.length hK' ha' hc₀ hdelta (one_le_pow₀ hW) ht
    have hd1 : 1 ≤ delta⁻¹ := (one_le_inv₀ hdelta).mpr hdelta1
    have hdpow : delta⁻¹ ^ (N₁ + word.length) ≤ delta⁻¹ ^ (N₁ + (m + 1) * word.length) :=
      pow_le_pow_right₀ hd1 (by first | nlinarith | exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (Nat.succ_pos m)) _)
    have hKc : 0 ≤ K * ((word.length : ℝ) + 1) ^ word.length * c₀⁻¹ ^ word.length *
        ((Nat.factorial word.length : ℝ) * (2 / a') ^ word.length) := by positivity
    refine hjet.trans (le_trans harith ?_)
    calc _ = (K * ((word.length : ℝ) + 1) ^ word.length * c₀⁻¹ ^ word.length *
            ((Nat.factorial word.length : ℝ) * (2 / a') ^ word.length)) *
            delta⁻¹ ^ (N₁ + word.length) * W ^ (N₁ + (m + 1) * word.length) *
            Real.exp (-(a' / 2 * 2 ^ p)) := by ring
      _ ≤ (K * ((word.length : ℝ) + 1) ^ word.length * c₀⁻¹ ^ word.length *
            ((Nat.factorial word.length : ℝ) * (2 / a') ^ word.length)) *
            delta⁻¹ ^ (N₁ + (m + 1) * word.length) * W ^ (N₁ + (m + 1) * word.length) *
            Real.exp (-(a' / 2 * 2 ^ p)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdpow hKc)
              (pow_nonneg hWpos.le _)) (Real.exp_pos _).le
  · refine ⟨0, 1, 0, by norm_num, ?_⟩
    intro p W delta x hW hdelta hdelta1 hpole _htrans _hbox hx hx' hbin _hscale hshift
    let B := smallBasePres g (fastChartData A) ν hν
    let P₀ := B.withRoomValue
      (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν false p)
      (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν false p)
      (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν false p)
      (AnalyticOnNhd.mono (smallValue_analytic_wide G g I κ aword ν false p)
        (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν false p))
    let P₁ := B.withRoomValue
      (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν true p)
      (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν true p)
      (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν true p)
      (AnalyticOnNhd.mono (smallValue_analytic_wide G g I κ aword ν true p)
        (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν true p))
    have hP₀ : P₀.value = fun _ => (0 : ℂ) := by
      funext y
      dsimp [P₀, B, FlagPresentation.withRoomValue]
      exact smallStage_value_zero_of_not_charge g aword κ.cutoff κ.gevrey ν false p hcharge y
    have hP₁ : P₁.value = fun _ => (0 : ℂ) := by
      funext y
      dsimp [P₁, B, FlagPresentation.withRoomValue]
      exact smallStage_value_zero_of_not_charge g aword κ.cutoff κ.gevrey ν true p hcharge y
    have hE₀ := smallStage_extract_zero P₀ hP₀ (g.ratioNode.val + 1) g.ratioNode.isLt α
    have hE₁ := smallStage_extract_zero P₁ hP₁ (g.ratioNode.val + 1) g.ratioNode.isLt α
    have hdiff :
        (fun y => P₀.extract (g.ratioNode.val + 1) g.ratioNode.isLt α y -
            P₁.extract (g.ratioNode.val + 1) g.ratioNode.isLt α y) = fun _ => (0 : ℂ) := by
      funext y
      simp [hE₀, hE₁]
    change ‖complexIndependentJet word
      (fun y => P₀.extract (g.ratioNode.val + 1) g.ratioNode.isLt α y -
        P₁.extract (g.ratioNode.val + 1) g.ratioNode.isLt α y) x‖ ≤ _
    rw [hdiff]
    rw [smallStage_complexIndependentJet_zero]
    simp

end Hilbert16.MixedLayers
