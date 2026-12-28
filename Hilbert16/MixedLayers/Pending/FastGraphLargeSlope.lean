import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateComposition
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedLeftCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRightCost
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartBasics
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.FastChartSeries
import Hilbert16.MixedLayers.FastFormalOperatorDefs
import Hilbert16.MixedLayers.FastGraphBound
import Hilbert16.MixedLayers.FastNormDefs
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.CompositionSeries
import Hilbert16.MixedLayers.Pending.FastGraphFix
import Hilbert16.MixedLayers.Pending.FieldRowNorm
import Hilbert16.MixedLayers.Pending.ImbalanceDegreeBound
import Hilbert16.MixedLayers.Pending.SnormCoeff
import Hilbert16.MixedLayers.Pending.SnormLeCoeff
import Hilbert16.MixedLayers.Pending.SnormVcompStrict
noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped ENNReal NNReal

private theorem fastGraphLargeSlope_imbalance_norm_le_degree
    (S : MixedSpec) (μ : MixedFastIndex S) :
    ‖(mixedChartImbalance S μ : ℂ)‖ ≤
      (fastImbalanceSize S : ℝ) * (additiveFastDegree μ : ℝ) := by
  classical
  have hleft (j : Fin S.left.count) :
      ‖(S.left.intercept j : ℂ)‖ ≤ (fastImbalanceSize S : ℝ) := by
    have hsingle : ‖(S.left.intercept j : ℂ)‖₊ ≤
        ∑ i, ‖(S.left.intercept i : ℂ)‖₊ :=
      Finset.single_le_sum (f := fun i : Fin S.left.count =>
        ‖(S.left.intercept i : ℂ)‖₊) (fun i hi => by positivity) (Finset.mem_univ j)
    have htotal : (∑ i, ‖(S.left.intercept i : ℂ)‖₊) ≤ fastImbalanceSize S := by
      unfold fastImbalanceSize
      have hpos : (0 : NNReal) ≤ ∑ i : Fin S.right.count,
          ‖(S.right.intercept i : ℂ)‖₊ :=
        Finset.sum_nonneg (fun i hi => by positivity)
      calc
        (∑ i, ‖(S.left.intercept i : ℂ)‖₊) = 0 +
            ∑ i, ‖(S.left.intercept i : ℂ)‖₊ := by simp
        _ ≤ 1 + ∑ i, ‖(S.left.intercept i : ℂ)‖₊ := by
          simpa [add_comm] using
            add_le_add_right (by norm_num : (0 : NNReal) ≤ 1)
              (∑ i, ‖(S.left.intercept i : ℂ)‖₊)
        _ ≤ 1 + (∑ i, ‖(S.left.intercept i : ℂ)‖₊) +
            ∑ i, ‖(S.right.intercept i : ℂ)‖₊ := by
          simpa using add_le_add_left hpos
            (1 + ∑ i, ‖(S.left.intercept i : ℂ)‖₊)
    have hNN : ‖(S.left.intercept j : ℂ)‖₊ ≤ fastImbalanceSize S := hsingle.trans htotal
    have hNNR : (‖(S.left.intercept j : ℂ)‖₊ : ℝ) ≤ (fastImbalanceSize S : ℝ) :=
      NNReal.coe_le_coe.mpr hNN
    simpa only [coe_nnnorm, Complex.norm_ratCast, ← Rat.norm_cast_real,
      Real.norm_eq_abs] using hNNR
  have hright (j : Fin S.right.count) :
      ‖(S.right.intercept j : ℂ)‖ ≤ (fastImbalanceSize S : ℝ) := by
    have hsingle : ‖(S.right.intercept j : ℂ)‖₊ ≤
        ∑ i, ‖(S.right.intercept i : ℂ)‖₊ :=
      Finset.single_le_sum (f := fun i : Fin S.right.count =>
        ‖(S.right.intercept i : ℂ)‖₊) (fun i hi => by positivity) (Finset.mem_univ j)
    have htotal : (∑ i, ‖(S.right.intercept i : ℂ)‖₊) ≤ fastImbalanceSize S := by
      unfold fastImbalanceSize
      have hpos : (0 : NNReal) ≤ ∑ i : Fin S.left.count,
          ‖(S.left.intercept i : ℂ)‖₊ :=
        Finset.sum_nonneg (fun i hi => by positivity)
      calc
        (∑ i, ‖(S.right.intercept i : ℂ)‖₊) = 0 +
            ∑ i, ‖(S.right.intercept i : ℂ)‖₊ := by simp
        _ ≤ 1 + (∑ i, ‖(S.left.intercept i : ℂ)‖₊) +
            ∑ i, ‖(S.right.intercept i : ℂ)‖₊ := by
          simpa only [zero_add, add_assoc, add_comm] using
            add_le_add_right (show (0 : NNReal) ≤
              1 + ∑ i, ‖(S.left.intercept i : ℂ)‖₊ by positivity)
              (∑ i, ‖(S.right.intercept i : ℂ)‖₊)
    have hNN : ‖(S.right.intercept j : ℂ)‖₊ ≤ fastImbalanceSize S := hsingle.trans htotal
    have hNNR : (‖(S.right.intercept j : ℂ)‖₊ : ℝ) ≤ (fastImbalanceSize S : ℝ) :=
      NNReal.coe_le_coe.mpr hNN
    simpa only [coe_nnnorm, Complex.norm_ratCast, ← Rat.norm_cast_real,
      Real.norm_eq_abs] using hNNR
  have hleftCost :
      ‖(mixedLeftCost S false μ : ℂ)‖ ≤ (fastImbalanceSize S : ℝ) *
        (∑ j : Fin S.left.count, (μ (Fin.castAdd S.right.count j) : ℝ)) := by
    change ‖((∑ j : Fin S.left.count,
        S.left.intercept j * (μ (Fin.castAdd S.right.count j) : ℚ) : ℚ) : ℂ)‖ ≤ _
    rw [Rat.cast_sum]
    push_cast
    calc
      _ ≤ ∑ j : Fin S.left.count,
          ‖(S.left.intercept j : ℂ) * (μ (Fin.castAdd S.right.count j) : ℂ)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ j : Fin S.left.count,
          (fastImbalanceSize S : ℝ) * (μ (Fin.castAdd S.right.count j) : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        have hcast :
            ‖(S.left.intercept j : ℂ) * (μ (Fin.castAdd S.right.count j) : ℂ)‖ =
              ‖(S.left.intercept j : ℂ)‖ * (μ (Fin.castAdd S.right.count j) : ℝ) := by
          rw [norm_mul]
          simp
        rw [hcast]
        exact mul_le_mul_of_nonneg_right (hleft j) (Nat.cast_nonneg _)
      _ = (fastImbalanceSize S : ℝ) *
          (∑ j : Fin S.left.count, (μ (Fin.castAdd S.right.count j) : ℝ)) := by
        rw [← Finset.mul_sum]
  have hrightCost :
      ‖(mixedRightCost S false μ : ℂ)‖ ≤ (fastImbalanceSize S : ℝ) *
        (∑ j : Fin S.right.count, (μ (Fin.natAdd S.left.count j) : ℝ)) := by
    change ‖((∑ j : Fin S.right.count,
        S.right.intercept j * (μ (Fin.natAdd S.left.count j) : ℚ) : ℚ) : ℂ)‖ ≤ _
    rw [Rat.cast_sum]
    push_cast
    calc
      _ ≤ ∑ j : Fin S.right.count,
          ‖(S.right.intercept j : ℂ) * (μ (Fin.natAdd S.left.count j) : ℂ)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ j : Fin S.right.count,
          (fastImbalanceSize S : ℝ) * (μ (Fin.natAdd S.left.count j) : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        have hcast :
            ‖(S.right.intercept j : ℂ) * (μ (Fin.natAdd S.left.count j) : ℂ)‖ =
              ‖(S.right.intercept j : ℂ)‖ * (μ (Fin.natAdd S.left.count j) : ℝ) := by
          rw [norm_mul]
          simp
        rw [hcast]
        exact mul_le_mul_of_nonneg_right (hright j) (Nat.cast_nonneg _)
      _ = (fastImbalanceSize S : ℝ) *
          (∑ j : Fin S.right.count, (μ (Fin.natAdd S.left.count j) : ℝ)) := by
        rw [← Finset.mul_sum]
  change ‖((mixedRightCost S false μ - mixedLeftCost S false μ : ℚ) : ℂ)‖ ≤ _
  rw [Rat.cast_sub]
  calc
    _ ≤ ‖(mixedRightCost S false μ : ℂ)‖ +
        ‖(mixedLeftCost S false μ : ℂ)‖ := norm_sub_le _ _
    _ ≤ (fastImbalanceSize S : ℝ) *
          (∑ j : Fin S.right.count, (μ (Fin.natAdd S.left.count j) : ℝ)) +
        (fastImbalanceSize S : ℝ) *
          (∑ j : Fin S.left.count, (μ (Fin.castAdd S.right.count j) : ℝ)) :=
      add_le_add hrightCost hleftCost
    _ = (fastImbalanceSize S : ℝ) * (additiveFastDegree μ : ℝ) := by
      calc
        _ = (fastImbalanceSize S : ℝ) *
            ((∑ j : Fin S.right.count, (μ (Fin.natAdd S.left.count j) : ℝ)) +
              ∑ j : Fin S.left.count, (μ (Fin.castAdd S.right.count j) : ℝ)) := by ring
        _ = (fastImbalanceSize S : ℝ) * (additiveFastDegree μ : ℝ) := by
          congr 1
          simp only [additiveFastDegree, Fin.sum_univ_add, Nat.cast_sum, Nat.cast_add,
            Fin.append_left, Fin.append_right]
          ring

/- Proof sketch. Follow `fastGraph_snorm_le` (FastGraphBound.lean) with the lower set
`T := degLE Set.univ D` (`isLowerSet_degLE`) instead of `leftSet S N`, the weight `w.toNNReal`,
`q := 2 w / profileRadius ≤ 1/2` and `ε := stateRadius / 4` (so `(2 / stateRadius) ε = 1/2`).
Divisor: for `μ ≠ 0` with `additiveFastDegree μ ≤ D`, `‖imbW S μ‖ ≤ Λ D ≤ ‖c‖ / 2`
(`fastGraphLargeSlope_imbalance_norm_le_degree`, `hD`), so `‖c‖ / 2 ≤ ‖(mixedChartImbalance S μ : ℂ) + c‖`; with
`fastGraphCoeff_fix`, `mixedStateComposition_eq_cf` this gives `‖φ_μ‖ ≤ (2/‖c‖) ‖cf (vcomp g φ) μ‖`
(`‖c‖ > 0` from `hbig` and `S.field.bound_positive`). Induct on `D' ≤ D` as there
(`snorm_vcomp_le_strict`, `snorm_fieldSer_le`): `snorm ≤ (2/‖c‖) · 2 B δ` with
`δ = (1-q)⁻¹ ^ n - 1 ≤ 2 ^ n`, which is `≤ stateRadius / 16 ≤ ε` by `hbig`. Finally `coeff_le_snorm`
at `μ` and convert from `ℝ≥0∞`. -/
/-- At a large complex slope the graph coefficients of bounded fast degree have a fixed weighted bound,
with no sector condition on the slope. Source: `08-mixed.tex:817–823,1094–1103`. -/
theorem fastGraphCoeff_norm_le_of_large_slope (S : MixedSpec) (h : S.damped = true)
    {η : ComplexSpace S.ordinaryDimension}
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius)
    {w : ℝ} (hw0 : 0 ≤ w) (hw : 4 * w ≤ S.profileRadius) {c : ℂ} {D : ℕ}
    (hD : 2 * (fastImbalanceSize S : ℝ) * D ≤ ‖c‖)
    (hbig : 64 * S.field.bound * 2 ^ (S.left.count + S.right.count) / S.stateRadius ≤ ‖c‖)
    (μ : MixedFastIndex S) (hμ : additiveFastDegree μ ≤ D) :
    ‖fastGraphCoeff S c η μ‖ * w ^ additiveFastDegree μ ≤ S.stateRadius / 4 := by
  classical
  let n := S.left.count + S.right.count
  let w₀ : ℝ≥0 := w.toNNReal
  let q : ℝ≥0 := (2 * (w₀ : ℝ) / S.profileRadius).toNNReal
  let B : ℝ≥0∞ := (S.field.bound.toNNReal : ℝ≥0∞)
  let σ₀ : ℝ≥0 := (2 / S.stateRadius).toNNReal
  let σ : ℝ≥0∞ := (σ₀ : ℝ≥0∞)
  let ε₀ : ℝ≥0 := (S.stateRadius / 4).toNNReal
  let ε : ℝ≥0∞ := (ε₀ : ℝ≥0∞)
  let δ : ℝ≥0∞ := ((1 - (q : ℝ≥0∞))⁻¹) ^ n - 1
  let K : ℝ≥0 := (2 / ‖c‖).toNNReal
  let φ : FastSeries n := ser (fastGraphCoeff S c η)

  have hw₀ : (w₀ : ℝ) = w := Real.coe_toNNReal _ hw0
  have hq : (q : ℝ) = 2 * (w₀ : ℝ) / S.profileRadius := by
    dsimp [q]
    exact Real.coe_toNNReal _ (div_nonneg (mul_nonneg (by norm_num) (NNReal.coe_nonneg _))
      S.profileRadius_positive.le)
  have hqhalf : (q : ℝ) ≤ 1 / 2 := by
    rw [hq, div_le_iff₀ S.profileRadius_positive]
    nlinarith [hw, hw₀]
  have hqhalfNN : q ≤ (1 / 2 : ℝ≥0) := NNReal.coe_le_coe.mp hqhalf
  have hq1 : q < 1 := hqhalfNN.trans_lt (by norm_num)
  have hqENN : (q : ℝ≥0∞) ≤ 1 / 2 := by
    simpa using (ENNReal.coe_le_coe.mpr hqhalfNN)

  have hσ₀ : (σ₀ : ℝ) = 2 / S.stateRadius := by
    exact Real.coe_toNNReal _ (div_nonneg (by norm_num) S.stateRadius_positive.le)
  have hε₀ : (ε₀ : ℝ) = S.stateRadius / 4 := by
    exact Real.coe_toNNReal _ (div_nonneg S.stateRadius_positive.le (by norm_num))
  have hσε : σ₀ * ε₀ = (1 / 2 : ℝ≥0) := by
    apply NNReal.coe_injective
    rw [NNReal.coe_mul, hσ₀, hε₀]
    field_simp [S.stateRadius_positive.ne']
    <;> norm_num
  have hσε' : σ * ε ≤ 1 / 2 := by
    rw [← ENNReal.coe_mul, hσε]
    norm_num

  have hq_lt : (q : ℝ≥0∞) < 1 := hqENN.trans_lt (by norm_num)
  have hq_le : (q : ℝ≥0∞) ≤ 1 := hqENN.trans (by norm_num)
  have hden : (1 : ℝ≥0∞) / 2 ≤ 1 - (q : ℝ≥0∞) := by
    rw [ENNReal.le_sub_iff_add_le_right
      (ne_of_lt (hqENN.trans_lt (by norm_num))) hq_le]
    calc
      (1 : ℝ≥0∞) / 2 + (q : ℝ≥0∞) ≤ 1 / 2 + 1 / 2 := by gcongr
      _ = 1 := ENNReal.add_halves 1
  have hinv : (1 - (q : ℝ≥0∞))⁻¹ ≤ 2 := by
    calc
      (1 - (q : ℝ≥0∞))⁻¹ ≤ ((1 : ℝ≥0∞) / 2)⁻¹ := ENNReal.inv_le_inv.mpr hden
      _ = 2 := by norm_num
  have hδ : δ ≤ (2 : ℝ≥0∞) ^ n := by
    dsimp [δ]
    calc
      (1 - (q : ℝ≥0∞))⁻¹ ^ n - 1 ≤ (1 - (q : ℝ≥0∞))⁻¹ ^ n := tsub_le_self
      _ ≤ (2 : ℝ≥0∞) ^ n := pow_le_pow_left' hinv n

  have hT : IsLowerSet (Set.univ : Set (MixedFastIndex S)) := by
    intro ν μ hνμ hμ
    trivial
  have hφ0 : fastGraphCoeff S c η 0 = 0 := by
    rw [fastGraphCoeff_fix]
    simp [fastGraphStep]

  have hcpos : 0 < ‖c‖ := by
    have hpositive : 0 < 64 * S.field.bound * 2 ^ n / S.stateRadius := by
      apply div_pos
      · positivity [S.field.bound_positive]
      · exact S.stateRadius_positive
    exact lt_of_lt_of_le hpositive hbig
  have hK : (K : ℝ) = 2 / ‖c‖ := by
    dsimp [K]
    exact Real.coe_toNNReal _ (div_nonneg (by norm_num) (norm_nonneg c))

  have hdivisor {ν : MixedFastIndex S} (hν : additiveFastDegree ν ≤ D) :
      ‖c‖ / 2 ≤ ‖(mixedChartImbalance S ν : ℂ) + c‖ := by
    have hdegree : (additiveFastDegree ν : ℝ) ≤ D := by exact_mod_cast hν
    have himb' : ‖(mixedChartImbalance S ν : ℂ)‖ ≤
        (fastImbalanceSize S : ℝ) * (additiveFastDegree ν : ℝ) := by
      exact fastGraphLargeSlope_imbalance_norm_le_degree S ν
    have himb'' : ‖(mixedChartImbalance S ν : ℂ)‖ ≤ ‖c‖ / 2 := by
      calc
        ‖(mixedChartImbalance S ν : ℂ)‖ ≤
            (fastImbalanceSize S : ℝ) * (additiveFastDegree ν : ℝ) := himb'
        _ ≤ (fastImbalanceSize S : ℝ) * D :=
          mul_le_mul_of_nonneg_left hdegree (NNReal.coe_nonneg _)
        _ ≤ ‖c‖ / 2 := by nlinarith [hD]
    have htriangle : ‖c‖ ≤
        ‖(mixedChartImbalance S ν : ℂ) + c‖ + ‖(mixedChartImbalance S ν : ℂ)‖ := by
      calc
        ‖c‖ = ‖((mixedChartImbalance S ν : ℂ) + c) +
            -(mixedChartImbalance S ν : ℂ)‖ := by congr 1 <;> ring
        _ ≤ ‖(mixedChartImbalance S ν : ℂ) + c‖ +
            ‖-(mixedChartImbalance S ν : ℂ)‖ := norm_add_le _ _
        _ = ‖(mixedChartImbalance S ν : ℂ) + c‖ +
            ‖(mixedChartImbalance S ν : ℂ)‖ := by rw [norm_neg]
    linarith

  have hcoeff (ν : MixedFastIndex S) (hν : additiveFastDegree ν ≤ D) :
      ‖cf φ ν‖ ≤ (K : ℝ) * ‖cf (vcomp (fieldSer S η) φ) ν‖ := by
    by_cases hν0 : ν = 0
    · subst ν
      have hcf0 : cf φ 0 = 0 := by simpa [φ, cf_ser] using hφ0
      rw [hcf0]
      simpa using mul_nonneg (NNReal.coe_nonneg K)
        (norm_nonneg (cf (vcomp (fieldSer S η) φ) 0))
    · have hdiv := hdivisor hν
      have hdivpos : 0 < ‖(mixedChartImbalance S ν : ℂ) + c‖ :=
        lt_of_lt_of_le (div_pos hcpos (by norm_num)) hdiv
      have hratio : ‖c‖ / ‖(mixedChartImbalance S ν : ℂ) + c‖ ≤ 2 := by
        apply (div_le_iff₀ hdivpos).2
        nlinarith [hdiv]
      have hinv : (1 : ℝ) / ‖(mixedChartImbalance S ν : ℂ) + c‖ ≤ 2 / ‖c‖ := by
        apply (le_div_iff₀ hcpos).2
        calc
          (1 / ‖(mixedChartImbalance S ν : ℂ) + c‖) * ‖c‖ =
              ‖c‖ / ‖(mixedChartImbalance S ν : ℂ) + c‖ := by ring
          _ ≤ 2 := hratio
      have hφcoeff : cf φ ν = fastGraphCoeff S c η ν := by simp [φ, cf_ser]
      rw [hφcoeff, fastGraphCoeff_fix, fastGraphStep, if_neg hν0]
      rw [mixedStateComposition_eq_cf S (fastField S η) hφ0 ν]
      change ‖cf (vcomp (fieldSer S η) φ) ν /
          ((mixedChartImbalance S ν : ℂ) + c)‖ ≤ _
      rw [norm_div]
      rw [hK]
      calc
        ‖cf (vcomp (fieldSer S η) φ) ν‖ /
            ‖(mixedChartImbalance S ν : ℂ) + c‖ =
            (1 / ‖(mixedChartImbalance S ν : ℂ) + c‖) *
              ‖cf (vcomp (fieldSer S η) φ) ν‖ := by ring
        _ ≤ (2 / ‖c‖) * ‖cf (vcomp (fieldSer S η) φ) ν‖ :=
          mul_le_mul_of_nonneg_right hinv (norm_nonneg _)

  have htarget : (2 / ‖c‖) * (2 * S.field.bound * (2 : ℝ) ^ n) ≤
      S.stateRadius / 16 := by
    have hbig' : 64 * S.field.bound * (2 : ℝ) ^ n ≤ ‖c‖ * S.stateRadius :=
      (div_le_iff₀ S.stateRadius_positive).mp hbig
    calc
      (2 / ‖c‖) * (2 * S.field.bound * (2 : ℝ) ^ n) =
          (2 * (2 * S.field.bound * (2 : ℝ) ^ n)) / ‖c‖ := by ring
      _ ≤ S.stateRadius / 16 := by
        apply (div_le_iff₀ hcpos).2
        nlinarith [hbig']
  have hKbound : K * (2 * S.field.bound.toNNReal * (2 : ℝ≥0) ^ n) ≤
      (S.stateRadius / 16).toNNReal := by
    apply NNReal.coe_le_coe.mp
    have h16 : ((S.stateRadius / 16).toNNReal : ℝ) = S.stateRadius / 16 := by
      exact Real.coe_toNNReal _ (div_nonneg S.stateRadius_positive.le (by norm_num))
    simpa [NNReal.coe_mul, NNReal.coe_pow, hK,
      Real.coe_toNNReal _ S.field.bound_positive.le, h16] using htarget
  have hKboundENN : (K : ℝ≥0∞) * (2 * B * (2 : ℝ≥0∞) ^ n) ≤
      ((S.stateRadius / 16).toNNReal : ℝ≥0∞) := by
    apply ENNReal.coe_le_coe.mpr
    simpa [B, ENNReal.coe_mul, ENNReal.coe_pow] using hKbound
  have h16leε : ((S.stateRadius / 16).toNNReal : ℝ≥0∞) ≤ ε := by
    apply ENNReal.coe_le_coe.mpr
    apply NNReal.coe_le_coe.mp
    rw [Real.coe_toNNReal _ (div_nonneg S.stateRadius_positive.le (by norm_num)), hε₀]
    linarith [S.stateRadius_positive]
  have htotal : (K : ℝ≥0∞) * (2 * B * δ) ≤ ε := by
    calc
      (K : ℝ≥0∞) * (2 * B * δ) ≤ (K : ℝ≥0∞) * (2 * B * (2 : ℝ≥0∞) ^ n) := by
        gcongr
      _ ≤ ((S.stateRadius / 16).toNNReal : ℝ≥0∞) := hKboundENN
      _ ≤ ε := h16leε

  have hbound : ∀ m, m ≤ D →
      snorm (degLE (Set.univ : Set (MixedFastIndex S)) m) w₀ φ ≤ ε := by
    intro m
    induction m with
    | zero =>
        intro _
        have hzero := snorm_le_of_coeff_le
          (T := degLE (Set.univ : Set (MixedFastIndex S)) 0) (w := w₀)
          (s := φ) (t := φ) (K := 0) (by
            intro ν hν
            have hν0 : ν = 0 := by
              funext i
              have hdegree : additiveFastDegree ν = 0 := Nat.le_zero.mp hν.2
              exact (Finset.sum_eq_zero_iff.mp hdegree) i (Finset.mem_univ i)
            subst ν
            have hcf0 : cf φ 0 = 0 := by simpa [φ, cf_ser] using hφ0
            rw [hcf0]
            simp)
        simp only [ENNReal.coe_zero, zero_mul, nonpos_iff_eq_zero] at hzero
        rw [hzero]
        exact bot_le
    | succ m ih =>
        intro hm
        have ihm : snorm (degLE (Set.univ : Set (MixedFastIndex S)) m) w₀ φ ≤ ε :=
          ih (by omega)
        have hstep := snorm_le_of_coeff_le
          (T := degLE (Set.univ : Set (MixedFastIndex S)) (m + 1)) (w := w₀)
          (s := φ) (t := vcomp (fieldSer S η) φ) (K := K)
          (fun ν hν => hcoeff ν (le_trans hν.2 (by omega)))
        have hcomp := snorm_vcomp_le_strict hT w₀ (coeff_zero_fieldSer S η) φ m
        have hrow : ∀ j : ℕ,
            snorm (degLE (Set.univ : Set (MixedFastIndex S)) (m + 1)) w₀
              (PowerSeries.coeff j (fieldSer S η)) ≤ B * σ ^ j * δ := by
          intro j
          simpa [B, σ, δ] using
            (snorm_fieldSer_le S h hη
              (degLE (Set.univ : Set (MixedFastIndex S)) (m + 1)) w₀ q hq hq1 j)
        have hsum : (∑' j : ℕ,
            snorm (degLE (Set.univ : Set (MixedFastIndex S)) (m + 1)) w₀
              (PowerSeries.coeff j (fieldSer S η)) *
                snorm (degLE (Set.univ : Set (MixedFastIndex S)) m) w₀ φ ^ j) ≤
              2 * B * δ := by
          calc
            _ ≤ ∑' j : ℕ, B * δ * (σ * ε) ^ j := by
              refine ENNReal.tsum_le_tsum fun j => ?_
              calc
                _ ≤ B * σ ^ j * δ * ε ^ j :=
                  mul_le_mul' (hrow j) (pow_le_pow_left' ihm j)
                _ = B * δ * (σ * ε) ^ j := by rw [mul_pow]; ring
            _ = B * δ * (1 - σ * ε)⁻¹ := by
              rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
            _ ≤ B * δ * 2 := by
              gcongr
              have hgeom : (1 : ℝ≥0∞) / 2 ≤ 1 - σ * ε := by
                rw [ENNReal.le_sub_iff_add_le_right
                  (ne_of_lt (hσε'.trans_lt (by norm_num))) (hσε'.trans (by norm_num))]
                calc
                  (1 : ℝ≥0∞) / 2 + σ * ε ≤ 1 / 2 + 1 / 2 := by gcongr
                  _ = 1 := ENNReal.add_halves 1
              calc
                (1 - σ * ε)⁻¹ ≤ ((1 : ℝ≥0∞) / 2)⁻¹ := ENNReal.inv_le_inv.mpr hgeom
                _ = 2 := by norm_num
            _ = 2 * B * δ := by ring
        calc
          snorm (degLE (Set.univ : Set (MixedFastIndex S)) (m + 1)) w₀ φ ≤
              (K : ℝ≥0∞) * snorm
                (degLE (Set.univ : Set (MixedFastIndex S)) (m + 1)) w₀
                  (vcomp (fieldSer S η) φ) := hstep
          _ ≤ (K : ℝ≥0∞) * (2 * B * δ) := by gcongr; exact hcomp.trans hsum
          _ ≤ ε := htotal

  have hsnorm : snorm (degLE (Set.univ : Set (MixedFastIndex S)) D) w₀ φ ≤ ε :=
    hbound D le_rfl
  have hcoeffBound : (‖cf φ μ‖₊ : ℝ≥0∞) *
      (w₀ : ℝ≥0∞) ^ additiveFastDegree μ ≤ ε := by
    exact (coeff_le_snorm (degLE (Set.univ : Set (MixedFastIndex S)) D) w₀ φ
      ⟨Set.mem_univ _, hμ⟩).trans hsnorm
  have hcoeffBound' : ‖cf φ μ‖₊ * w₀ ^ additiveFastDegree μ ≤ ε₀ := by
    apply ENNReal.coe_le_coe.mp
    simpa [ε] using hcoeffBound
  have hcoeffReal : ‖fastGraphCoeff S c η μ‖ * w ^ additiveFastDegree μ ≤
      S.stateRadius / 4 := by
    have hreal : (‖cf φ μ‖₊ : ℝ) * (w₀ : ℝ) ^ additiveFastDegree μ ≤ (ε₀ : ℝ) := by
      exact_mod_cast hcoeffBound'
    rw [hw₀, hε₀] at hreal
    simpa [coe_nnnorm, φ, cf_ser] using hreal
  exact hcoeffReal

end Hilbert16.MixedLayers
