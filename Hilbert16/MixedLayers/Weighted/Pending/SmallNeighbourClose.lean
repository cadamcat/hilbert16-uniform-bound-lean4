import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.InputCount
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedEventCoefficient
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Weight
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ExactZeroCharts.ComplexJetCauchy
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.Pending.MixedCentralFacts
import Hilbert16.MixedLayers.Pending.SmallActualMajorant
import Hilbert16.MixedLayers.Pending.SmallWeightRoomNorm
import Hilbert16.MixedLayers.RetainedMeromorphicDefs
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallActualDefs
import Hilbert16.MixedLayers.SmallActualSumDefs
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
import Hilbert16.MixedLayers.SmallNormalDefs
import Hilbert16.MixedLayers.SmallPreChartBase
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.SmallResidueDefs
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastJetParamAnalytic
import Hilbert16.MixedLayers.Weighted.Pending.FastTaylorFalse.Freeze
import Hilbert16.MixedLayers.Weighted.Pending.FastTaylorFalse.JointCauchy
import Hilbert16.MixedLayers.Weighted.Pending.SmallExtractSmall
import Hilbert16.MixedLayers.Weighted.Pending.SmallNeighbourClose.Arith
import Hilbert16.MixedLayers.Weighted.Pending.SmallNeighbourClose.PointFacts
import Hilbert16.MixedLayers.Weighted.Pending.SmallNeighbourClose.RatioBall
import Hilbert16.MixedLayers.Weighted.Pending.SmallNeighbourClose.RoomFacts
import Hilbert16.MixedLayers.Weighted.Pending.SmallNeighbourClose.ShiftMotion
import Hilbert16.MixedLayers.Weighted.Pending.SmallNeighbourClose.TruncCoeff
import Hilbert16.MixedLayers.Weighted.Pending.SmallOmegaPos
import Hilbert16.MixedLayers.Weighted.Pending.SmallRoomOpen
import Hilbert16.MixedLayers.Weighted.Pending.SmallRoomSubWide
import Hilbert16.MixedLayers.Weighted.Pending.SmallStageClose.Basic
import Hilbert16.MixedLayers.Weighted.Pending.SmallTaylorOff
import Hilbert16.MixedLayers.Weighted.Pending.SmallValueAnalytic
import Hilbert16.MixedLayers.Weighted.Pending.SmallWideRoomOpen
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.MixedLayers.Weighted.SmallSlotDefs
import Hilbert16.OneRateLayers.CoefficientBasics
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.NormalResidualDefs
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
import Hilbert16.OneRateLayers.Pending.ExtractSum
import Hilbert16.OneRateLayers.Pending.FlagScalePerturb
import Hilbert16.OneRateLayers.Pending.InverseClockArgument
import Hilbert16.OneRateLayers.Pending.MatchesFinite
import Hilbert16.OneRateLayers.Pending.WeightedVanishing
import Hilbert16.Retest.PrefixSupport
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem mixedOutputJet_zero (C : MixedCertificate K S) :
    ∀ word : List (Fin a),
      mixedOutputJet C (fun _ => (0 : ℂ)) word = fun _ => 0 := by
  intro word
  induction word with
  | nil => rfl
  | cons j rest ih =>
      funext x
      simp [mixedOutputJet, ih]

private theorem smallValue_zero_of_not_charge {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (word : List (Fin a))
    (ε ε' ν : ℝ) (s : Bool) (p : ℤ) (hν : ν ∉ smallChargeSet S) :
    ∀ y, smallValue g (fastChartData A) word ε ε' ν s p y = 0 := by
  intro y
  change mixedOutputJet C (smallValueShift g (fastChartData A) ε ε' ν s p y) word 0 = 0
  have hshift : smallValueShift g (fastChartData A) ε ε' ν s p y = fun _ => 0 := by
    funext v
    simp [smallValueShift, smallBaseValueAt, hν]
  rw [hshift]
  simpa using congrFun (mixedOutputJet_zero C word) 0

private theorem complexIndependentJet_zero {N : ℕ}
    (word : List (ComplexDerivativeSlot N)) :
    complexIndependentJet word (fun _ => (0 : ℂ)) = fun _ => 0 := by
  induction word with
  | nil => rfl
  | cons j rest ih =>
      funext x
      simp [complexIndependentJet, ih]

private theorem presentation_extract_zero {E : FlagChartExtension D}
    (P : FlagPresentation E) (j : ℕ) (hj : j ≤ m) (α : Space j)
    (hP : P.value = fun _ => (0 : ℂ)) :
    P.extract j hj α = fun _ => 0 := by
  funext x
  simp [FlagPresentation.extract, smallTaylorCoeff, hP]

private theorem fastCutoff_tendsto_atTop {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun p : ℤ => fastCutoff ε p) atTop atTop := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcast : Tendsto (fun p : ℤ => (p : ℝ)) atTop atTop := tendsto_intCast_atTop_atTop
  have hlinear : Tendsto (fun p : ℤ => (p : ℝ) * Real.log 2) atTop atTop :=
    hcast.atTop_mul_const hlog
  have hexp : Tendsto (fun p : ℤ => Real.exp ((p : ℝ) * Real.log 2)) atTop atTop :=
    Real.tendsto_exp_atTop.comp hlinear
  have hpow : Tendsto (fun p : ℤ => (2 : ℝ) ^ p) atTop atTop := by
    have heq : (fun p : ℤ => (2 : ℝ) ^ p) = fun p : ℤ => Real.exp ((p : ℝ) * Real.log 2) := by
      funext p
      rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring
    simpa only [heq] using hexp
  have hscaled : Tendsto (fun p : ℤ => ε * (2 : ℝ) ^ p) atTop atTop :=
    Tendsto.const_mul_atTop hε hpow
  have hfloor : Tendsto (fun p : ℤ => ⌊ε * (2 : ℝ) ^ p⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp hscaled
  refine tendsto_atTop_mono' atTop ?_ hfloor
  filter_upwards with p
  simp [fastCutoff]

private theorem smallRetainedSum_cutoff_diff_bound {S : MixedSpec}
    (G : MixedTreeCoefficients S) (I : MixedSmallInputs G) (ν : ℝ) (hν : 0 ≤ ν)
    (l M M' : ℕ) (hMM : M ≤ M')
    (w : ℂ × (ℂ × MixedCoefficientPoint S))
    (hw : w ∈ mixedSmallActualRoom G (64 * mixedContourBase (mixedRoomData S))) :
    ‖smallRetainedSum S ν l M' w - smallRetainedSum S ν l M w‖ ≤
      ∑' i : MixedSmallActualIndex S,
        if M < i.1 ∧ i.1 ≤ M' then mixedSmallActualMajorant G ν i else 0 := by
  classical
  let f : MixedSmallActualIndex S → ℂ := fun i =>
    if i.1 ≤ M' then mixedSmallActualTerm S ν l i w else 0
  let g : MixedSmallActualIndex S → ℂ := fun i =>
    if i.1 ≤ M then mixedSmallActualTerm S ν l i w else 0
  let H : MixedSmallActualIndex S → ℝ := fun i =>
    if M < i.1 ∧ i.1 ≤ M' then mixedSmallActualMajorant G ν i else 0
  have hnonneg (i : MixedSmallActualIndex S) : 0 ≤ mixedSmallActualMajorant G ν i :=
    I.actual.majorant_nonnegative ν i
  have hf : Summable f := by
    apply Summable.of_norm_bounded (I.actual.majorant_summable ν)
    intro i
    by_cases hi : i.1 ≤ M'
    · simp [f, hi]
      exact I.actual.term_cone ν hν l i w hw
    · simp [f, hi, hnonneg i]
  have hg : Summable g := by
    apply Summable.of_norm_bounded (I.actual.majorant_summable ν)
    intro i
    by_cases hi : i.1 ≤ M
    · simp [g, hi]
      exact I.actual.term_cone ν hν l i w hw
    · simp [g, hi, hnonneg i]
  have hH : Summable H := by
    apply Summable.of_norm_bounded (I.actual.majorant_summable ν)
    intro i
    by_cases hi : M < i.1 ∧ i.1 ≤ M'
    · simp [H, hi, abs_of_nonneg (hnonneg i)]
    · simp [H, hi, hnonneg i]
  have hpoint (i : MixedSmallActualIndex S) : ‖f i - g i‖ ≤ H i := by
    by_cases hiM : i.1 ≤ M
    · have hiM' : i.1 ≤ M' := le_trans hiM hMM
      have hnot : ¬ M < i.1 := Nat.not_lt_of_ge hiM
      simp [f, g, H, hiM, hiM', hnot]
    · by_cases hiM' : i.1 ≤ M'
      · have hlt : M < i.1 := Nat.lt_of_not_ge hiM
        simp [f, g, H, hiM, hiM', hlt]
        exact I.actual.term_cone ν hν l i w hw
      · simp [f, g, H, hiM, hiM']
  have hdiff : Summable (fun i => f i - g i) :=
    Summable.of_norm_bounded hH (fun i => hpoint i)
  have hsumNorm : ‖∑' i, (f i - g i)‖ ≤ ∑' i, ‖f i - g i‖ :=
    norm_tsum_le_tsum_norm hdiff.norm
  have hsumMajorant : (∑' i, ‖f i - g i‖) ≤ ∑' i, H i :=
    hdiff.norm.tsum_le_tsum hpoint hH
  change ‖(∑' i, f i) - (∑' i, g i)‖ ≤ ∑' i, H i
  rw [← hf.tsum_sub hg]
  exact hsumNorm.trans hsumMajorant

private def smallTailRatio : ℝ := Real.sqrt (1 / 2 : ℝ)

private theorem smallTailRatio_spec : 0 ≤ smallTailRatio ∧ smallTailRatio < 1 := by
  constructor
  · exact Real.sqrt_nonneg _
  · have hs : smallTailRatio ^ 2 = (1 / 2 : ℝ) := by
      dsimp [smallTailRatio]
      rw [Real.sq_sqrt]
      norm_num
    have hq : 0 ≤ smallTailRatio := Real.sqrt_nonneg _
    nlinarith

private theorem smallTailRatio_pow_sq (n : ℕ) :
    (1 / 2 : ℝ) ^ n = smallTailRatio ^ n * smallTailRatio ^ n := by
  have hs := smallTailRatio_spec.1
  have hsq : smallTailRatio ^ 2 = (1 / 2 : ℝ) := by
    dsimp [smallTailRatio]
    rw [Real.sq_sqrt]
    norm_num
  calc
    (1 / 2 : ℝ) ^ n = (smallTailRatio ^ 2) ^ n := by rw [hsq]
    _ = smallTailRatio ^ (2 * n) := by rw [pow_mul]
    _ = smallTailRatio ^ (n + n) := by congr 1 <;> omega
    _ = smallTailRatio ^ n * smallTailRatio ^ n := by rw [pow_add]

private theorem mixedSmallActualMajorant_slowTail_bound {S : MixedSpec}
    (G : MixedTreeCoefficients S) (I : MixedSmallInputs G) (ν : ℝ) (M : ℕ) :
    Summable (fun i : MixedSmallActualIndex S =>
      if M < i.1 then mixedSmallActualMajorant G ν i else 0) ∧
    (∑' i : MixedSmallActualIndex S,
      if M < i.1 then mixedSmallActualMajorant G ν i else 0) ≤
      smallTailRatio ^ M *
        (∑' T : OrderedMixedTree S, mixedSmallActualMajorant G ν (0, T)) *
          (1 - smallTailRatio)⁻¹ := by
  classical
  let B : OrderedMixedTree S → ℝ := fun T => mixedSmallActualMajorant G ν (0, T)
  let q : ℝ := smallTailRatio
  have hq0 : 0 ≤ q := smallTailRatio_spec.1
  have hq1 : q < 1 := smallTailRatio_spec.2
  have hBsum : Summable B := by
    apply (I.actual.majorant_summable ν).comp_injective
    intro T T' h
    exact congrArg Prod.snd h
  have hBnonneg (T : OrderedMixedTree S) : 0 ≤ B T := by
    exact I.actual.majorant_nonnegative ν (0, T)
  have hqsum : Summable (fun n : ℕ => q ^ n) :=
    summable_geometric_of_lt_one hq0 hq1
  let f : ℕ × OrderedMixedTree S → ℝ := fun i => B i.2 * q ^ i.1
  have hf0 : ∀ i, 0 ≤ f i := by
    rintro ⟨n, T⟩
    exact mul_nonneg (hBnonneg T) (pow_nonneg hq0 n)
  have hrow : ∀ n, Summable (fun T => f (n, T)) := by
    intro n
    simpa [f, mul_comm] using hBsum.mul_left (q ^ n)
  have hrows : (fun n : ℕ => ∑' T : OrderedMixedTree S, f (n, T)) =
      fun n => (∑' T : OrderedMixedTree S, B T) * q ^ n := by
    funext n
    change (∑' T : OrderedMixedTree S, B T * q ^ n) = _
    rw [tsum_mul_right]
  have hf : Summable f := by
    rw [summable_prod_of_nonneg hf0]
    constructor
    · exact hrow
    · rw [hrows]
      exact hqsum.mul_left (∑' T : OrderedMixedTree S, B T)
  have hprod : (∑' i : ℕ × OrderedMixedTree S, f i) =
      (∑' T : OrderedMixedTree S, B T) * (∑' n : ℕ, q ^ n) := by
    rw [hf.tsum_prod' hrow, hrows, tsum_mul_left]
  have hmajor (n : ℕ) (T : OrderedMixedTree S) :
      mixedSmallActualMajorant G ν (n, T) = B T * (1 / 2 : ℝ) ^ n := by
    simp [B, mixedSmallActualMajorant, mixedSmallActualScale, mul_assoc]
  have htail : Summable (fun i : MixedSmallActualIndex S =>
      if M < i.1 then mixedSmallActualMajorant G ν i else 0) := by
    apply Summable.of_norm_bounded (I.actual.majorant_summable ν)
    intro i
    by_cases hi : M < i.1
    · simp [hi, abs_of_nonneg (I.actual.majorant_nonnegative ν i)]
    · simp [hi, I.actual.majorant_nonnegative ν i]
  have hpoint (i : MixedSmallActualIndex S) :
      (if M < i.1 then mixedSmallActualMajorant G ν i else 0) ≤ q ^ M * f i := by
    by_cases hi : M < i.1
    · have hpow : q ^ i.1 ≤ q ^ M :=
        pow_le_pow_of_le_one hq0 hq1.le (Nat.le_of_lt hi)
      rw [if_pos hi]
      rcases i with ⟨n, T⟩
      rw [hmajor, smallTailRatio_pow_sq]
      have hqnonneg : 0 ≤ q ^ n := pow_nonneg hq0 _
      calc
        B T * (q ^ n * q ^ n) = (B T * q ^ n) * q ^ n := by ring
        _ ≤ (B T * q ^ n) * q ^ M :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg (hBnonneg T) hqnonneg)
        _ = q ^ M * (B T * q ^ n) := by ring
    · rw [if_neg hi]
      exact mul_nonneg (pow_nonneg hq0 M)
        (mul_nonneg (hBnonneg i.2) (pow_nonneg hq0 i.1))
  have hbound : (∑' i : MixedSmallActualIndex S,
      if M < i.1 then mixedSmallActualMajorant G ν i else 0) ≤
      q ^ M * (∑' T : OrderedMixedTree S, B T) * (1 - q)⁻¹ := by
    calc
      _ ≤ ∑' i : MixedSmallActualIndex S, q ^ M * f i :=
        htail.tsum_le_tsum hpoint (hf.mul_left (q ^ M))
      _ = q ^ M * ∑' i : MixedSmallActualIndex S, f i := by rw [tsum_mul_left]
      _ = q ^ M * ((∑' T : OrderedMixedTree S, B T) * (∑' n : ℕ, q ^ n)) := by rw [hprod]
      _ = q ^ M * (∑' T : OrderedMixedTree S, B T) * (1 - q)⁻¹ := by
        rw [tsum_geometric_of_lt_one hq0 hq1]
        ring
  exact ⟨htail, by simpa [q, B] using hbound⟩

private theorem mixedSmallActualTerm_slow_bound {S : MixedSpec}
    (G : MixedTreeCoefficients S) (I : MixedSmallInputs G) (ν : ℝ) (hν : 0 ≤ ν)
    (l m : ℕ) (T : OrderedMixedTree S) (h d : ℂ) (pt : MixedCoefficientPoint S)
    (hh : h ∈ mixedSmallTransverse) (hd : ‖d‖ < 1 / 2)
    (hpt : pt ∈ mixedSmallCoefficientRoom G (64 * mixedContourBase (mixedRoomData S))) :
    ‖mixedSmallActualTerm S ν l (m, T) (h, (d, pt))‖ ≤
      mixedSmallActualMajorant G ν (0, T) * (‖d‖ / (‖d‖ + 1 / 2)) ^ m := by
  classical
  let r0 : ℝ := (‖d‖ + 1 / 2) / 2
  have hr0 : 0 < r0 := by dsimp [r0]; positivity
  have hr0lt : r0 < 1 / 2 := by dsimp [r0]; linarith
  have hrnorm : ‖(r0 : ℂ)‖ = r0 := by simp [Complex.norm_real, abs_of_pos hr0]
  have hroom0 : (h, ((r0 : ℂ), pt)) ∈
      mixedSmallActualRoom G (64 * mixedContourBase (mixedRoomData S)) := by
    refine ⟨hh, ?_⟩
    exact ⟨by rw [hrnorm]; exact hr0lt, hpt⟩
  let c : ℂ := if ν ∈ mixedMainCharges T.cost 0 then
    T.weight pt * mixedSmallRegularized S ν T (mixedSmallSlopeIndex S ν m) l h else 0
  have hrepr : mixedSmallActualTerm S ν l (m, T) (h, ((r0 : ℂ), pt)) = c * (r0 : ℂ) ^ m := by
    simp [mixedSmallActualTerm, c]
  have hcone := I.actual.term_cone ν hν l (m, T) (h, ((r0 : ℂ), pt)) hroom0
  have hcoeffTerm : ‖c‖ * r0 ^ m ≤ mixedSmallActualMajorant G ν (m, T) := by
    rw [hrepr, norm_mul, norm_pow, hrnorm] at hcone
    exact hcone
  have hmajor : mixedSmallActualMajorant G ν (m, T) =
      mixedSmallActualMajorant G ν (0, T) * (1 / 2 : ℝ) ^ m := by
    simp [mixedSmallActualMajorant, mixedSmallActualScale, mul_assoc]
  have hcoeff : ‖c‖ ≤ mixedSmallActualMajorant G ν (0, T) * ((1 / 2 : ℝ) / r0) ^ m := by
    have hpow : 0 < r0 ^ m := pow_pos hr0 _
    calc
      ‖c‖ = (‖c‖ * r0 ^ m) / r0 ^ m := by field_simp
      _ ≤ mixedSmallActualMajorant G ν (m, T) / r0 ^ m :=
        div_le_div_of_nonneg_right hcoeffTerm hpow.le
      _ = mixedSmallActualMajorant G ν (0, T) * ((1 / 2 : ℝ) / r0) ^ m := by
        rw [hmajor]
        calc
          mixedSmallActualMajorant G ν (0, T) * (1 / 2 : ℝ) ^ m / r0 ^ m =
              mixedSmallActualMajorant G ν (0, T) * ((1 / 2 : ℝ) ^ m / r0 ^ m) :=
            mul_div_assoc _ _ _
          _ = mixedSmallActualMajorant G ν (0, T) * ((1 / 2 : ℝ) / r0) ^ m := by
            conv_rhs => rw [div_pow]
  have hactual : mixedSmallActualTerm S ν l (m, T) (h, (d, pt)) = c * d ^ m := by
    simp [mixedSmallActualTerm, c]
  have hratio : ((1 / 2 : ℝ) / r0) * ‖d‖ = ‖d‖ / (‖d‖ + 1 / 2) := by
    dsimp [r0]
    field_simp
    <;> ring
  rw [hactual, norm_mul, norm_pow]
  calc
    ‖c‖ * ‖d‖ ^ m ≤
        (mixedSmallActualMajorant G ν (0, T) * ((1 / 2 : ℝ) / r0) ^ m) * ‖d‖ ^ m :=
      mul_le_mul_of_nonneg_right hcoeff (by positivity)
    _ = mixedSmallActualMajorant G ν (0, T) *
          (((1 / 2 : ℝ) / r0) ^ m * ‖d‖ ^ m) := by ring
    _ = mixedSmallActualMajorant G ν (0, T) * (((1 / 2 : ℝ) / r0 * ‖d‖) ^ m) := by
      rw [← mul_pow]
    _ = mixedSmallActualMajorant G ν (0, T) * (‖d‖ / (‖d‖ + 1 / 2)) ^ m := by rw [hratio]

private theorem product_geometric_tail_bound {ι : Type*} (B : ι → ℝ)
    (hB : Summable B) (hB0 : ∀ i, 0 ≤ B i) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (M : ℕ) :
    Summable (fun p : ℕ × ι => if M < p.1 then B p.2 * (q ^ 2) ^ p.1 else 0) ∧
      (∑' p : ℕ × ι, if M < p.1 then B p.2 * (q ^ 2) ^ p.1 else 0) ≤
        q ^ M * (∑' i, B i) * (1 - q)⁻¹ := by
  classical
  let f : ℕ × ι → ℝ := fun p => B p.2 * q ^ p.1
  have hf0 : ∀ p, 0 ≤ f p := by
    rintro ⟨n, i⟩
    exact mul_nonneg (hB0 i) (pow_nonneg hq0 n)
  have hqsum : Summable (fun n : ℕ => q ^ n) :=
    summable_geometric_of_lt_one hq0 hq1
  have hrow : ∀ n, Summable (fun i => f (n, i)) := by
    intro n
    simpa [f, mul_comm] using hB.mul_left (q ^ n)
  have hrows : (fun n : ℕ => ∑' i, f (n, i)) =
      fun n => (∑' i, B i) * q ^ n := by
    funext n
    change (∑' i, B i * q ^ n) = _
    rw [tsum_mul_right]
  have hf : Summable f := by
    rw [summable_prod_of_nonneg hf0]
    constructor
    · exact hrow
    · rw [hrows]
      exact hqsum.mul_left (∑' i, B i)
  have hprod : (∑' p : ℕ × ι, f p) = (∑' i, B i) * (∑' n : ℕ, q ^ n) := by
    rw [hf.tsum_prod' hrow, hrows, tsum_mul_left]
  have hpow (n : ℕ) : (q ^ 2) ^ n = q ^ n * q ^ n := by
    calc
      (q ^ 2) ^ n = q ^ (2 * n) := by rw [pow_mul]
      _ = q ^ (n + n) := by congr 1 <;> omega
      _ = q ^ n * q ^ n := by rw [pow_add]
  let tail : ℕ × ι → ℝ := fun p =>
    if M < p.1 then B p.2 * (q ^ 2) ^ p.1 else 0
  have hpoint (p : ℕ × ι) : tail p ≤ q ^ M * f p := by
    by_cases hp : M < p.1
    · dsimp [tail, f]
      rw [if_pos hp, hpow]
      have hpow' : q ^ p.1 ≤ q ^ M :=
        pow_le_pow_of_le_one hq0 hq1.le (Nat.le_of_lt hp)
      calc
        B p.2 * (q ^ p.1 * q ^ p.1) =
            (B p.2 * q ^ p.1) * q ^ p.1 := by ring
        _ ≤ (B p.2 * q ^ p.1) * q ^ M :=
          mul_le_mul_of_nonneg_left hpow' (mul_nonneg (hB0 p.2) (pow_nonneg hq0 _))
        _ = q ^ M * (B p.2 * q ^ p.1) := by ring
    · simp [tail, f, hp]
      exact mul_nonneg (pow_nonneg hq0 M) (mul_nonneg (hB0 p.2) (pow_nonneg hq0 p.1))
  have htail0 (p : ℕ × ι) : 0 ≤ tail p := by
    by_cases hp : M < p.1
    · simp [tail, hp]
      exact mul_nonneg (hB0 p.2) (pow_nonneg (sq_nonneg q) _)
    · simp [tail, hp]
  have htail : Summable tail := by
    apply Summable.of_norm_bounded (hf.mul_left (q ^ M))
    intro p
    rw [Real.norm_eq_abs, abs_of_nonneg (htail0 p)]
    exact hpoint p
  have hsum : (∑' p : ℕ × ι, tail p) ≤ q ^ M * (∑' p : ℕ × ι, f p) := by
    calc
      (∑' p : ℕ × ι, tail p) ≤ ∑' p : ℕ × ι, q ^ M * f p :=
        htail.tsum_le_tsum hpoint (hf.mul_left (q ^ M))
      _ = q ^ M * (∑' p : ℕ × ι, f p) := by rw [tsum_mul_left]
  refine ⟨htail, ?_⟩
  calc
    (∑' p : ℕ × ι, tail p) ≤ q ^ M * (∑' p : ℕ × ι, f p) := hsum
    _ = q ^ M * ((∑' i, B i) * (∑' n : ℕ, q ^ n)) := by rw [hprod]
    _ = q ^ M * (∑' i, B i) * (1 - q)⁻¹ := by
      rw [tsum_geometric_of_lt_one hq0 hq1]
      ring

private theorem smallRetainedSum_cutoff_slow_bound {S : MixedSpec}
    (G : MixedTreeCoefficients S) (I : MixedSmallInputs G) (ν : ℝ) (hν : 0 ≤ ν)
    (l M M' : ℕ) (hMM : M ≤ M') (h d : ℂ) (pt : MixedCoefficientPoint S)
    (hh : h ∈ mixedSmallTransverse) (hd : ‖d‖ < 1 / 2)
    (hpt : pt ∈ mixedSmallCoefficientRoom G (64 * mixedContourBase (mixedRoomData S))) :
    ‖smallRetainedSum S ν l M' (h, (d, pt)) -
      smallRetainedSum S ν l M (h, (d, pt))‖ ≤
      Real.sqrt (‖d‖ / (‖d‖ + 1 / 2)) ^ M *
        (∑' T : OrderedMixedTree S, mixedSmallActualMajorant G ν (0, T)) *
          (1 - Real.sqrt (‖d‖ / (‖d‖ + 1 / 2)))⁻¹ := by
  classical
  let lamRoom : ℝ := 64 * mixedContourBase (mixedRoomData S)
  let w : ℂ × (ℂ × MixedCoefficientPoint S) := (h, (d, pt))
  let θ : ℝ := ‖d‖ / (‖d‖ + 1 / 2)
  let q : ℝ := Real.sqrt θ
  let B : OrderedMixedTree S → ℝ := fun T => mixedSmallActualMajorant G ν (0, T)
  let f : MixedSmallActualIndex S → ℂ := fun i =>
    if i.1 ≤ M' then mixedSmallActualTerm S ν l i w else 0
  let g : MixedSmallActualIndex S → ℂ := fun i =>
    if i.1 ≤ M then mixedSmallActualTerm S ν l i w else 0
  let H : MixedSmallActualIndex S → ℝ := fun i =>
    if M < i.1 ∧ i.1 ≤ M' then B i.2 * θ ^ i.1 else 0
  let Tail : MixedSmallActualIndex S → ℝ := fun i =>
    if M < i.1 then B i.2 * (q ^ 2) ^ i.1 else 0
  have hθ0 : 0 ≤ θ := by dsimp [θ]; positivity
  have hθ1 : θ < 1 := by
    dsimp [θ]
    have hd0 : 0 ≤ ‖d‖ := norm_nonneg _
    have hden : 0 < ‖d‖ + 1 / 2 := by positivity
    rw [div_lt_one hden]
    linarith
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq1 : q < 1 := by
    have hsq : q ^ 2 = θ := by dsimp [q]; rw [Real.sq_sqrt hθ0]
    nlinarith
  have hqsq : q ^ 2 = θ := by dsimp [q]; rw [Real.sq_sqrt hθ0]
  have hBsum : Summable B := by
    apply (I.actual.majorant_summable ν).comp_injective
    intro T T' h
    exact congrArg Prod.snd h
  have hB0 (T : OrderedMixedTree S) : 0 ≤ B T :=
    I.actual.majorant_nonnegative ν (0, T)
  have hterm (m : ℕ) (T : OrderedMixedTree S) :
      ‖mixedSmallActualTerm S ν l (m, T) w‖ ≤ B T * θ ^ m := by
    dsimp [w, B, θ]
    exact mixedSmallActualTerm_slow_bound G I ν hν l m T h d pt hh hd hpt
  have hhw : w ∈ mixedSmallActualRoom G lamRoom := by
    refine ⟨hh, ?_⟩
    exact ⟨hd, by simpa [lamRoom] using hpt⟩
  have hmajor : Summable (mixedSmallActualMajorant G ν) := I.actual.majorant_summable ν
  have hf : Summable f := by
    apply Summable.of_norm_bounded hmajor
    intro i
    by_cases hi : i.1 ≤ M'
    · simp [f, hi]
      exact I.actual.term_cone ν hν l i w hhw
    · simp [f, hi, I.actual.majorant_nonnegative ν i]
  have hg : Summable g := by
    apply Summable.of_norm_bounded hmajor
    intro i
    by_cases hi : i.1 ≤ M
    · simp [g, hi]
      exact I.actual.term_cone ν hν l i w hhw
    · simp [g, hi, I.actual.majorant_nonnegative ν i]
  have htail := product_geometric_tail_bound B hBsum hB0 q hq0 hq1 M
  have hTailSum : Summable Tail := by simpa [Tail, hqsq] using htail.1
  have hHsum : Summable H := by
    apply Summable.of_norm_bounded hTailSum
    intro i
    by_cases hi : M < i.1
    · by_cases hi' : i.1 ≤ M'
      · simp [H, Tail, hi, hi', hqsq, abs_of_nonneg (hB0 i.2), abs_of_nonneg hθ0]
      · simp [H, Tail, hi, hi']
        exact mul_nonneg (hB0 i.2) (pow_nonneg (sq_nonneg q) _)
    · simp [H, Tail, hi]
  have hpoint (i : MixedSmallActualIndex S) : ‖f i - g i‖ ≤ H i := by
    by_cases hi : i.1 ≤ M
    · have hi' : i.1 ≤ M' := le_trans hi hMM
      have hnot : ¬ M < i.1 := Nat.not_lt_of_ge hi
      simp [f, g, H, hi, hi', hnot]
    · by_cases hi' : i.1 ≤ M'
      · have hlt : M < i.1 := Nat.lt_of_not_ge hi
        simpa [f, g, H, hlt, hi, hi', B] using hterm i.1 i.2
      · simp [f, g, H, hi, hi']
  have hdiff : Summable (fun i => f i - g i) :=
    Summable.of_norm_bounded hHsum hpoint
  have hHtail (i : MixedSmallActualIndex S) : H i ≤ Tail i := by
    by_cases hi : M < i.1
    · by_cases hi' : i.1 ≤ M'
      · simp [H, Tail, hi, hi', hqsq]
      · simp [H, Tail, hi, hi']
        exact mul_nonneg (hB0 i.2) (pow_nonneg (sq_nonneg q) _)
    · simp [H, Tail, hi]
  change ‖(∑' i, f i) - (∑' i, g i)‖ ≤ _
  rw [← hf.tsum_sub hg]
  calc
    ‖∑' i, (f i - g i)‖ ≤ ∑' i, ‖f i - g i‖ := norm_tsum_le_tsum_norm hdiff.norm
    _ ≤ ∑' i, H i := hdiff.norm.tsum_le_tsum hpoint hHsum
    _ ≤ ∑' i, Tail i := hHsum.tsum_le_tsum hHtail hTailSum
    _ ≤ q ^ M * (∑' T, B T) * (1 - q)⁻¹ := by simpa [Tail, B] using htail.2

/-! ### Cutoff independence on the none bands

On a band with no source mechanism the shift slot is an early argument, so every matched multi-index has a
bounded shift order, and the bins past that bound agree. Only `smallValue_taylor_agree_near` is left open. -/

/-- The rate denominator of a mixed spec is positive. -/
private theorem smallRateDenominator_pos (S : MixedSpec) : 0 < mixedRateDenominator S := by
  unfold mixedRateDenominator
  exact Nat.mul_pos
    (Finset.prod_pos fun j _ => Nat.mul_pos (S.left.intercept j).den_pos (S.left.slope j).den_pos)
    (Finset.prod_pos fun j _ => Nat.mul_pos (S.right.intercept j).den_pos (S.right.slope j).den_pos)

/-- The shift slot is a valid slot of every unbalanced geometry. -/
private theorem fastSlot_shift_valid {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) : FastSlot.Valid g FastSlot.shift := by
  simp [FastSlot.Valid]

/-- The shift unit `smallOmega S = 1 / q` is positive as a real number. -/
private theorem smallOmega_real_pos (S : MixedSpec) : 0 < (smallOmega S : ℝ) := by
  have hdenQ : (0 : ℚ) < (mixedRateDenominator S : ℚ) := by
    exact_mod_cast smallRateDenominator_pos S
  exact Rat.cast_pos.mpr (one_div_pos.mpr hdenQ)

/-- The first index of a clock row scaled by a positive factor is at most the leading node of the clock. -/
private theorem flagFirstIndex_scaled_row_le {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {ω : ℝ} (hω : 0 < ω) (c : Fin 2) :
    flagFirstIndex (ω • g.clockRow c) ≤ (g.leadingNode c).val := by
  have hne : (ω • g.clockRow c) (g.leadingNode c) ≠ 0 := by
    rw [Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero hω.ne' (g.leading_pos c).ne'
  have hex : ∃ l : ℕ, ∃ hl : l < m, (ω • g.clockRow c) ⟨l, hl⟩ ≠ 0 :=
    ⟨(g.leadingNode c).val, (g.leadingNode c).isLt, hne⟩
  unfold flagFirstIndex
  rw [dif_pos hex]
  exact Nat.find_min' hex ⟨(g.leadingNode c).isLt, hne⟩

/-- The shift slot of the small base presentation is early on every band after the leading node of the
other clock. -/
private theorem smallShift_early {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ) (hlead1 : (g.leadingNode 1).val < j) :
    (smallBasePres g (fastChartData A) ν hν).Early j (fastSlotEquiv g ⟨FastSlot.shift, fastSlot_shift_valid g⟩) := by
  have hother : otherMixedClock 0 = 1 := by simp [otherMixedClock]
  have h := flagFirstIndex_scaled_row_le (ω := (smallOmega S : ℝ)) g (smallOmega_real_pos S) 1
  have hs : (fastSlotEquiv g).symm (fastSlotEquiv g ⟨FastSlot.shift, fastSlot_shift_valid g⟩) =
      ⟨FastSlot.shift, fastSlot_shift_valid g⟩ := Equiv.symm_apply_apply _ _
  unfold FlagPresentation.Early
  change flagFirstIndex (smallSlotExponent g ν
    ((fastSlotEquiv g).symm (fastSlotEquiv g ⟨FastSlot.shift, fastSlot_shift_valid g⟩)).1) < j
  rw [hs]
  change flagFirstIndex ((smallOmega S : ℝ) • g.clockRow (otherMixedClock 0)) < j
  rw [hother]
  exact lt_of_le_of_lt h hlead1

/-- On a band with no source mechanism past the leading node of the first clock, the other leading node
lies before the band and the band is not after the ratio node. -/
private theorem none_band_facts {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    {j : Fin m} (hlead : g.leadingNode 0 < j) (hret : j.val < g.retirementNode.val + 1)
    (hnone : g.sourceMechanism j.val = none) :
    g.leadingNode 1 < j ∧ j ≤ g.ratioNode := by
  have hl0 : (g.leadingNode 0).val < j.val := Fin.lt_iff_val_lt_val.mp hlead
  have hR : j.val ≤ g.retirementNode.val := by omega
  have ho : otherMixedClock 0 = 1 := by simp [otherMixedClock]
  unfold MixedUnbalancedGeometry.sourceMechanism at hnone
  simp only [ho] at hnone
  by_cases h1 : (g.leadingNode 0).val < j.val ∧ j.val ≤ min (g.leadingNode 1).val g.ratioNode.val
  · rw [if_pos h1] at hnone
    exact absurd hnone (by simp)
  · rw [if_neg h1] at hnone
    by_cases h2 : g.ratioNode.val < j.val ∧ j.val ≤ g.retirementNode.val
    · rw [if_pos h2] at hnone
      exact absurd hnone (by simp)
    · have hjr : j.val ≤ g.ratioNode.val := by
        by_contra hc
        exact h2 ⟨by omega, hR⟩
      have hl1 : (g.leadingNode 1).val < j.val := by
        by_contra hc
        exact h1 ⟨hl0, le_min (by omega) hjr⟩
      exact ⟨Fin.lt_iff_val_lt_val.mpr hl1, Fin.le_iff_val_le_val.mpr hjr⟩

/-- Only finitely many multi-indices match a prefix, so each coordinate of a matched multi-index is bounded. -/
private theorem matches_coord_bounded {E : FlagChartExtension D} (P : FlagPresentation E)
    (j : ℕ) (hj : j ≤ m) (α : Space j) (t : Fin P.count) :
    ∃ N : ℕ, ∀ β : Fin P.count → ℕ, P.Matches j hj α β → β t ≤ N := by
  obtain ⟨N, hN⟩ := ((P.matches_finite j hj α).image fun β => β t).bddAbove
  exact ⟨N, fun β hβ => hN ⟨β, hβ, rfl⟩⟩

/-- Once the cutoff of bin `p` passes a bound `N`, it passes `N` for every later bin. -/
private theorem fastCutoff_eventually_ge {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ p₀ : ℤ, ∀ p : ℤ, p₀ ≤ p → N ≤ fastCutoff ε p :=
  Filter.eventually_atTop.mp ((fastCutoff_tendsto_atTop hε).eventually_ge_atTop N)

/-- A function that vanishes near `x` has vanishing complex independent jets at `x`. -/
private theorem complexIndependentJet_eq_zero_of_eventually {d : ℕ} (f : ComplexSpace d → ℂ)
    (word : List (ComplexDerivativeSlot d)) (x : ComplexSpace d) (hf : ∀ᶠ y in nhds x, f y = 0) :
    complexIndependentJet word f x = 0 := by
  induction word generalizing x with
  | nil => exact hf.self_of_nhds
  | cons s rest ih =>
      obtain ⟨i, b⟩ := s
      have hev : complexIndependentJet rest f =ᶠ[nhds x] fun _ => (0 : ℂ) := by
        filter_upwards [eventually_eventually_nhds.mpr hf] with y hy
        exact ih y hy
      change fderiv ℝ (complexIndependentJet rest f) x (Pi.single i (if b then Complex.I else 1)) = 0
      rw [hev.fderiv_eq]
      simp

/-- The finite-sum form of the extraction at a band, over the finite set of matching multi-indices. -/
private theorem extract_eq_finset_sum {E : FlagChartExtension D} (B : FlagPresentation E)
    (R : Set ((Fin B.count → ℂ) × ComplexSpace n)) (hR : IsOpen R)
    (V : (Fin B.count → ℂ) × ComplexSpace n → ℂ) (hV : AnalyticOnNhd ℂ V R)
    (j : ℕ) (hj : j ≤ m) (α : Space j) (y : ComplexSpace (n + k))
    (hfin : {β : Fin B.count → ℕ | B.Matches j hj α β}.Finite) :
    (B.withRoomValue R hR V hV).extract j hj α y =
      ∑ β ∈ hfin.toFinset, smallTaylorCoeff V (B.pointAt j y) β * ∏ t, B.shifted j t y ^ β t := by
  classical
  change (∑ᶠ β : Fin B.count → ℕ, if B.Matches j hj α β then
      smallTaylorCoeff V (B.pointAt j y) β * ∏ t, B.shifted j t y ^ β t else 0) = _
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) ?_]
  · apply Finset.sum_congr rfl
    intro β hβ
    rw [if_pos (show B.Matches j hj α β from (Set.Finite.mem_toFinset hfin).mp hβ)]
  · intro β hβ
    rw [Function.mem_support] at hβ
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    by_contra hmem
    exact hβ (if_neg hmem)

/-- Two extractions over the same base presentation agree near `x` when every matched Taylor coefficient
agrees near `x`. -/
private theorem extract_sub_eventually_zero {E : FlagChartExtension D} (B : FlagPresentation E)
    (R₀ R₁ : Set ((Fin B.count → ℂ) × ComplexSpace n)) (hR₀ : IsOpen R₀) (hR₁ : IsOpen R₁)
    (V₀ V₁ : (Fin B.count → ℂ) × ComplexSpace n → ℂ)
    (hV₀ : AnalyticOnNhd ℂ V₀ R₀) (hV₁ : AnalyticOnNhd ℂ V₁ R₁)
    (j : ℕ) (hj : j ≤ m) (α : Space j) (x : ComplexSpace (n + k))
    (hagree : ∀ β, B.Matches j hj α β → ∀ᶠ y in nhds x,
      smallTaylorCoeff V₀ (B.pointAt j y) β = smallTaylorCoeff V₁ (B.pointAt j y) β) :
    ∀ᶠ y in nhds x, (B.withRoomValue R₀ hR₀ V₀ hV₀).extract j hj α y -
      (B.withRoomValue R₁ hR₁ V₁ hV₁).extract j hj α y = 0 := by
  classical
  have hfin := B.matches_finite j hj α
  have hall : ∀ᶠ y in nhds x, ∀ β ∈ {β : Fin B.count → ℕ | B.Matches j hj α β},
      smallTaylorCoeff V₀ (B.pointAt j y) β = smallTaylorCoeff V₁ (B.pointAt j y) β :=
    (Filter.eventually_all_finite hfin).2 (fun β hβ => hagree β hβ)
  filter_upwards [hall] with y hy
  rw [extract_eq_finset_sum B R₀ hR₀ V₀ hV₀ j hj α y hfin,
    extract_eq_finset_sum B R₁ hR₁ V₁ hV₁ j hj α y hfin, ← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero
  intro β hβ
  rw [hy β ((Set.Finite.mem_toFinset hfin).mp hβ), ← sub_mul, sub_self, zero_mul]

/-! ### Taylor coefficients in the small arguments (private copy)

The coefficient of a small-argument multi-index is computed by freezing the ordinary
part and differentiating in the small arguments only. -/

/-- Directions of a profile word, viewed in the product of small arguments and ordinary inputs. -/
private def sliceDirs {p n : ℕ} (word : List (Fin p)) :
    Fin word.length → (Fin p → ℂ) × ComplexSpace n :=
  fun r => ((Pi.single (word.get r) (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n))

private theorem sliceDirs_cons_zero {p n : ℕ} (i : Fin p) (w : List (Fin p)) :
    sliceDirs (n := n) (i :: w) 0 =
      ((Pi.single i (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n)) := by
  simp [sliceDirs]

private theorem sliceDirs_cons_tail {p n : ℕ} (i : Fin p) (w : List (Fin p)) :
    Fin.tail (sliceDirs (n := n) (i :: w)) = sliceDirs w := by
  funext r
  change sliceDirs (n := n) (i :: w) r.succ = sliceDirs (n := n) w r
  simp [sliceDirs]

/-- A profile jet in the small arguments is the iterated derivative in those directions. -/
private theorem profileJet_slice_eq_iterated {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    (c : ComplexSpace n) (word : List (Fin p)) {X : ComplexSpace p}
    (hX : (X, c) ∈ room) :
    complexProfileJet word (fun Z => v (Z, c)) X =
      iteratedFDeriv ℂ word.length v (X, c) (sliceDirs word) := by
  induction word generalizing X with
  | nil =>
    simp [complexProfileJet, iteratedFDeriv_zero_apply]
  | cons i rest ih =>
    have hopen : IsOpen {Z : ComplexSpace p | (Z, c) ∈ room} :=
      hroom.preimage (Continuous.prodMk continuous_id continuous_const)
    have hAt : ContDiffAt ℂ ((rest.length + 1 : ℕ) : WithTop ℕ∞) v (X, c) :=
      (hv (X, c) hX).contDiffAt
    have hdiff : DifferentiableAt ℂ (iteratedFDeriv ℂ rest.length v) (X, c) :=
      hAt.differentiableAt_iteratedFDeriv
        (by exact_mod_cast (show rest.length < rest.length + 1 by omega))
    have hev : complexProfileJet rest (fun Z => v (Z, c)) =ᶠ[nhds X]
        fun Z => iteratedFDeriv ℂ rest.length v (Z, c) (sliceDirs rest) := by
      filter_upwards [hopen.mem_nhds hX] with Z hZ
      exact ih hZ
    rw [Hilbert16.AdditivePrimitives.complexProfileJet_cons,
      Hilbert16.AdditivePrimitives.coordDeriv, hev.fderiv_eq]
    let g : (Fin p → ℂ) × ComplexSpace n → ℂ :=
      fun y => iteratedFDeriv ℂ rest.length v y (sliceDirs rest)
    have hg : DifferentiableAt ℂ g (X, c) :=
      hdiff.continuousMultilinear_apply_const (sliceDirs rest)
    have hincl : DifferentiableAt ℂ (fun Z : ComplexSpace p => (Z, c)) X := by
      have heq : (fun Z : ComplexSpace p => (Z, c)) =
          fun Z => ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) Z +
            ((0 : ComplexSpace p), c) := by
        funext Z
        ext <;> simp [ContinuousLinearMap.inl_apply]
      rw [heq]
      exact ((ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n)).differentiableAt).add
        (differentiableAt_const _)
    have hmap : fderiv ℂ (fun Z : ComplexSpace p => (Z, c)) X =
        ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) := by
      have heq : (fun Z : ComplexSpace p => (Z, c)) =
          fun Z => ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) Z +
            ((0 : ComplexSpace p), c) := by
        funext Z
        ext <;> simp [ContinuousLinearMap.inl_apply]
      rw [heq, fderiv_add_const]
      exact (ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n)).hasFDerivAt.fderiv
    have hchain : fderiv ℂ (fun Z => g (Z, c)) X (Pi.single i (1 : ℂ)) =
        fderiv ℂ g (X, c) (Pi.single i (1 : ℂ), (0 : ComplexSpace n)) := by
      have hcomp := fderiv_comp (x := X) hg hincl
      rw [show (fun Z => g (Z, c)) = g ∘ fun Z => (Z, c) by rfl, hcomp]
      simp [ContinuousLinearMap.comp_apply, hmap, ContinuousLinearMap.inl_apply]
    have hsucc :=
      hdiff.iteratedFDeriv_succ_apply_left' (m := sliceDirs (n := n) (i :: rest))
    rw [sliceDirs_cons_zero, sliceDirs_cons_tail] at hsucc
    dsimp only [g] at hchain
    rw [hchain]
    exact hsucc.symm

/-- The small-argument Taylor coefficient is the profile jet of the frozen ordinary slice. -/
private theorem smallTaylorCoeff_eq_slice_jet {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    {y : (Fin p → ℂ) × ComplexSpace n} (hy : y ∈ room) (β : Fin p → ℕ) :
    smallTaylorCoeff v y β =
      complexProfileJet (multiIndexList β) (fun X => v (X, y.2)) y.1 /
        ∏ t, ((β t).factorial : ℂ) := by
  have hyeta : (y.1, y.2) = y := Prod.ext rfl rfl
  rw [smallTaylorCoeff, ← hyeta]
  have h := profileJet_slice_eq_iterated hroom hv y.2 (multiIndexList β) (hyeta.symm ▸ hy)
  unfold sliceDirs at h
  rw [← h]

/-- Profile jets commute with translation. -/
private theorem complexProfileJet_translate {p : ℕ} (word : List (Fin p))
    (f : ComplexSpace p → ℂ) (a : ComplexSpace p) :
    complexProfileJet word (fun z => f (a + z)) = fun x => complexProfileJet word f (a + x) := by
  induction word with
  | nil => rfl
  | cons i rest ih =>
    funext x
    rw [Hilbert16.AdditivePrimitives.complexProfileJet_cons,
      Hilbert16.AdditivePrimitives.complexProfileJet_cons,
      Hilbert16.AdditivePrimitives.coordDeriv, Hilbert16.AdditivePrimitives.coordDeriv]
    apply congrArg (fun L : ComplexSpace p →L[ℂ] ℂ => L (Pi.single i (1 : ℂ)))
    have h := congrArg (fun g : ComplexSpace p → ℂ => fderiv ℂ g x) ih
    rw [h, fderiv_comp_add_left]

/-- Profile jets commute with translation, pointwise. -/
private theorem complexProfileJet_translate_apply {p : ℕ} (word : List (Fin p))
    (f : ComplexSpace p → ℂ) (a x : ComplexSpace p) :
    complexProfileJet word (fun z => f (a + z)) x = complexProfileJet word f (a + x) :=
  congrFun (complexProfileJet_translate word f a) x

/-- The small-argument Taylor coefficient is a multi-index coefficient of the translated slice. -/
private theorem smallTaylorCoeff_eq_multiTaylorCoefficient {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    {y : (Fin p → ℂ) × ComplexSpace n} (hy : y ∈ room) (β : Fin p → ℕ) :
    smallTaylorCoeff v y β =
      multiTaylorCoefficient (fun X : ComplexSpace p => v (y.1 + X, y.2)) β := by
  rw [smallTaylorCoeff_eq_slice_jet hroom hv hy β]
  show complexProfileJet (multiIndexList β) (fun X => v (X, y.2)) y.1 /
      (∏ t, ((β t).factorial : ℂ)) =
    complexProfileJet (multiIndexList β) (fun X => v (y.1 + X, y.2)) 0 /
      (∏ t, ((β t).factorial : ℂ))
  have key : complexProfileJet (multiIndexList β) (fun X : ComplexSpace p =>
        v (y.1 + X, y.2)) 0 =
      complexProfileJet (multiIndexList β) (fun X => v (X, y.2)) y.1 := by
    simpa using complexProfileJet_translate_apply (multiIndexList β) (fun X => v (X, y.2)) y.1 0
  rw [key]

/-! ### Sector, margin and weight estimates for the retained residue terms -/

private theorem smallNeighbour_low_pole_denominator_bound {a b D δ d : ℝ} {h C : ℂ} {z : ℤ}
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

private theorem smallValue_admissible_low_margin {G : MixedTreeCoefficients S}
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
  have hbound := smallNeighbour_low_pole_denominator_bound (a := aR) (b := bR)
    (D := (mixedRateDenominator S : ℝ)) (δ := poleδ) (d := (d : ℝ))
    (h := h) (C := h⁻¹) (z := z) hDpos hdR hh rfl haAbs hbPole hCsep
  simpa [MixedRetainedLowMargin, mixedRetainedDenominator, aR, bR] using hbound

/-- The pole margin of a charged tree, as `smallValue_admissible_low_margin`, with the cluster point taken from
the main charges instead of a nonempty slope group. -/
private theorem smallValue_admissible_low_margin_charge {G : MixedTreeCoefficients S}
    (I : MixedSmallInputs G) {ν : ℝ} (hν : 0 ≤ ν) (T : OrderedMixedTree S) (m : ℕ)
    (hcharge : ν ∈ mixedMainCharges T.cost 0)
    (h : ℂ) (hh : h ≠ 0) (poleδ : ℝ) (hpoleδ : 0 < poleδ)
    (hpole : (smallPoleLattices S ν).Separated h⁻¹ poleδ) :
    MixedRetainedLowMargin T ν (mixedSmallSlopeIndex S ν m) h
      (poleδ * ‖h‖ / (mixedRateDenominator S : ℝ)) := by
  have hDpos : 0 < (mixedRateDenominator S : ℝ) := by exact_mod_cast I.costs.denominator_positive
  obtain ⟨j₀, -, hj₀cost⟩ := Finset.mem_image.mp hcharge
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
  have hbound := smallNeighbour_low_pole_denominator_bound (a := aR) (b := bR)
    (D := (mixedRateDenominator S : ℝ)) (δ := poleδ) (d := (d : ℝ))
    (h := h) (C := h⁻¹) (z := z) hDpos hdR hh rfl haAbs hbPole hCsep
  simpa [MixedRetainedLowMargin, mixedRetainedDenominator, aR, bR] using hbound

private theorem smallValue_slope_product_bound {G : MixedTreeCoefficients S}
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



/-! ### Coefficient bounds of the retained residue terms -/

/-- The negative-slope constant is at least one. -/
private theorem mixedNegativeSlopeConstant_ge_one (S : MixedSpec) :
    1 ≤ mixedNegativeSlopeConstant S := by
  unfold mixedNegativeSlopeConstant
  have h1 : 0 ≤ ∑ j, if 0 < S.left.intercept j then
      max 0 (-(S.left.slope j : ℝ) / (S.left.intercept j : ℝ)) else 0 := by
    refine Finset.sum_nonneg ?_
    intro j _
    by_cases hj : 0 < S.left.intercept j
    · simp only [hj, if_true]
      exact le_max_left _ _
    · simp [hj]
  have h2 : 0 ≤ ∑ j, if 0 < S.right.intercept j then
      max 0 (-(S.right.slope j : ℝ) / (S.right.intercept j : ℝ)) else 0 := by
    refine Finset.sum_nonneg ?_
    intro j _
    by_cases hj : 0 < S.right.intercept j
    · simp only [hj, if_true]
      exact le_max_left _ _
    · simp [hj]
  linarith

/-- The retained inverse-ratio radius is at most one. -/
private theorem mixedRetainedRadius_le_one (S : MixedSpec) : mixedRetainedRadius S ≤ 1 := by
  have hc := mixedNegativeSlopeConstant_ge_one S
  have hpos : (0 : ℝ) < 4 * (1 + mixedNegativeSlopeConstant S) := by linarith
  unfold mixedRetainedRadius
  rw [div_le_one hpos]
  linarith

/-- The residue base of the small-damping package is nonnegative. -/
private theorem mixedSmallResidueBase_nonneg (S : MixedSpec) : 0 ≤ mixedSmallResidueBase S := by
  have hdiv : (0 : ℝ) < 4 / S.fastLower := div_pos (by norm_num) S.fastLower_positive
  have h : (0 : ℝ) ≤ max 1 (2 * 4 / S.fastLower) := le_trans (by norm_num) (le_max_left _ _)
  unfold mixedSmallResidueBase mixedSmallProductBase pairProductBase
  nlinarith

/-- The room factor of the small coefficient room is positive. -/
private theorem smallRoomFactor_pos (S : MixedSpec) :
    (0 : ℝ) < 64 * mixedContourBase (mixedRoomData S) := by
  have hβ : (0 : ℝ) < mixedContourBase (mixedRoomData S) :=
    lt_of_lt_of_le (by norm_num) (one_le_mixedContourBase (mixedRoomData S))
  exact mul_pos (by norm_num) hβ

/-- The tree weight on the coefficient room of the small-damping presentations. -/
private theorem smallWeight_room_bound {G : MixedTreeCoefficients S}
    (I : MixedSmallInputs G) (T : OrderedMixedTree S) (x : MixedCoefficientPoint S)
    (hx : x ∈ mixedSmallCoefficientRoom G (64 * mixedContourBase (mixedRoomData S))) :
    ‖T.weight x‖ ≤ G.majorant T /
      ((64 * mixedContourBase (mixedRoomData S)) * (1 + 4 / S.fastLower)) ^ T.eventCount :=
  mixedTree_weight_small_room_bound G (64 * mixedContourBase (mixedRoomData S))
    I.normal.factor_large (fun T z x => smallValue_tree_weight_scale T z x)
    (fun T => smallValue_tree_eventCount_le_fastDegree T) T x hx

/-- The regularized residue sum of one tree, on the retained sector with a pole margin, is bounded
by the cluster bound times the component prefactor times the event factorial. -/
private theorem smallRegularized_norm_le {G : MixedTreeCoefficients S} (I : MixedSmallInputs G)
    {ν : ℝ} (hν : 0 ≤ ν) (T : OrderedMixedTree S) (B : ℚ) (l : ℕ) (h : ℂ) {delta : ℝ}
    (hδ : 0 < delta) (hsector : MixedRetainedSector S B h)
    (hlow : MixedRetainedLowMargin T ν B h delta)
    (hgroup : (mixedSlopeGroup T.cost 0 ν B).Nonempty) :
    ‖mixedSmallRegularized S ν T B l h‖ ≤
      (mixedSmallClusterBound S ν : ℝ) *
        (mixedRetainedComponentPrefactor S ν delta *
          (mixedSmallResidueBase S ^ (T.eventCount + 1) /
            (T.eventCount.factorial : ℝ))) := by
  classical
  have hR : 0 ≤ mixedRetainedComponentPrefactor S ν delta := by
    unfold mixedRetainedComponentPrefactor
    refine mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) ?_
    · exact le_trans (by norm_num) (le_max_left _ _)
    · exact le_trans (by norm_num) (le_max_left _ _)
    · exact pow_nonneg (le_trans (by norm_num) (le_max_left (4 : ℝ) delta⁻¹)) _
    · refine Finset.sum_nonneg ?_
      intro q _
      have hq : (0 : ℝ) ≤ |mixedPolynomialLoss q| := abs_nonneg _
      linarith
  have hfn : (0 : ℝ) ≤ (mixedSmallResidueBase S ^ (T.eventCount + 1) /
      (T.eventCount.factorial : ℝ)) := by
    have h1 : (0 : ℝ) ≤ mixedSmallResidueBase S ^ (T.eventCount + 1) :=
      pow_nonneg (mixedSmallResidueBase_nonneg S) _
    have h2 : (0 : ℝ) ≤ (T.eventCount.factorial : ℝ) := by exact_mod_cast Nat.zero_le _
    positivity
  have hnormh : ‖h‖ ≤ 1 := (hsector.2.1).trans (mixedRetainedRadius_le_one S)
  have hcard : (((mixedSlopeGroup T.cost 0 ν B).card - l : ℕ) : ℝ) ≤
      (mixedSmallClusterBound S ν : ℝ) := by
    have h3 : (mixedSlopeGroup T.cost 0 ν B).card ≤ mixedSmallClusterBound S ν :=
      le_trans (Finset.card_le_card (Finset.filter_subset _ _))
        (I.components.orders.cluster_card ν hν T)
    have h4 : (mixedSlopeGroup T.cost 0 ν B).card - l ≤ mixedSmallClusterBound S ν :=
      (Nat.sub_le _ _).trans h3
    exact_mod_cast h4
  have hterm (k : ℕ) (hk : k ∈ Finset.range ((mixedSlopeGroup T.cost 0 ν B).card - l)) :
      ‖h ^ (mixedSmallInverseShift S ν -
          ((mixedCollisionCluster T.cost 0 ν \ mixedSlopeGroup T.cost 0 ν B).card + k)) *
        mixedSmallResidueComponent T.cost 0 ν B l k h‖ ≤
      mixedRetainedComponentPrefactor S ν delta *
        (mixedSmallResidueBase S ^ (T.eventCount + 1) /
          (T.eventCount.factorial : ℝ)) := by
    rw [norm_mul, norm_pow]
    have hk' : k < (mixedSlopeGroup T.cost 0 ν B).card - l := Finset.mem_range.mp hk
    have hcomp := I.meromorphic.component ν hν T B h delta hδ hsector hlow hgroup l k hk'
    have hpow : ‖h‖ ^ (mixedSmallInverseShift S ν -
        ((mixedCollisionCluster T.cost 0 ν \ mixedSlopeGroup T.cost 0 ν B).card + k)) ≤ 1 :=
      pow_le_one₀ (norm_nonneg h) hnormh
    calc
      ‖h‖ ^ (mixedSmallInverseShift S ν -
          ((mixedCollisionCluster T.cost 0 ν \ mixedSlopeGroup T.cost 0 ν B).card + k)) *
        ‖mixedSmallResidueComponent T.cost 0 ν B l k h‖ ≤
          1 * (mixedRetainedComponentPrefactor S ν delta *
            (mixedSmallResidueBase S ^ (T.eventCount + 1) /
              (T.eventCount.factorial : ℝ))) :=
        mul_le_mul hpow hcomp (norm_nonneg _) (by norm_num)
      _ = _ := one_mul _
  have hsum : ‖∑ k ∈ Finset.range ((mixedSlopeGroup T.cost 0 ν B).card - l),
      h ^ (mixedSmallInverseShift S ν -
          ((mixedCollisionCluster T.cost 0 ν \ mixedSlopeGroup T.cost 0 ν B).card + k)) *
        mixedSmallResidueComponent T.cost 0 ν B l k h‖ ≤
      (mixedSmallClusterBound S ν : ℝ) *
        (mixedRetainedComponentPrefactor S ν delta *
          (mixedSmallResidueBase S ^ (T.eventCount + 1) /
            (T.eventCount.factorial : ℝ))) := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard (mul_nonneg hR hfn)
  simpa [mixedSmallRegularized] using hsum

/-- Arithmetic of the coefficient bound: the residue base is paid by the room factor of the tree
weight, so the cutoff index does not enter. -/
private theorem smallCoeff_arith {Mv F r Lk cb Rg P : ℝ} (e : ℕ)
    (hM : 0 ≤ Mv) (hF : 0 < F) (hr : 0 ≤ r) (hLk : 0 < Lk) (hrLk : r ≤ Lk)
    (hcb : 0 ≤ cb) (hRg : 0 ≤ Rg) (hP : 0 < P) :
    (Mv / Lk ^ e) * (cb * (Rg * (r ^ (e + 1) / F))) ≤
      max 1 (Rg / P) * (cb * P * r) * (Mv / F) := by
  have hratio : r / Lk ≤ 1 := by
    rw [div_le_one hLk]
    exact hrLk
  have hpow : (r / Lk) ^ e ≤ 1 := pow_le_one₀ (by positivity) hratio
  have hsplit : r ^ (e + 1) / Lk ^ e = (r / Lk) ^ e * r := by
    rw [div_pow, pow_succ]
    ring
  have hbound : r ^ (e + 1) / Lk ^ e ≤ r := by
    rw [hsplit]
    calc
      (r / Lk) ^ e * r ≤ 1 * r := mul_le_mul_of_nonneg_right hpow hr
      _ = r := one_mul _
  have hkey : (Mv / Lk ^ e) * (cb * (Rg * (r ^ (e + 1) / F))) =
      (cb * (Mv / F)) * (Rg * (r ^ (e + 1) / Lk ^ e)) := by
    field_simp
  rw [hkey]
  have hnon1 : (0 : ℝ) ≤ cb * (Mv / F) := by positivity
  have hmono : (cb * (Mv / F)) * (Rg * (r ^ (e + 1) / Lk ^ e)) ≤
      (cb * (Mv / F)) * (Rg * r) := by
    apply mul_le_mul_of_nonneg_left _ hnon1
    exact mul_le_mul_of_nonneg_left hbound hRg
  refine hmono.trans ?_
  have hcf : (0 : ℝ) ≤ Mv / F := div_nonneg hM hF.le
  have hcp : (0 : ℝ) ≤ cb * P * r := mul_nonneg (mul_nonneg hcb hP.le) hr
  have hfin : (cb * (Mv / F)) * (Rg * r) = ((Rg / P) * (cb * P * r)) * (Mv / F) := by
    field_simp
  rw [hfin]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hcp) hcf

/-- The scalar coefficient of one summand of the retained residue sum, without its damping power. -/
private noncomputable def smallActualCoeff (S : MixedSpec) (ν : ℝ) (T : OrderedMixedTree S)
    (m l : ℕ) (h : ℂ) (pt : MixedCoefficientPoint S) : ℂ :=
  if ν ∈ mixedMainCharges T.cost 0 then
    T.weight pt * mixedSmallRegularized S ν T (mixedSmallSlopeIndex S ν m) l h else 0

/-- One actual summand is its coefficient times the damping power. -/
private theorem smallActualTerm_eq_coeff_mul (S : MixedSpec) (ν : ℝ) (l m : ℕ)
    (T : OrderedMixedTree S) (h Dv : ℂ) (pt : MixedCoefficientPoint S) :
    mixedSmallActualTerm S ν l (m, T) (h, (Dv, pt)) =
      smallActualCoeff S ν T m l h pt * Dv ^ m := by
  simp [mixedSmallActualTerm, smallActualCoeff]

/-- A single retained coefficient is bounded independently of its cutoff index. -/
private theorem smallActualCoeff_bound {G : MixedTreeCoefficients S} (I : MixedSmallInputs G)
    {ν : ℝ} (hν : 0 ≤ ν) (T : OrderedMixedTree S) (m l : ℕ) (h : ℂ)
    (pt : MixedCoefficientPoint S) {delta : ℝ} (hδ : 0 < delta)
    (hsector : MixedRetainedSector S (mixedSmallSlopeIndex S ν m) h)
    (hlow : MixedRetainedLowMargin T ν (mixedSmallSlopeIndex S ν m) h delta)
    (hpt : pt ∈ mixedSmallCoefficientRoom G (64 * mixedContourBase (mixedRoomData S))) :
    ‖smallActualCoeff S ν T m l h pt‖ ≤
      max 1 (mixedRetainedComponentPrefactor S ν delta / mixedSmallComponentPrefactor S ν) *
        mixedSmallActualScale S ν * (G.majorant T / (T.eventCount.factorial : ℝ)) := by
  classical
  have hP : 0 < mixedSmallComponentPrefactor S ν := I.coefficients.prefactor_positive ν
  have hr0 : 0 ≤ mixedSmallResidueBase S := mixedSmallResidueBase_nonneg S
  have hcb0 : (0 : ℝ) ≤ (mixedSmallClusterBound S ν : ℝ) := Nat.cast_nonneg _
  have hF : (0 : ℝ) < (T.eventCount.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hscaled : (0 : ℝ) ≤ mixedSmallActualScale S ν := by
    rw [mixedSmallActualScale]
    exact mul_nonneg (mul_nonneg hcb0 hP.le) hr0
  have hk0 : (0 : ℝ) < 1 + 4 / S.fastLower := by
    have h4 : (0 : ℝ) < 4 / S.fastLower := div_pos (by norm_num) S.fastLower_positive
    linarith
  have hLk : (0 : ℝ) <
      (64 * mixedContourBase (mixedRoomData S)) * (1 + 4 / S.fastLower) :=
    mul_pos (smallRoomFactor_pos S) hk0
  have hrle : mixedSmallResidueBase S ≤
      (64 * mixedContourBase (mixedRoomData S)) * (1 + 4 / S.fastLower) := by
    have hb := I.coefficients.base_paid
    have h4 : (4 : ℝ) * (1 + 4 / S.fastLower) ≤
        (64 * mixedContourBase (mixedRoomData S)) * (1 + 4 / S.fastLower) := by
      apply mul_le_mul_of_nonneg_right _ hk0.le
      have hfac := I.normal.factor_large
      linarith
    exact hb.trans h4
  by_cases hcharge : ν ∈ mixedMainCharges T.cost 0
  · by_cases hgroup : (mixedSlopeGroup T.cost 0 ν (mixedSmallSlopeIndex S ν m)).Nonempty
    · have hRg0 : (0 : ℝ) ≤ mixedRetainedComponentPrefactor S ν delta := by
        unfold mixedRetainedComponentPrefactor
        positivity
      have hw := smallWeight_room_bound I T pt hpt
      have hreg := smallRegularized_norm_le I hν T (mixedSmallSlopeIndex S ν m) l h hδ
        hsector hlow hgroup
      have hreg0 : (0 : ℝ) ≤ mixedSmallResidueBase S ^ (T.eventCount + 1) /
          (T.eventCount.factorial : ℝ) := by positivity
      have hmul : ‖T.weight pt * mixedSmallRegularized S ν T (mixedSmallSlopeIndex S ν m) l h‖ ≤
          (G.majorant T /
              ((64 * mixedContourBase (mixedRoomData S)) * (1 + 4 / S.fastLower)) ^ T.eventCount) *
            ((mixedSmallClusterBound S ν : ℝ) *
              (mixedRetainedComponentPrefactor S ν delta *
                (mixedSmallResidueBase S ^ (T.eventCount + 1) /
                  (T.eventCount.factorial : ℝ)))) := by
        rw [norm_mul]
        exact mul_le_mul hw hreg (norm_nonneg _)
          (div_nonneg (G.majorant_nonnegative T) (pow_nonneg hLk.le _))
      have harith := smallCoeff_arith (Mv := G.majorant T)
        (F := (T.eventCount.factorial : ℝ)) (r := mixedSmallResidueBase S)
        (Lk := (64 * mixedContourBase (mixedRoomData S)) * (1 + 4 / S.fastLower))
        (cb := (mixedSmallClusterBound S ν : ℝ)) (Rg := mixedRetainedComponentPrefactor S ν delta)
        (P := mixedSmallComponentPrefactor S ν) T.eventCount (G.majorant_nonnegative T) hF hr0
        hLk hrle hcb0 hRg0 hP
      have hgoal : ‖T.weight pt * mixedSmallRegularized S ν T (mixedSmallSlopeIndex S ν m) l h‖ ≤
          max 1 (mixedRetainedComponentPrefactor S ν delta / mixedSmallComponentPrefactor S ν) *
            mixedSmallActualScale S ν * (G.majorant T / (T.eventCount.factorial : ℝ)) := by
        refine hmul.trans ?_
        have hsc : mixedSmallActualScale S ν =
            (mixedSmallClusterBound S ν : ℝ) * mixedSmallComponentPrefactor S ν *
              mixedSmallResidueBase S := rfl
        rw [hsc]
        exact harith
      simpa [smallActualCoeff, hcharge] using hgoal
    · have hzero : mixedSmallRegularized S ν T (mixedSmallSlopeIndex S ν m) l h = 0 := by
        simp [mixedSmallRegularized, Finset.not_nonempty_iff_eq_empty.mp hgroup]
      simp only [smallActualCoeff, hcharge, if_true, hzero, mul_zero, norm_zero]
      exact mul_nonneg (mul_nonneg (le_trans (by norm_num) (le_max_left _ _)) hscaled)
        (div_nonneg (G.majorant_nonnegative T) hF.le)
  · simp only [smallActualCoeff, hcharge, if_false, norm_zero]
    exact mul_nonneg (mul_nonneg (le_trans (by norm_num) (le_max_left _ _)) hscaled)
      (div_nonneg (G.majorant_nonnegative T) hF.le)

/-! ### Cauchy estimates for the word jets (local copy) -/

/-- The retained window between two cutoffs `M ≤ M'` is of order `‖Dv‖ ^ (M + 1)`. A summand with slow
index `n` is its coefficient times `Dv ^ n`, and `smallActualCoeff_bound` bounds the coefficient by
`K · scale · (tree weight) ` with the factor `2 ^ n` absorbed by the majorant, so on `2 ‖Dv‖ ≤ 1` each
summand with `n > M` is at most `K · majorant · (2 ‖Dv‖) ^ (M + 1)`. Only the sector and margin hypotheses
at indices `≤ M'` are used. -/
private theorem smallRetainedSum_window_pow_bound {G : MixedTreeCoefficients S}
    (I : MixedSmallInputs G) {ν : ℝ} (hν : 0 ≤ ν) (l M M' : ℕ) (h Dv : ℂ)
    (pt : MixedCoefficientPoint S) {delta : ℝ} (hδ : 0 < delta)
    (hsector : ∀ m : ℕ, m ≤ M' → MixedRetainedSector S (mixedSmallSlopeIndex S ν m) h)
    (hlow : ∀ (T : OrderedMixedTree S) (m : ℕ), m ≤ M' →
      MixedRetainedLowMargin T ν (mixedSmallSlopeIndex S ν m) h delta)
    (hpt : pt ∈ mixedSmallCoefficientRoom G (64 * mixedContourBase (mixedRoomData S)))
    (hMM : M ≤ M') (hD : 2 * ‖Dv‖ ≤ 1) :
    ‖smallRetainedSum S ν l M' (h, (Dv, pt)) - smallRetainedSum S ν l M (h, (Dv, pt))‖ ≤
      max 1 (mixedRetainedComponentPrefactor S ν delta / mixedSmallComponentPrefactor S ν) *
        (2 * ‖Dv‖) ^ (M + 1) * ∑' i : MixedSmallActualIndex S, mixedSmallActualMajorant G ν i := by
  classical
  have hmaj_sum : Summable (fun i : MixedSmallActualIndex S => mixedSmallActualMajorant G ν i) :=
    I.actual.majorant_summable ν
  have hmaj_nn : ∀ i : MixedSmallActualIndex S, 0 ≤ mixedSmallActualMajorant G ν i :=
    fun i => I.actual.majorant_nonnegative ν i
  have hD0 : 0 ≤ 2 * ‖Dv‖ := by positivity
  have hK : 0 ≤ max 1 (mixedRetainedComponentPrefactor S ν delta / mixedSmallComponentPrefactor S ν) :=
    le_trans zero_le_one (le_max_left _ _)
  -- one summand with slow index at most `M'`
  have hterm : ∀ i : MixedSmallActualIndex S, i.1 ≤ M' →
      ‖mixedSmallActualTerm S ν l i (h, (Dv, pt))‖ ≤
        max 1 (mixedRetainedComponentPrefactor S ν delta / mixedSmallComponentPrefactor S ν) *
          mixedSmallActualMajorant G ν i * (2 * ‖Dv‖) ^ i.1 := by
    rintro ⟨n, T⟩ hn
    have hb := smallActualCoeff_bound I hν T n l h pt hδ (hsector n hn) (hlow T n hn) hpt
    have hmaj : mixedSmallActualMajorant G ν (n, T) * 2 ^ n =
        mixedSmallActualScale S ν * (G.majorant T / (T.eventCount.factorial : ℝ)) := by
      unfold mixedSmallActualMajorant
      have h2 : ((1 : ℝ) / 2) ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
      calc _ = mixedSmallActualScale S ν * (G.majorant T / (T.eventCount.factorial : ℝ)) *
            (((1 : ℝ) / 2) ^ n * 2 ^ n) := by ring
        _ = mixedSmallActualScale S ν * (G.majorant T / (T.eventCount.factorial : ℝ)) := by
          rw [h2, mul_one]
    have hb' : ‖smallActualCoeff S ν T n l h pt‖ ≤
        max 1 (mixedRetainedComponentPrefactor S ν delta / mixedSmallComponentPrefactor S ν) *
          (mixedSmallActualScale S ν * (G.majorant T / (T.eventCount.factorial : ℝ))) := by
      rw [← mul_assoc]
      exact hb
    rw [smallActualTerm_eq_coeff_mul S ν l n T h Dv pt, norm_mul, norm_pow]
    calc ‖smallActualCoeff S ν T n l h pt‖ * ‖Dv‖ ^ n
        ≤ max 1 (mixedRetainedComponentPrefactor S ν delta / mixedSmallComponentPrefactor S ν) *
            (mixedSmallActualScale S ν * (G.majorant T / (T.eventCount.factorial : ℝ))) *
              ‖Dv‖ ^ n :=
          mul_le_mul_of_nonneg_right hb' (pow_nonneg (norm_nonneg _) n)
      _ = max 1 (mixedRetainedComponentPrefactor S ν delta / mixedSmallComponentPrefactor S ν) *
            mixedSmallActualMajorant G ν (n, T) * (2 * ‖Dv‖) ^ n := by
          rw [mul_pow, ← hmaj]
          ring
  -- the two truncated sums as sums over all indices
  let f : MixedSmallActualIndex S → ℂ := fun i =>
    if i.1 ≤ M' then mixedSmallActualTerm S ν l i (h, (Dv, pt)) else 0
  let g : MixedSmallActualIndex S → ℂ := fun i =>
    if i.1 ≤ M then mixedSmallActualTerm S ν l i (h, (Dv, pt)) else 0
  have hf_bound : ∀ i : MixedSmallActualIndex S,
      ‖f i‖ ≤ max 1 (mixedRetainedComponentPrefactor S ν delta / mixedSmallComponentPrefactor S ν) *
        mixedSmallActualMajorant G ν i := by
    intro i
    by_cases hi : i.1 ≤ M'
    · simp only [f, if_pos hi]
      calc ‖mixedSmallActualTerm S ν l i (h, (Dv, pt))‖
          ≤ max 1 (mixedRetainedComponentPrefactor S ν delta / mixedSmallComponentPrefactor S ν) *
              mixedSmallActualMajorant G ν i * (2 * ‖Dv‖) ^ i.1 := hterm i hi
        _ ≤ max 1 (mixedRetainedComponentPrefactor S ν delta / mixedSmallComponentPrefactor S ν) *
              mixedSmallActualMajorant G ν i * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ hD0 hD) (mul_nonneg hK (hmaj_nn i))
        _ = max 1 (mixedRetainedComponentPrefactor S ν delta / mixedSmallComponentPrefactor S ν) *
              mixedSmallActualMajorant G ν i := mul_one _
    · simp only [f, if_neg hi, norm_zero]
      exact mul_nonneg hK (hmaj_nn i)
  have hg_bound : ∀ i : MixedSmallActualIndex S,
      ‖g i‖ ≤ max 1 (mixedRetainedComponentPrefactor S ν delta / mixedSmallComponentPrefactor S ν) *
        mixedSmallActualMajorant G ν i := by
    intro i
    by_cases hi : i.1 ≤ M
    · simp only [g, if_pos hi]
      calc ‖mixedSmallActualTerm S ν l i (h, (Dv, pt))‖
          ≤ max 1 (mixedRetainedComponentPrefactor S ν delta / mixedSmallComponentPrefactor S ν) *
              mixedSmallActualMajorant G ν i * (2 * ‖Dv‖) ^ i.1 := hterm i (le_trans hi hMM)
        _ ≤ max 1 (mixedRetainedComponentPrefactor S ν delta / mixedSmallComponentPrefactor S ν) *
              mixedSmallActualMajorant G ν i * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ hD0 hD) (mul_nonneg hK (hmaj_nn i))
        _ = max 1 (mixedRetainedComponentPrefactor S ν delta / mixedSmallComponentPrefactor S ν) *
              mixedSmallActualMajorant G ν i := mul_one _
    · simp only [g, if_neg hi, norm_zero]
      exact mul_nonneg hK (hmaj_nn i)
  have hdiff_bound : ∀ i : MixedSmallActualIndex S,
      ‖f i - g i‖ ≤ max 1 (mixedRetainedComponentPrefactor S ν delta / mixedSmallComponentPrefactor S ν) *
        (2 * ‖Dv‖) ^ (M + 1) * mixedSmallActualMajorant G ν i := by
    intro i
    by_cases hiM : i.1 ≤ M
    · have hiM' : i.1 ≤ M' := le_trans hiM hMM
      simp only [f, g, if_pos hiM, if_pos hiM', sub_self, norm_zero]
      exact mul_nonneg (mul_nonneg hK (pow_nonneg hD0 _)) (hmaj_nn i)
    · by_cases hiM' : i.1 ≤ M'
      · have hlt : M + 1 ≤ i.1 := Nat.lt_of_not_ge hiM
        simp only [f, g, if_neg hiM, if_pos hiM', sub_zero]
        calc ‖mixedSmallActualTerm S ν l i (h, (Dv, pt))‖
            ≤ max 1 (mixedRetainedComponentPrefactor S ν delta / mixedSmallComponentPrefactor S ν) *
                mixedSmallActualMajorant G ν i * (2 * ‖Dv‖) ^ i.1 := hterm i hiM'
          _ ≤ max 1 (mixedRetainedComponentPrefactor S ν delta / mixedSmallComponentPrefactor S ν) *
                mixedSmallActualMajorant G ν i * (2 * ‖Dv‖) ^ (M + 1) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hD0 hD hlt) (mul_nonneg hK (hmaj_nn i))
          _ = max 1 (mixedRetainedComponentPrefactor S ν delta / mixedSmallComponentPrefactor S ν) *
                (2 * ‖Dv‖) ^ (M + 1) * mixedSmallActualMajorant G ν i := by ring
      · simp only [f, g, if_neg hiM, if_neg hiM', sub_self, norm_zero]
        exact mul_nonneg (mul_nonneg hK (pow_nonneg hD0 _)) (hmaj_nn i)
  have hsf : Summable f :=
    Summable.of_norm_bounded (hmaj_sum.mul_left _) hf_bound
  have hsg : Summable g :=
    Summable.of_norm_bounded (hmaj_sum.mul_left _) hg_bound
  have hsd : Summable (fun i => f i - g i) :=
    Summable.of_norm_bounded (hmaj_sum.mul_left _) hdiff_bound
  have hR : smallRetainedSum S ν l M' (h, (Dv, pt)) - smallRetainedSum S ν l M (h, (Dv, pt)) =
      ∑' i, (f i - g i) := by
    show (∑' i, f i) - (∑' i, g i) = ∑' i, (f i - g i)
    exact (hsf.tsum_sub hsg).symm
  rw [hR]
  calc ‖∑' i, (f i - g i)‖ ≤ ∑' i, ‖f i - g i‖ := norm_tsum_le_tsum_norm hsd.norm
    _ ≤ ∑' i, max 1 (mixedRetainedComponentPrefactor S ν delta / mixedSmallComponentPrefactor S ν) *
          (2 * ‖Dv‖) ^ (M + 1) * mixedSmallActualMajorant G ν i :=
        hsd.norm.tsum_le_tsum hdiff_bound (hmaj_sum.mul_left _)
    _ = max 1 (mixedRetainedComponentPrefactor S ν delta / mixedSmallComponentPrefactor S ν) *
          (2 * ‖Dv‖) ^ (M + 1) * ∑' i, mixedSmallActualMajorant G ν i := tsum_mul_left

/-- The retained window between two cutoffs, as `smallRetainedSum_window_pow_bound`, but the pole margin is
assumed only for trees whose main charges contain `ν`; the other trees contribute no coefficient. -/
private theorem smallRetainedSum_window_pow_bound_charge {G : MixedTreeCoefficients S}
    (I : MixedSmallInputs G) {ν : ℝ} (hν : 0 ≤ ν) (l M M' : ℕ) (h Dv : ℂ)
    (pt : MixedCoefficientPoint S) {delta : ℝ} (hδ : 0 < delta)
    (hsector : ∀ m : ℕ, m ≤ M' → MixedRetainedSector S (mixedSmallSlopeIndex S ν m) h)
    (hlow : ∀ (T : OrderedMixedTree S) (m : ℕ), m ≤ M' → ν ∈ mixedMainCharges T.cost 0 →
      MixedRetainedLowMargin T ν (mixedSmallSlopeIndex S ν m) h delta)
    (hpt : pt ∈ mixedSmallCoefficientRoom G (64 * mixedContourBase (mixedRoomData S)))
    (hMM : M ≤ M') (hD : 2 * ‖Dv‖ ≤ 1) :
    ‖smallRetainedSum S ν l M' (h, (Dv, pt)) - smallRetainedSum S ν l M (h, (Dv, pt))‖ ≤
      max 1 (mixedRetainedComponentPrefactor S ν delta / mixedSmallComponentPrefactor S ν) *
        (2 * ‖Dv‖) ^ (M + 1) * ∑' i : MixedSmallActualIndex S, mixedSmallActualMajorant G ν i := by
  classical
  have hmaj_sum : Summable (fun i : MixedSmallActualIndex S => mixedSmallActualMajorant G ν i) :=
    I.actual.majorant_summable ν
  have hmaj_nn : ∀ i : MixedSmallActualIndex S, 0 ≤ mixedSmallActualMajorant G ν i :=
    fun i => I.actual.majorant_nonnegative ν i
  have hD0 : 0 ≤ 2 * ‖Dv‖ := by positivity
  have hK : 0 ≤ max 1 (mixedRetainedComponentPrefactor S ν delta / mixedSmallComponentPrefactor S ν) :=
    le_trans zero_le_one (le_max_left _ _)
  -- one summand with slow index at most `M'`
  have hterm : ∀ i : MixedSmallActualIndex S, i.1 ≤ M' →
      ‖mixedSmallActualTerm S ν l i (h, (Dv, pt))‖ ≤
        max 1 (mixedRetainedComponentPrefactor S ν delta / mixedSmallComponentPrefactor S ν) *
          mixedSmallActualMajorant G ν i * (2 * ‖Dv‖) ^ i.1 := by
    rintro ⟨n, T⟩ hn
    by_cases hc : ν ∈ mixedMainCharges T.cost 0
    · have hb := smallActualCoeff_bound I hν T n l h pt hδ (hsector n hn) (hlow T n hn hc) hpt
      have hmaj : mixedSmallActualMajorant G ν (n, T) * 2 ^ n =
          mixedSmallActualScale S ν * (G.majorant T / (T.eventCount.factorial : ℝ)) := by
        unfold mixedSmallActualMajorant
        have h2 : ((1 : ℝ) / 2) ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
        calc _ = mixedSmallActualScale S ν * (G.majorant T / (T.eventCount.factorial : ℝ)) *
              (((1 : ℝ) / 2) ^ n * 2 ^ n) := by ring
          _ = mixedSmallActualScale S ν * (G.majorant T / (T.eventCount.factorial : ℝ)) := by
            rw [h2, mul_one]
      have hb' : ‖smallActualCoeff S ν T n l h pt‖ ≤
          max 1 (mixedRetainedComponentPrefactor S ν delta / mixedSmallComponentPrefactor S ν) *
            (mixedSmallActualScale S ν * (G.majorant T / (T.eventCount.factorial : ℝ))) := by
        rw [← mul_assoc]
        exact hb
      rw [smallActualTerm_eq_coeff_mul S ν l n T h Dv pt, norm_mul, norm_pow]
      calc ‖smallActualCoeff S ν T n l h pt‖ * ‖Dv‖ ^ n
          ≤ max 1 (mixedRetainedComponentPrefactor S ν delta / mixedSmallComponentPrefactor S ν) *
              (mixedSmallActualScale S ν * (G.majorant T / (T.eventCount.factorial : ℝ))) *
                ‖Dv‖ ^ n :=
            mul_le_mul_of_nonneg_right hb' (pow_nonneg (norm_nonneg _) n)
        _ = max 1 (mixedRetainedComponentPrefactor S ν delta / mixedSmallComponentPrefactor S ν) *
              mixedSmallActualMajorant G ν (n, T) * (2 * ‖Dv‖) ^ n := by
            rw [mul_pow, ← hmaj]
            ring
    · have hz : smallActualCoeff S ν T n l h pt = 0 := by
        simp [smallActualCoeff, hc]
      rw [smallActualTerm_eq_coeff_mul S ν l n T h Dv pt, hz, zero_mul, norm_zero]
      exact mul_nonneg (mul_nonneg hK (hmaj_nn (n, T))) (pow_nonneg hD0 _)
  -- the two truncated sums as sums over all indices
  let f : MixedSmallActualIndex S → ℂ := fun i =>
    if i.1 ≤ M' then mixedSmallActualTerm S ν l i (h, (Dv, pt)) else 0
  let g : MixedSmallActualIndex S → ℂ := fun i =>
    if i.1 ≤ M then mixedSmallActualTerm S ν l i (h, (Dv, pt)) else 0
  have hf_bound : ∀ i : MixedSmallActualIndex S,
      ‖f i‖ ≤ max 1 (mixedRetainedComponentPrefactor S ν delta / mixedSmallComponentPrefactor S ν) *
        mixedSmallActualMajorant G ν i := by
    intro i
    by_cases hi : i.1 ≤ M'
    · simp only [f, if_pos hi]
      calc ‖mixedSmallActualTerm S ν l i (h, (Dv, pt))‖
          ≤ max 1 (mixedRetainedComponentPrefactor S ν delta / mixedSmallComponentPrefactor S ν) *
              mixedSmallActualMajorant G ν i * (2 * ‖Dv‖) ^ i.1 := hterm i hi
        _ ≤ max 1 (mixedRetainedComponentPrefactor S ν delta / mixedSmallComponentPrefactor S ν) *
              mixedSmallActualMajorant G ν i * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ hD0 hD) (mul_nonneg hK (hmaj_nn i))
        _ = max 1 (mixedRetainedComponentPrefactor S ν delta / mixedSmallComponentPrefactor S ν) *
              mixedSmallActualMajorant G ν i := mul_one _
    · simp only [f, if_neg hi, norm_zero]
      exact mul_nonneg hK (hmaj_nn i)
  have hg_bound : ∀ i : MixedSmallActualIndex S,
      ‖g i‖ ≤ max 1 (mixedRetainedComponentPrefactor S ν delta / mixedSmallComponentPrefactor S ν) *
        mixedSmallActualMajorant G ν i := by
    intro i
    by_cases hi : i.1 ≤ M
    · simp only [g, if_pos hi]
      calc ‖mixedSmallActualTerm S ν l i (h, (Dv, pt))‖
          ≤ max 1 (mixedRetainedComponentPrefactor S ν delta / mixedSmallComponentPrefactor S ν) *
              mixedSmallActualMajorant G ν i * (2 * ‖Dv‖) ^ i.1 := hterm i (le_trans hi hMM)
        _ ≤ max 1 (mixedRetainedComponentPrefactor S ν delta / mixedSmallComponentPrefactor S ν) *
              mixedSmallActualMajorant G ν i * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ hD0 hD) (mul_nonneg hK (hmaj_nn i))
        _ = max 1 (mixedRetainedComponentPrefactor S ν delta / mixedSmallComponentPrefactor S ν) *
              mixedSmallActualMajorant G ν i := mul_one _
    · simp only [g, if_neg hi, norm_zero]
      exact mul_nonneg hK (hmaj_nn i)
  have hdiff_bound : ∀ i : MixedSmallActualIndex S,
      ‖f i - g i‖ ≤ max 1 (mixedRetainedComponentPrefactor S ν delta / mixedSmallComponentPrefactor S ν) *
        (2 * ‖Dv‖) ^ (M + 1) * mixedSmallActualMajorant G ν i := by
    intro i
    by_cases hiM : i.1 ≤ M
    · have hiM' : i.1 ≤ M' := le_trans hiM hMM
      simp only [f, g, if_pos hiM, if_pos hiM', sub_self, norm_zero]
      exact mul_nonneg (mul_nonneg hK (pow_nonneg hD0 _)) (hmaj_nn i)
    · by_cases hiM' : i.1 ≤ M'
      · have hlt : M + 1 ≤ i.1 := Nat.lt_of_not_ge hiM
        simp only [f, g, if_neg hiM, if_pos hiM', sub_zero]
        calc ‖mixedSmallActualTerm S ν l i (h, (Dv, pt))‖
            ≤ max 1 (mixedRetainedComponentPrefactor S ν delta / mixedSmallComponentPrefactor S ν) *
                mixedSmallActualMajorant G ν i * (2 * ‖Dv‖) ^ i.1 := hterm i hiM'
          _ ≤ max 1 (mixedRetainedComponentPrefactor S ν delta / mixedSmallComponentPrefactor S ν) *
                mixedSmallActualMajorant G ν i * (2 * ‖Dv‖) ^ (M + 1) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hD0 hD hlt) (mul_nonneg hK (hmaj_nn i))
          _ = max 1 (mixedRetainedComponentPrefactor S ν delta / mixedSmallComponentPrefactor S ν) *
                (2 * ‖Dv‖) ^ (M + 1) * mixedSmallActualMajorant G ν i := by ring
      · simp only [f, g, if_neg hiM, if_neg hiM', sub_self, norm_zero]
        exact mul_nonneg (mul_nonneg hK (pow_nonneg hD0 _)) (hmaj_nn i)
  have hsf : Summable f :=
    Summable.of_norm_bounded (hmaj_sum.mul_left _) hf_bound
  have hsg : Summable g :=
    Summable.of_norm_bounded (hmaj_sum.mul_left _) hg_bound
  have hsd : Summable (fun i => f i - g i) :=
    Summable.of_norm_bounded (hmaj_sum.mul_left _) hdiff_bound
  have hR : smallRetainedSum S ν l M' (h, (Dv, pt)) - smallRetainedSum S ν l M (h, (Dv, pt)) =
      ∑' i, (f i - g i) := by
    show (∑' i, f i) - (∑' i, g i) = ∑' i, (f i - g i)
    exact (hsf.tsum_sub hsg).symm
  rw [hR]
  calc ‖∑' i, (f i - g i)‖ ≤ ∑' i, ‖f i - g i‖ := norm_tsum_le_tsum_norm hsd.norm
    _ ≤ ∑' i, max 1 (mixedRetainedComponentPrefactor S ν delta / mixedSmallComponentPrefactor S ν) *
          (2 * ‖Dv‖) ^ (M + 1) * mixedSmallActualMajorant G ν i :=
        hsd.norm.tsum_le_tsum hdiff_bound (hmaj_sum.mul_left _)
    _ = max 1 (mixedRetainedComponentPrefactor S ν delta / mixedSmallComponentPrefactor S ν) *
          (2 * ‖Dv‖) ^ (M + 1) * ∑' i, mixedSmallActualMajorant G ν i := tsum_mul_left

/-- Neighbouring bins of a charge at stage `false` differ only by the retained sums at the two cutoffs:
the free term cancels and the charge factor and the clock prefactors are common to both bins. -/
private theorem smallBaseValueAt_false_sub {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    {E : FlagChartExtension D} (g : MixedUnbalancedGeometry A d) (ε ε' ν : ℝ) (p : ℤ)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (pt : MixedCoefficientPoint S) (hcharge : ν ∈ smallChargeSet S) :
    smallBaseValueAt g E ε ε' ν false p y pt - smallBaseValueAt g E ε ε' ν false (p + 1) y pt =
      smallChargeFactor g ν y.1 * ∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
        smallClockPrefactor g ν l y.1 *
          (smallRetainedSum S ν l (fastCutoff ε p)
              (smallInverseRatio g E y, (fastSlotAt g y.1 .shift trivial, pt)) -
            smallRetainedSum S ν l (fastCutoff ε (p + 1))
              (smallInverseRatio g E y, (fastSlotAt g y.1 .shift trivial, pt))) := by
  simp only [smallBaseValueAt, if_pos hcharge, Bool.false_eq_true, ↓reduceIte,
    add_sub_add_left_eq_sub]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun l _ => (mul_sub _ _ _).symm

private def fixedDirectionJet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] : List E → (E → ℂ) → E → ℂ
  | [], f => f
  | v :: rest, f => fun x => fderiv ℂ (fixedDirectionJet rest f) x v

private def directionWeight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    List E → ℝ
  | [] => 1
  | v :: rest => (‖v‖ + 1) * directionWeight rest

private theorem directionWeight_pos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (directions : List E) : 0 < directionWeight directions := by
  induction directions with
  | nil => simp [directionWeight]
  | cons v rest ih =>
      rw [directionWeight]
      exact mul_pos (by positivity) ih

private theorem deriv_affine_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {G : E → ℂ} {y v : E}
    (hG : DifferentiableAt ℂ G y) :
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

private theorem fixedDirectionJet_analytic {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {U : Set E} (hU : IsOpen U)
    {f : E → ℂ} (hf : AnalyticOnNhd ℂ f U) (directions : List E) :
    AnalyticOnNhd ℂ (fixedDirectionJet directions f) U := by
  induction directions with
  | nil => exact hf
  | cons v rest ih =>
      have hderiv : AnalyticOnNhd ℂ (fderiv ℂ (fixedDirectionJet rest f)) U :=
        ih.fderiv
      have happ : AnalyticOnNhd ℂ
          (fun x => fderiv ℂ (fixedDirectionJet rest f) x v) U :=
        (ContinuousLinearMap.apply ℂ ℂ v).comp_analyticOnNhd hderiv
      simpa only [fixedDirectionJet] using happ

private theorem fixedDirectionJet_eq_mixedOutputJet (C : MixedCertificate K S)
    (f : (ℂ × ℂ) × MixedCoefficientPoint S → ℂ) (word : List (Fin a)) :
    fixedDirectionJet
      (word.map fun j => mixedDirection (C.layout (Pi.single j 1))) f =
        mixedOutputJet C f word := by
  induction word with
  | nil => rfl
  | cons j rest ih =>
      funext p
      change fderiv ℂ
          (fixedDirectionJet
            (rest.map fun j => mixedDirection (C.layout (Pi.single j 1))) f) p
          (mixedDirection (C.layout (Pi.single j 1))) =
        fderiv ℂ (mixedOutputJet C f rest) p
          (mixedDirection (C.layout (Pi.single j 1)))
      rw [ih]

private theorem fixedDirectionJet_bound_of_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {f : E → ℂ} {ρ M δ : ℝ} (hρ : 0 < ρ)
    (hδ : 0 < δ) (hana : AnalyticOnNhd ℂ f (Metric.ball (0 : E) ρ))
    (hbnd : ∀ y ∈ Metric.ball (0 : E) ρ, ‖f y‖ ≤ M) (N : ℕ)
    (directions : List E) (hlen : directions.length ≤ N) {y : E}
    (hy : y ∈ Metric.ball (0 : E) (ρ - directions.length * δ)) :
    ‖fixedDirectionJet directions f y‖ ≤
      M * δ⁻¹ ^ directions.length * directionWeight directions := by
  induction directions generalizing y with
  | nil =>
      have hyρ : y ∈ Metric.ball (0 : E) ρ := by simpa using hy
      simpa [fixedDirectionJet, directionWeight] using hbnd y hyρ
  | cons v rest ih =>
      have hlen' : rest.length + 1 ≤ N := by simpa using hlen
      have hrest : rest.length ≤ N := by omega
      have hpoint : dist y 0 < ρ - ((rest.length : ℝ) + 1) * δ := by
        simpa only [List.length_cons, Nat.cast_add, Nat.cast_one] using
          (Metric.mem_ball.mp hy)
      let ε : ℝ := δ / (‖v‖ + 1)
      have hden : 0 < ‖v‖ + 1 := by positivity
      have hε : 0 < ε := div_pos hδ hden
      have hdisp : ε * ‖v‖ ≤ δ := by
        have hmul : δ * ‖v‖ ≤ δ * (‖v‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [norm_nonneg v]) hδ.le
        calc
          ε * ‖v‖ = (δ * ‖v‖) / (‖v‖ + 1) := by dsimp [ε]; ring
          _ ≤ δ := (div_le_iff₀ hden).2 (by simpa using hmul)
      have hmove (t : ℂ) (ht : ‖t‖ ≤ ε) :
          dist (y + t • v) 0 < ρ - (rest.length : ℝ) * δ := by
        have htri : dist (y + t • v) 0 ≤ dist y 0 + ‖t‖ * ‖v‖ := by
          calc
            dist (y + t • v) 0 = ‖(y + t • v) - 0‖ := dist_eq_norm _ _
            _ = ‖y + t • v‖ := by simp
            _ ≤ ‖y‖ + ‖t • v‖ := norm_add_le _ _
            _ = dist y 0 + ‖t‖ * ‖v‖ := by simp [dist_eq_norm, norm_smul]
        have hsmall : dist y 0 + ‖t‖ * ‖v‖ ≤ dist y 0 + δ := by
          have h1 : ‖t‖ * ‖v‖ ≤ ε * ‖v‖ :=
            mul_le_mul_of_nonneg_right ht (norm_nonneg v)
          nlinarith [h1, hdisp]
        have hstrict : dist y 0 + δ < ρ - (rest.length : ℝ) * δ := by
          linarith [hpoint]
        exact (htri.trans hsmall).trans_lt hstrict
      have hyρ : y ∈ Metric.ball (0 : E) ρ := by
        apply Metric.mem_ball.mpr
        have hnonneg : 0 ≤ ((rest.length : ℝ) + 1) * δ :=
          mul_nonneg (by positivity) hδ.le
        have hle : ρ - ((rest.length : ℝ) + 1) * δ ≤ ρ := by linarith
        exact lt_of_lt_of_le hpoint hle
      have hjetana : AnalyticOnNhd ℂ (fixedDirectionJet rest f)
          (Metric.ball (0 : E) ρ) :=
        fixedDirectionJet_analytic Metric.isOpen_ball hana rest
      have hdiffAt : DifferentiableAt ℂ (fixedDirectionJet rest f) y :=
        (hjetana.differentiableOn).differentiableAt
          (Metric.isOpen_ball.mem_nhds hyρ)
      let G : E → ℂ := fixedDirectionJet rest f
      let L : ℂ → E := fun t => y + t • v
      let g : ℂ → ℂ := fun t => G (L t)
      have hSana : AnalyticOnNhd ℂ g (L ⁻¹' Metric.ball (0 : E)
          (ρ - (rest.length : ℝ) * δ)) := by
        intro t ht
        have hline : AnalyticAt ℂ L t :=
          analyticAt_const.add (analyticAt_id.smul analyticAt_const)
        change L t ∈ Metric.ball (0 : E) (ρ - (rest.length : ℝ) * δ) at ht
        have hrad : ρ - (rest.length : ℝ) * δ ≤ ρ := by
          exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hδ.le)
        have htρ : L t ∈ Metric.ball (0 : E) ρ :=
          Metric.mem_ball.mpr ((Metric.mem_ball.mp ht).trans_le hrad)
        have hcomp := AnalyticAt.comp (g := G) (f := L) (x := t)
          (hjetana (L t) htρ) hline
        simpa only [Function.comp_def, g] using hcomp
      have hsub : Metric.closedBall (0 : ℂ) ε ⊆
          L ⁻¹' Metric.ball (0 : E) (ρ - (rest.length : ℝ) * δ) := by
        intro t ht
        have ht_norm : ‖t‖ ≤ ε := by
          have hmem := Metric.mem_closedBall.mp ht
          simpa [dist_eq_norm] using hmem
        exact Metric.mem_ball.mpr (hmove t ht_norm)
      have hdiffCl : DiffContOnCl ℂ g (Metric.ball (0 : ℂ) ε) :=
        (hSana.differentiableOn).diffContOnCl_ball hsub
      have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) ε,
          ‖g z‖ ≤ M * δ⁻¹ ^ rest.length * directionWeight rest := by
        intro z hz
        have hznorm : ‖z‖ = ε := by
          have hmem := Metric.mem_sphere.mp hz
          simpa [dist_eq_norm] using hmem
        have hzle : ‖z‖ ≤ ε := hznorm.le
        have hbound := ih hrest (y := L z) (Metric.mem_ball.mpr (hmove z hzle))
        simpa [g, G, L] using hbound
      have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
        hε hdiffCl hsphere
      have hderivId : deriv g 0 = fderiv ℂ G y v := by
        simpa [g, G, L] using deriv_affine_comp (G := G) (y := y) (v := v) hdiffAt
      have hrecip : ε⁻¹ = δ⁻¹ * (‖v‖ + 1) := by
        dsimp [ε]
        field_simp [hδ.ne', hden.ne']
      have hpow : (M * δ⁻¹ ^ rest.length * directionWeight rest) / ε =
          M * δ⁻¹ ^ (rest.length + 1) * ((‖v‖ + 1) * directionWeight rest) := by
        rw [div_eq_mul_inv, hrecip, pow_succ]
        ring
      calc
        ‖fixedDirectionJet (v :: rest) f y‖ = ‖deriv g 0‖ := by
          rw [fixedDirectionJet, hderivId]
        _ ≤ (M * δ⁻¹ ^ rest.length * directionWeight rest) / ε := hcauchy
        _ = M * δ⁻¹ ^ (rest.length + 1) * ((‖v‖ + 1) * directionWeight rest) := hpow
        _ = M * δ⁻¹ ^ (v :: rest).length * directionWeight (v :: rest) := by
          simp [directionWeight, List.length_cons]

/-- Cauchy estimate for jets along a word: a jet at zero of a function holomorphic and bounded by `M` on the ball of
radius `ρ` is at most a constant of the word times `M / ρ ^ (length)`. Source: `08-mixed.tex:1130–1135`. -/
theorem smallJetCauchy_norm_le (C : MixedCertificate K S) (word : List (Fin a)) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ (f : (ℂ × ℂ) × MixedCoefficientPoint S → ℂ) (ρ M : ℝ), 0 < ρ →
      AnalyticOnNhd ℂ f (Metric.ball 0 ρ) → (∀ v ∈ Metric.ball (0 : (ℂ × ℂ) × MixedCoefficientPoint S) ρ, ‖f v‖ ≤ M) →
        ‖mixedOutputJet C f word 0‖ ≤ K₀ * M / ρ ^ word.length := by
  let directions : List ((ℂ × ℂ) × MixedCoefficientPoint S) :=
    word.map fun j => mixedDirection (C.layout (Pi.single j 1))
  let N : ℕ := word.length
  let K₀ : ℝ := (((N : ℝ) + 1) ^ N) * directionWeight directions
  have hK₀ : 0 ≤ K₀ := by
    dsimp [K₀]
    exact mul_nonneg (pow_nonneg (by positivity) _) (directionWeight_pos directions).le
  refine ⟨K₀, hK₀, ?_⟩
  intro f ρ M hρ hana hbnd
  let δ : ℝ := ρ / ((N : ℝ) + 1)
  have hδ : 0 < δ := div_pos hρ (by positivity)
  have hcenter : (0 : (ℂ × ℂ) × MixedCoefficientPoint S) ∈
      Metric.ball 0 (ρ - (directions.length : ℝ) * δ) := by
    apply Metric.mem_ball.mpr
    rw [dist_self]
    have hfrac : (N : ℝ) / ((N : ℝ) + 1) < 1 := by
      apply (div_lt_iff₀ (by positivity)).2
      linarith
    have hrad : (directions.length : ℝ) * δ < ρ := by
      have hlen : directions.length = N := by simp [N, directions]
      rw [hlen]
      calc
        (N : ℝ) * δ = ρ * ((N : ℝ) / ((N : ℝ) + 1)) := by
          dsimp [δ]
          ring
        _ < ρ * 1 := mul_lt_mul_of_pos_left hfrac hρ
        _ = ρ := by ring
    linarith
  have hgeneric := fixedDirectionJet_bound_of_ball hρ hδ hana hbnd N directions
    (by simp [N, directions]) hcenter
  have hjet : fixedDirectionJet directions f = mixedOutputJet C f word := by
    simpa [directions] using fixedDirectionJet_eq_mixedOutputJet C f word
  have hδinv : δ⁻¹ = ((N : ℝ) + 1) / ρ := by
    dsimp [δ]
    field_simp [hρ.ne', show (0 : ℝ) < (N : ℝ) + 1 by positivity]
  have hformula : M * δ⁻¹ ^ directions.length * directionWeight directions =
      K₀ * M / ρ ^ word.length := by
    rw [hδinv]
    dsimp [K₀]
    have hlen : directions.length = word.length := by simp [directions]
    rw [hlen, div_pow]
    field_simp [hρ.ne']
    ring
  simpa [hjet] using hgeneric.trans_eq hformula

/-- The retained cutoff `fastCutoff ε p` is monotone in the bin index. -/
private theorem fastCutoff_mono_of_le {ε : ℝ} (hε : 0 ≤ ε) {p q : ℤ} (hpq : p ≤ q) :
    fastCutoff ε p ≤ fastCutoff ε q := by
  unfold fastCutoff
  have hpow : (2 : ℝ) ^ p ≤ (2 : ℝ) ^ q := zpow_le_zpow_right₀ (by norm_num) hpq
  have hmul : ε * (2 : ℝ) ^ p ≤ ε * (2 : ℝ) ^ q := mul_le_mul_of_nonneg_left hpow hε
  exact Nat.add_le_add_right (Nat.floor_mono hmul) 1

/-- A function whose absolute value is at most `C` times the `(K+1)`-st power of one coordinate has vanishing
Taylor coefficients of every order whose exponent in that coordinate is at most `K`. -/
private theorem multiTaylorCoefficient_eq_zero_of_coord_bound {m : ℕ} (f : ComplexSpace m → ℂ)
    (t0 : Fin m) (K : ℕ) {ρ C : ℝ} (hρ : 0 < ρ) (hC : 0 ≤ C)
    (hf : AnalyticOnNhd ℂ f {y : ComplexSpace m | ∀ i, ‖y i‖ < 2 * ρ})
    (hb : ∀ y : ComplexSpace m, (∀ i, ‖y i‖ ≤ ρ) → ‖f y‖ ≤ C * ‖y t0‖ ^ (K + 1))
    (α : Fin m → ℕ) (hα : α t0 ≤ K) :
    multiTaylorCoefficient f α = 0 := by
  classical
  let w : Fin m → ℕ := fun i => if i = t0 then 1 else 0
  have hsum : ∑ i, w i * α i = α t0 := by
    simp [w]
  have hw : ∑ i, w i * α i ≤ K := by
    rw [hsum]
    exact hα
  refine multiTaylorCoefficient_eq_zero_of_weighted (C := C * ρ ^ (K + 1))
    (U := {y : ComplexSpace m | ∀ i, ‖y i‖ < 2 * ρ}) hf w K hρ ?_ hw
  intro ε hε hε1 y hy
  have hall : ∀ i, ‖y i‖ ≤ ρ := by
    intro i
    have h1 : ε ^ w i ≤ 1 := pow_le_one₀ hε.le hε1
    calc ‖y i‖ ≤ ε ^ w i * ρ := hy i
      _ ≤ 1 * ρ := mul_le_mul_of_nonneg_right h1 hρ.le
      _ = ρ := one_mul ρ
  have hyt : ‖y t0‖ ≤ ε * ρ := by
    have h := hy t0
    simpa [w] using h
  refine ⟨fun i => lt_of_le_of_lt (hall i) (by linarith), ?_⟩
  have hpow : ‖y t0‖ ^ (K + 1) ≤ (ε * ρ) ^ (K + 1) :=
    pow_le_pow_left₀ (norm_nonneg _) hyt _
  calc ‖f y‖ ≤ C * ‖y t0‖ ^ (K + 1) := hb y hall
    _ ≤ C * (ε * ρ) ^ (K + 1) := mul_le_mul_of_nonneg_left hpow hC
    _ = (C * ρ ^ (K + 1)) * ε ^ (K + 1) := by ring

/-- Separation from the pole lattices survives a perturbation of the point: the margin drops by at most the
total multiple times the perturbation. -/
private theorem poleSeparated_of_close (L : PositivePoleLattices) {z z' : ℂ} {δ η : ℝ}
    (hz : L.Separated z δ) (hη : ‖z' - z‖ ≤ η) :
    L.Separated z' (δ - (∑ j, L.multiple j) * η) := by
  unfold PositivePoleLattices.Separated at hz ⊢
  intro i q
  have hmi : 0 ≤ L.multiple i := (L.multiple_positive i).le
  have hsum : L.multiple i ≤ ∑ j, L.multiple j :=
    Finset.single_le_sum (fun j _ => (L.multiple_positive j).le) (Finset.mem_univ i)
  have hsumNonneg : 0 ≤ ∑ j, L.multiple j :=
    Finset.sum_nonneg fun j _ => (L.multiple_positive j).le
  have hv : ‖(L.multiple i : ℂ) * (z' - z)‖ ≤ (∑ j, L.multiple j) * η := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hmi]
    exact mul_le_mul hsum hη (norm_nonneg _) hsumNonneg
  have hu := hz i q
  have htri : ‖(L.multiple i : ℂ) * z - ((L.offset i + L.period i * q : ℝ) : ℂ)‖ ≤
      ‖(L.multiple i : ℂ) * z' - ((L.offset i + L.period i * q : ℝ) : ℂ)‖ +
        ‖(L.multiple i : ℂ) * (z' - z)‖ := by
    have heq : (L.multiple i : ℂ) * z - ((L.offset i + L.period i * q : ℝ) : ℂ) =
        ((L.multiple i : ℂ) * z' - ((L.offset i + L.period i * q : ℝ) : ℂ)) -
          (L.multiple i : ℂ) * (z' - z) := by ring
    rw [heq]
    exact norm_sub_le _ _
  linarith

/-- A function analytic on an open set `W` is analytic in the small arguments along the translates
`X ↦ (Y0.1 + X, Y0.2)` of a base point, on every set where these translates stay in `W`. -/
private theorem analyticOnNhd_translate_small {p n : ℕ} {W : Set ((Fin p → ℂ) × ComplexSpace n)}
    {V : (Fin p → ℂ) × ComplexSpace n → ℂ} (hV : AnalyticOnNhd ℂ V W)
    {Y0 : (Fin p → ℂ) × ComplexSpace n} {U : Set (Fin p → ℂ)} (hU : ∀ X ∈ U, (Y0.1 + X, Y0.2) ∈ W) :
    AnalyticOnNhd ℂ (fun X : Fin p → ℂ => V (Y0.1 + X, Y0.2)) U := by
  intro X hX
  have hF : AnalyticAt ℂ (fun X : Fin p → ℂ => ((Y0.1 + X, Y0.2) : (Fin p → ℂ) × ComplexSpace n)) X := by
    have heq : (fun X : Fin p → ℂ => ((Y0.1 + X, Y0.2) : (Fin p → ℂ) × ComplexSpace n)) =
        fun X => ContinuousLinearMap.inl ℂ (Fin p → ℂ) (ComplexSpace n) X +
          ((Y0.1, Y0.2) : (Fin p → ℂ) × ComplexSpace n) := by
      funext X
      ext <;> simp [add_comm]
    rw [heq]
    exact (ContinuousLinearMap.analyticAt (ContinuousLinearMap.inl ℂ (Fin p → ℂ) (ComplexSpace n)) X).add
      analyticAt_const
  exact AnalyticAt.comp (g := V) (f := fun X : Fin p → ℂ => ((Y0.1 + X, Y0.2) : (Fin p → ℂ) × ComplexSpace n))
    (hV _ (hU X hX)) hF

/-- Taylor coefficients of two functions analytic near a base point agree there when their difference is bounded
by `C ‖X t0‖ ^ (K+1)` on a polydisc of the small arguments and the base point has zero coordinate `t0`, for every
multi-index whose order in `t0` is at most `K`. -/
private theorem smallTaylorCoeff_eq_of_coord_bound {p n : ℕ}
    {W : Set ((Fin p → ℂ) × ComplexSpace n)} (hW : IsOpen W)
    {V₁ V₂ : (Fin p → ℂ) × ComplexSpace n → ℂ} (h₁ : AnalyticOnNhd ℂ V₁ W) (h₂ : AnalyticOnNhd ℂ V₂ W)
    {Y0 : (Fin p → ℂ) × ComplexSpace n} (hY0 : Y0 ∈ W) (t0 : Fin p) (hzero : Y0.1 t0 = 0)
    (K : ℕ) {ρ C : ℝ} (hρ : 0 < ρ) (hC : 0 ≤ C)
    (hpoly : ∀ X : Fin p → ℂ, (∀ i, ‖X i‖ < 2 * ρ) → (Y0.1 + X, Y0.2) ∈ W)
    (hb : ∀ X : Fin p → ℂ, (∀ i, ‖X i‖ ≤ ρ) →
      ‖V₁ (Y0.1 + X, Y0.2) - V₂ (Y0.1 + X, Y0.2)‖ ≤ C * ‖X t0‖ ^ (K + 1))
    (β : Fin p → ℕ) (hβ : β t0 ≤ K) :
    smallTaylorCoeff V₁ Y0 β = smallTaylorCoeff V₂ Y0 β := by
  have hset : {X : Fin p → ℂ | ∀ i, ‖X i‖ < 2 * ρ} = Metric.ball (0 : Fin p → ℂ) (2 * ρ) := by
    ext X
    rw [Set.mem_setOf_eq, mem_ball_zero_iff, pi_norm_lt_iff (by positivity : (0 : ℝ) < 2 * ρ)]
  have hpolyBall : ∀ X ∈ Metric.ball (0 : Fin p → ℂ) (2 * ρ), (Y0.1 + X, Y0.2) ∈ W := by
    intro X hX
    rw [mem_ball_zero_iff, pi_norm_lt_iff (by positivity : (0 : ℝ) < 2 * ρ)] at hX
    exact hpoly X hX
  have hA₁ : AnalyticOnNhd ℂ (fun X : Fin p → ℂ => V₁ (Y0.1 + X, Y0.2)) (Metric.ball 0 (2 * ρ)) :=
    analyticOnNhd_translate_small h₁ hpolyBall
  have hA₂ : AnalyticOnNhd ℂ (fun X : Fin p → ℂ => V₂ (Y0.1 + X, Y0.2)) (Metric.ball 0 (2 * ρ)) :=
    analyticOnNhd_translate_small h₂ hpolyBall
  have hAdiff : AnalyticOnNhd ℂ
      (fun X : Fin p → ℂ => V₁ (Y0.1 + X, Y0.2) - V₂ (Y0.1 + X, Y0.2)) {X | ∀ i, ‖X i‖ < 2 * ρ} := by
    rw [hset]
    exact hA₁.sub hA₂
  have hzeroCoeff := multiTaylorCoefficient_eq_zero_of_coord_bound
    (fun X : Fin p → ℂ => V₁ (Y0.1 + X, Y0.2) - V₂ (Y0.1 + X, Y0.2)) t0 K hρ hC hAdiff hb β hβ
  have hsub : multiTaylorCoefficient (fun X : Fin p → ℂ => V₁ (Y0.1 + X, Y0.2) - V₂ (Y0.1 + X, Y0.2)) β =
      multiTaylorCoefficient (fun X : Fin p → ℂ => V₁ (Y0.1 + X, Y0.2)) β -
        multiTaylorCoefficient (fun X : Fin p → ℂ => V₂ (Y0.1 + X, Y0.2)) β :=
    multiTaylorCoefficient_sub (by positivity : (0 : ℝ) < 2 * ρ) hA₁ hA₂ β
  rw [smallTaylorCoeff_eq_multiTaylorCoefficient hW h₁ hY0 β,
    smallTaylorCoeff_eq_multiTaylorCoefficient hW h₂ hY0 β]
  rw [hsub] at hzeroCoeff
  exact sub_eq_zero.mp hzeroCoeff

/-- At a point of the small arguments, neighbouring bins at stage `false` differ by at most the charge factor, the
clock prefactors and the retained window: a sum over the cluster of `(2 ‖D‖) ^ (M+1)` terms, with `M` the cutoff of
bin `p`. -/
private theorem smallBaseValueAt_false_diff_le {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    {E : FlagChartExtension D} (G : MixedTreeCoefficients S) (I : MixedSmallInputs G)
    (g : MixedUnbalancedGeometry A d) (ε ε' ν : ℝ) (hν : 0 ≤ ν) (hε : 0 ≤ ε) (p : ℤ)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) (pt : MixedCoefficientPoint S)
    (hcharge : ν ∈ smallChargeSet S) {delta : ℝ} (hδ : 0 < delta)
    (hsector : ∀ m : ℕ, m ≤ fastCutoff ε (p + 1) →
      MixedRetainedSector S (mixedSmallSlopeIndex S ν m) (smallInverseRatio g E y))
    (hlow : ∀ (T : OrderedMixedTree S) (m : ℕ), m ≤ fastCutoff ε (p + 1) → ν ∈ mixedMainCharges T.cost 0 →
      MixedRetainedLowMargin T ν (mixedSmallSlopeIndex S ν m) (smallInverseRatio g E y) delta)
    (hpt : pt ∈ mixedSmallCoefficientRoom G (64 * mixedContourBase (mixedRoomData S)))
    (hD : 2 * ‖fastSlotAt g y.1 .shift trivial‖ ≤ 1) {Cc Pc : ℝ}
    (hC : ‖smallChargeFactor g ν y.1‖ ≤ Cc)
    (hP : ∀ l : ℕ, l < mixedSmallClusterBound S ν → ‖smallClockPrefactor g ν l y.1‖ ≤ Pc) :
    ‖smallBaseValueAt g E ε ε' ν false p y pt - smallBaseValueAt g E ε ε' ν false (p + 1) y pt‖ ≤
      Cc * ((mixedSmallClusterBound S ν : ℝ) *
        (Pc * (max 1 (mixedRetainedComponentPrefactor S ν delta / mixedSmallComponentPrefactor S ν) *
          (2 * ‖fastSlotAt g y.1 .shift trivial‖) ^ (fastCutoff ε p + 1) *
            ∑' i : MixedSmallActualIndex S, mixedSmallActualMajorant G ν i))) := by
  have hM : fastCutoff ε p ≤ fastCutoff ε (p + 1) := fastCutoff_mono_of_le hε (by omega)
  rw [smallBaseValueAt_false_sub g ε ε' ν p y pt hcharge]
  have hwin : ∀ l : ℕ,
      ‖smallRetainedSum S ν l (fastCutoff ε p)
          (smallInverseRatio g E y, (fastSlotAt g y.1 .shift trivial, pt)) -
        smallRetainedSum S ν l (fastCutoff ε (p + 1))
          (smallInverseRatio g E y, (fastSlotAt g y.1 .shift trivial, pt))‖ ≤
      max 1 (mixedRetainedComponentPrefactor S ν delta / mixedSmallComponentPrefactor S ν) *
        (2 * ‖fastSlotAt g y.1 .shift trivial‖) ^ (fastCutoff ε p + 1) *
          ∑' i : MixedSmallActualIndex S, mixedSmallActualMajorant G ν i := by
    intro l
    rw [norm_sub_rev]
    exact smallRetainedSum_window_pow_bound_charge I hν l (fastCutoff ε p) (fastCutoff ε (p + 1))
      (smallInverseRatio g E y) (fastSlotAt g y.1 .shift trivial) pt hδ hsector hlow hpt hM hD
  have hterm : ∀ l ∈ Finset.range (mixedSmallClusterBound S ν),
      ‖smallClockPrefactor g ν l y.1 *
          (smallRetainedSum S ν l (fastCutoff ε p)
              (smallInverseRatio g E y, (fastSlotAt g y.1 .shift trivial, pt)) -
            smallRetainedSum S ν l (fastCutoff ε (p + 1))
              (smallInverseRatio g E y, (fastSlotAt g y.1 .shift trivial, pt)))‖ ≤
        Pc * (max 1 (mixedRetainedComponentPrefactor S ν delta / mixedSmallComponentPrefactor S ν) *
          (2 * ‖fastSlotAt g y.1 .shift trivial‖) ^ (fastCutoff ε p + 1) *
            ∑' i : MixedSmallActualIndex S, mixedSmallActualMajorant G ν i) := by
    intro l hl
    rw [norm_mul]
    exact mul_le_mul (hP l (Finset.mem_range.mp hl)) (hwin l) (norm_nonneg _)
      ((norm_nonneg _).trans (hP l (Finset.mem_range.mp hl)))
  rw [norm_mul]
  refine mul_le_mul hC ?_ (norm_nonneg _) ((norm_nonneg _).trans hC)
  refine (norm_sum_le _ _).trans ?_
  calc ∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
        ‖smallClockPrefactor g ν l y.1 *
            (smallRetainedSum S ν l (fastCutoff ε p)
                (smallInverseRatio g E y, (fastSlotAt g y.1 .shift trivial, pt)) -
              smallRetainedSum S ν l (fastCutoff ε (p + 1))
                (smallInverseRatio g E y, (fastSlotAt g y.1 .shift trivial, pt)))‖
      ≤ ∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
          Pc * (max 1 (mixedRetainedComponentPrefactor S ν delta / mixedSmallComponentPrefactor S ν) *
            (2 * ‖fastSlotAt g y.1 .shift trivial‖) ^ (fastCutoff ε p + 1) *
              ∑' i : MixedSmallActualIndex S, mixedSmallActualMajorant G ν i) := Finset.sum_le_sum hterm
    _ = (mixedSmallClusterBound S ν : ℝ) *
          (Pc * (max 1 (mixedRetainedComponentPrefactor S ν delta / mixedSmallComponentPrefactor S ν) *
            (2 * ‖fastSlotAt g y.1 .shift trivial‖) ^ (fastCutoff ε p + 1) *
              ∑' i : MixedSmallActualIndex S, mixedSmallActualMajorant G ν i)) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- The zero shift does not move the small arguments. -/
private theorem smallSlotShift_zero_small {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (ν : ℝ) (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) :
    smallSlotShift g ν 0 z = z := by
  funext t
  generalize hslot : ((fastSlotEquiv g).symm t).1 = s
  cases s <;> simp [smallSlotShift, fastClockShift, fastSlotShift, hslot]

/-- The shift coordinate of a shifted point is the original coordinate times an exponential factor
depending only on the shift vector. -/
private theorem smallSlotShift_shift_coord {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (ν : ℝ) (v : ℂ × ℂ) (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) :
    smallSlotShift g ν v z (fastSlotEquiv g ⟨FastSlot.shift, fastSlot_shift_valid g⟩) =
      z (fastSlotEquiv g ⟨FastSlot.shift, fastSlot_shift_valid g⟩) *
        Complex.exp (-((smallOmega S : ℝ) : ℂ) * fastClockShift v (otherMixedClock 0)) := by
  have hs : (fastSlotEquiv g).symm (fastSlotEquiv g ⟨FastSlot.shift, fastSlot_shift_valid g⟩) =
      ⟨FastSlot.shift, fastSlot_shift_valid g⟩ := Equiv.symm_apply_apply _ _
  simp only [smallSlotShift, hs, fastSlotShift]

/-- The shifted small arguments depend continuously on the pair of small arguments and shift vector near the origin
of the family `(X, v) ↦ smallSlotShift v (Y0.1 + X)`. -/
private theorem smallSlotShift_family_continuousAt {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ)
    (Y0 : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (hY0 : Y0.2 ∈ (fastChartData A).ordinaryDomain) :
    ContinuousAt (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) ×
        ((ℂ × ℂ) × MixedCoefficientPoint S) => smallSlotShift g ν w.2.1 (Y0.1 + w.1))
      ((0 : Fin (Fintype.card (FastSlotIndex g)) → ℂ), (0 : (ℂ × ℂ) × MixedCoefficientPoint S)) := by
  have hA := smallValue_shiftPoint_analyticAt (E := _) g (fastChartData A) ν
    (q := ((Y0.1, Y0.2), (0 : (ℂ × ℂ) × MixedCoefficientPoint S))) hY0
  have hc1 : ContinuousAt (fun q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
      ((ℂ × ℂ) × MixedCoefficientPoint S) => smallSlotShift g ν q.2.1 q.1.1) ((Y0.1, Y0.2), 0) :=
    (hA.continuousAt.fst).fst
  have hF : Continuous (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) ×
      ((ℂ × ℂ) × MixedCoefficientPoint S) => ((Y0.1 + w.1, Y0.2), w.2)) :=
    ((continuous_const.add continuous_fst).prodMk continuous_const).prodMk continuous_snd
  exact hc1.comp_of_eq hF.continuousAt (by simp)

/-- The pole ratio is the inverse of the inverse-ratio function of the small arguments. -/
private theorem smallInverseRatio_eq_inv_value {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    {E : FlagChartExtension D} (g : MixedUnbalancedGeometry A d)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) :
    smallInverseRatio g E y = ((fastPoleRatio g E).value y)⁻¹ := by
  unfold smallInverseRatio RationalPoleRatio.value
  rw [inv_div]

/-- The pole ratio is continuous in the small arguments at a point where its denominators do not vanish. -/
private theorem poleRatioValue_continuousAt_small {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) (E : FlagChartExtension D) (y2 : ComplexSpace n)
    (z0 : Fin (Fintype.card (FastSlotIndex g)) → ℂ)
    (hinv : z0 (fastPoleRatio g E).inverseSlot ≠ 0)
    (hden : 1 + ∑ t, (fastPoleRatio g E).denominator t y2 * z0 t ≠ 0) :
    ContinuousAt (fun z => (fastPoleRatio g E).value (z, y2)) z0 := by
  unfold RationalPoleRatio.value
  refine ContinuousAt.div ?_ ?_ (mul_ne_zero hinv hden)
  · exact ContinuousAt.mul continuousAt_const (by fun_prop)
  · fun_prop

/-- The inverse-ratio function is continuous in the small arguments where its numerator does not vanish. -/
private theorem smallInverseRatio_continuousAt_small {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) (E : FlagChartExtension D) (y2 : ComplexSpace n)
    (z0 : Fin (Fintype.card (FastSlotIndex g)) → ℂ)
    (hinv : z0 (fastPoleRatio g E).inverseSlot ≠ 0)
    (hden : 1 + ∑ t, (fastPoleRatio g E).denominator t y2 * z0 t ≠ 0)
    (hnum : (fastPoleRatio g E).unit y2 * (1 + ∑ t, (fastPoleRatio g E).numerator t y2 * z0 t) ≠ 0) :
    ContinuousAt (fun z => smallInverseRatio g E (z, y2)) z0 := by
  have hval : (fastPoleRatio g E).value (z0, y2) ≠ 0 :=
    div_ne_zero hnum (mul_ne_zero hinv hden)
  have hfun : (fun z => smallInverseRatio g E (z, y2)) =
      fun z => ((fastPoleRatio g E).value (z, y2))⁻¹ :=
    funext fun z => smallInverseRatio_eq_inv_value g (z, y2)
  rw [hfun]
  exact (poleRatioValue_continuousAt_small g E y2 z0 hinv hden).inv₀ hval

/-- The leading coefficient of each clock is nonzero. -/
private theorem leadingCoeff_ne_zero_small {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) (c : Fin 2) : (g.leadingCoeff c : ℂ) ≠ 0 := by
  have h : 0 < g.leadingCoeff c := g.leading_pos c
  exact_mod_cast h.ne'

/-- The charge factor is continuous in the small arguments. -/
private theorem smallChargeFactor_continuousAt {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) (ν : ℝ) (z0 : Fin (Fintype.card (FastSlotIndex g)) → ℂ) :
    ContinuousAt (fun z => smallChargeFactor g ν z) z0 := by
  unfold smallChargeFactor
  split_ifs
  · exact continuousAt_const
  · exact (continuous_apply _).continuousAt

/-- The clock-power prefactor is continuous in the small arguments where the other clock's base does not vanish. -/
private theorem smallClockPrefactor_continuousAt {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (l : ℕ) (z0 : Fin (Fintype.card (FastSlotIndex g)) → ℂ)
    (h2 : (g.leadingCoeff (otherMixedClock 0) : ℂ) * (1 + smallTheta g (otherMixedClock 0) z0) ≠ 0) :
    ContinuousAt (fun z => smallClockPrefactor g ν l z) z0 := by
  unfold smallClockPrefactor
  have hθ : ∀ c : Fin 2, Continuous (fun z => smallTheta g c z) := fun c => by
    unfold smallTheta
    fun_prop
  refine ContinuousAt.mul (ContinuousAt.mul ?_ ?_) ?_
  · exact ((continuous_const.mul (continuous_const.add (hθ 0))).continuousAt).pow _
  · exact ((continuous_apply _).continuousAt).pow _
  · exact ((((continuous_const.mul (continuous_const.add (hθ _))).continuousAt).inv₀ h2).mul
      (continuous_apply _).continuousAt).pow _

/-- A separation at a point persists near it with a fixed positive margin, when the point moves continuously. -/
private theorem separated_eventually_of_continuousAt {X : Type*} [TopologicalSpace X] (L : PositivePoleLattices)
    {x0 : X} {F : X → ℂ} {δ : ℝ} (hδ : 0 < δ) (hF : ContinuousAt F x0) (hsep : L.Separated (F x0) δ) :
    ∃ δ' : ℝ, 0 < δ' ∧ ∀ᶠ x in nhds x0, L.Separated (F x) δ' := by
  have hLnn : 0 ≤ ∑ j, L.multiple j := Finset.sum_nonneg fun j _ => (L.multiple_positive j).le
  have hne : (∑ j, L.multiple j) + 1 ≠ 0 := by positivity
  have hη : 0 < δ / (2 * ((∑ j, L.multiple j) + 1)) := by positivity
  have hkey : ((∑ j, L.multiple j) + 1) * (δ / (2 * ((∑ j, L.multiple j) + 1))) = δ / 2 := by
    field_simp
  have hev : ∀ᶠ x in nhds x0, dist (F x) (F x0) < δ / (2 * ((∑ j, L.multiple j) + 1)) :=
    Metric.tendsto_nhds.mp hF.tendsto _ hη
  refine ⟨δ / 2, by positivity, ?_⟩
  filter_upwards [hev] with x hx
  have h1 := poleSeparated_of_close L hsep (z' := F x) (η := δ / (2 * ((∑ j, L.multiple j) + 1)))
    (by rw [← dist_eq_norm]; exact hx.le)
  have hbound : δ / 2 ≤ δ - (∑ j, L.multiple j) * (δ / (2 * ((∑ j, L.multiple j) + 1))) := by
    nlinarith [hkey, hη, hLnn]
  unfold PositivePoleLattices.Separated at h1 ⊢
  intro i q
  exact le_trans hbound (h1 i q)

/-- A point of a room, with a coefficient point in the coefficient box, lies in the joint wide room. -/
private theorem smallJointWideRoom_of_room {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2} {E : FlagChartExtension D}
    (G : MixedTreeCoefficients S) (g : MixedUnbalancedGeometry A d) (Y : MixedChartData A E) (ε r ν : ℝ)
    (s : Bool) (p : ℤ) (hr : 0 ≤ r)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) (pt : MixedCoefficientPoint S)
    (hy : y ∈ smallPresRoom G g Y ε r ν s p)
    (hpt : pt ∈ mixedSmallCoefficientRoom G (64 * mixedContourBase (mixedRoomData S))) :
    (y, pt) ∈ smallJointWideRoom G g Y ε r ν s p := by
  obtain ⟨h1, _, h3, h4, h5, h6, h7⟩ := hy
  exact ⟨h1, hpt, fun t => lt_of_lt_of_le (h3 t) (by linarith), h4, h5, h6, h7⟩

/-- In a room at stage `false`, the retained sector holds for every cutoff index of the bin. -/
private theorem smallPresRoom_false_sector {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2} {E : FlagChartExtension D}
    {G : MixedTreeCoefficients S} (I : MixedSmallInputs G) (g : MixedUnbalancedGeometry A d)
    (Y : MixedChartData A E) (ε r ν : ℝ) (p : ℤ)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (hy : y ∈ smallPresRoom G g Y ε r ν false p) :
    ∀ m : ℕ, m ≤ fastCutoff ε p →
      MixedRetainedSector S (mixedSmallSlopeIndex S ν m) (smallInverseRatio g E y) := by
  intro m hm
  have hstage := hy.2.2.2.2.2.1 rfl
  obtain ⟨hinv, hR, hre, hbud, _⟩ := hstage
  have hnum : g.ratioUnit E y.2 * (1 + ∑ t, (fastPoleRatio g E).numerator t y.2 * y.1 t) ≠ 0 := hy.2.2.2.1
  have hden : 1 + ∑ t, (fastPoleRatio g E).denominator t y.2 * y.1 t ≠ 0 := hy.2.2.2.2.1
  have hne : smallInverseRatio g E y ≠ 0 := by
    unfold smallInverseRatio
    exact div_ne_zero (mul_ne_zero hinv hden) hnum
  exact ⟨hne, hR.le, by linarith [hre], smallValue_slope_product_bound I ν (fastCutoff ε p) m _ hm hbud⟩

private theorem smallJet_analyticOnNhd
    {U : Set (((ℂ × ℂ) × MixedCoefficientPoint S))} (hU : IsOpen U)
    (f : ((ℂ × ℂ) × MixedCoefficientPoint S) → ℂ)
    (hf : AnalyticOnNhd ℂ f U) (word : List (Fin a)) :
    AnalyticOnNhd ℂ (mixedOutputJet C f word) U := by
  induction word with
  | nil => exact hf
  | cons j rest ih =>
      have hrest : AnalyticOnNhd ℂ (mixedOutputJet C f rest) U := ih
      have hderiv := hrest.fderiv_of_isOpen hU
      let e := mixedDirection (C.layout (Pi.single j 1))
      have happly := (ContinuousLinearMap.apply ℂ ℂ e).comp_analyticOnNhd hderiv
      have heq : (ContinuousLinearMap.apply ℂ ℂ e) ∘ (fderiv ℂ (mixedOutputJet C f rest)) =
          (fun x => fderiv ℂ (mixedOutputJet C f rest) x e) := rfl
      rw [heq] at happly
      simpa [mixedOutputJet, e] using happly

private theorem smallJet_sub_on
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
        smallJet_analyticOnNhd hU _ (hf.sub hg) rest
      have hG : AnalyticOnNhd ℂ (mixedOutputJet C f rest) U :=
        smallJet_analyticOnNhd hU f hf rest
      have hH : AnalyticOnNhd ℂ (mixedOutputJet C g rest) U :=
        smallJet_analyticOnNhd hU g hg rest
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

/-- The shifted value of a bin is analytic in the shift vector on any set where the shifted points lie in the joint
wide room. -/
private theorem smallValueShift_analyticOnNhd_shift {A : PrimitiveFlagMap (.mixed S C) D}
    (G : MixedTreeCoefficients S) (g : MixedUnbalancedGeometry A 0) (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G) (ν : ℝ) (s : Bool) (p : ℤ)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (hy : y.2 ∈ (fastChartData A).ordinaryDomain) (U : Set ((ℂ × ℂ) × MixedCoefficientPoint S))
    (hU : ∀ v ∈ U, ((smallSlotShift g ν v.1 y.1, y.2),
      fastCoefficientPoint (fastChartData A) y.2 + v.2) ∈
        smallJointWideRoom G g (fastChartData A) κ.cutoff κ.slot ν s p) :
    AnalyticOnNhd ℂ (fun v => smallValueShift g (fastChartData A) κ.cutoff κ.gevrey ν s p y v) U := by
  intro v hv
  have hΦ := smallValue_shiftPoint_analyticAt g (fastChartData A) ν (q := (y, v)) hy
  have hι : AnalyticAt ℂ (fun v' : (ℂ × ℂ) × MixedCoefficientPoint S => (y, v')) v := by
    have heq : (fun v' : (ℂ × ℂ) × MixedCoefficientPoint S => (y, v')) =
        fun v' => ContinuousLinearMap.inr ℂ (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n))
          ((ℂ × ℂ) × MixedCoefficientPoint S) v' + ((y, (0 : (ℂ × ℂ) × MixedCoefficientPoint S)) :
            ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × ((ℂ × ℂ) × MixedCoefficientPoint S)) := by
      funext v'
      ext <;> simp
    rw [heq]
    exact (ContinuousLinearMap.analyticAt _ v).add analyticAt_const
  have hJ := smallBaseValueAt_analyticOnNhd_joint G g I κ (fastChartData A) ν s p
  have hA := hJ _ (hU v hv)
  exact AnalyticAt.comp (f := fun v' : (ℂ × ℂ) × MixedCoefficientPoint S =>
    ((smallSlotShift g ν v'.1 y.1, y.2), fastCoefficientPoint (fastChartData A) y.2 + v'.2)) hA (hΦ.comp hι)

/-- Lowering the margin keeps the low-margin property. -/
private theorem margin_mono_of_le {T : OrderedMixedTree S} {ν : ℝ} {B : ℚ} {h : ℂ} {δ δ' : ℝ} (hle : δ' ≤ δ)
    (hm : MixedRetainedLowMargin T ν B h δ) : MixedRetainedLowMargin T ν B h δ' := by
  unfold MixedRetainedLowMargin at hm ⊢
  intro j hj hw
  exact le_trans hle (hm j hj hw)

/-- The inverse-ratio function of a point of a room at stage `false` is nonzero. -/
private theorem smallInverseRatio_ne_zero_of_room {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    {E : FlagChartExtension D} {G : MixedTreeCoefficients S} (g : MixedUnbalancedGeometry A d)
    (Y : MixedChartData A E) (ε r ν : ℝ) (p : ℤ)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (hy : y ∈ smallPresRoom G g Y ε r ν false p) : smallInverseRatio g E y ≠ 0 := by
  have hinv := (hy.2.2.2.2.2.1 rfl).1
  have hnum : g.ratioUnit E y.2 * (1 + ∑ t, (fastPoleRatio g E).numerator t y.2 * y.1 t) ≠ 0 := hy.2.2.2.1
  have hden : 1 + ∑ t, (fastPoleRatio g E).denominator t y.2 * y.1 t ≠ 0 := hy.2.2.2.2.1
  unfold smallInverseRatio
  exact div_ne_zero (mul_ne_zero hinv hden) hnum

/-- The fast-clock shift is bounded by the shift vector. -/
private theorem fastClockShift_norm_le (v : ℂ × ℂ) (c : Fin 2) : ‖fastClockShift v c‖ ≤ ‖v‖ := by
  unfold fastClockShift
  split_ifs
  · exact norm_fst_le v
  · exact norm_snd_le v

/-- The shift coordinate of a shifted point is at most `exp ω` times the original one, for shift vectors of norm at
most one. -/
private theorem smallSlotShift_shift_norm_le {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (ν : ℝ) (v : ℂ × ℂ) (hv : ‖v‖ ≤ 1) (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) :
    ‖smallSlotShift g ν v z (fastSlotEquiv g ⟨FastSlot.shift, fastSlot_shift_valid g⟩)‖ ≤
      Real.exp (smallOmega S : ℝ) * ‖z (fastSlotEquiv g ⟨FastSlot.shift, fastSlot_shift_valid g⟩)‖ := by
  rw [smallSlotShift_shift_coord, norm_mul, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine (Complex.norm_exp_le_exp_norm _).trans ?_
  apply Real.exp_le_exp.mpr
  have hω : 0 ≤ (smallOmega S : ℝ) := (smallOmega_real_pos S).le
  rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hω]
  have hc := fastClockShift_norm_le v (otherMixedClock 0)
  nlinarith [norm_nonneg (fastClockShift v (otherMixedClock 0))]

/-- At a point of the room of bin `p + 1`, neighbouring bins at stage `false` differ by the pointwise window bound,
with the pole margin taken from a separation `δu` and the inverse-ratio lower bound `η`. -/
private theorem smallBaseValueAt_false_diff_point {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    {E : FlagChartExtension D} {G : MixedTreeCoefficients S} (I : MixedSmallInputs G)
    (g : MixedUnbalancedGeometry A d) (Y : MixedChartData A E) (ε ε' ν : ℝ) (hν : 0 ≤ ν) (hε : 0 ≤ ε)
    (r : ℝ) (p : ℤ) (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) (pt : MixedCoefficientPoint S)
    (hcharge : ν ∈ smallChargeSet S) (hy : y ∈ smallPresRoom G g Y ε r ν false (p + 1))
    (hpt : pt ∈ mixedSmallCoefficientRoom G (64 * mixedContourBase (mixedRoomData S)))
    {δu η : ℝ} (hδu : 0 < δu) (hη : 0 < η) (hηle : η ≤ ‖smallInverseRatio g E y‖)
    (hsep : (smallPoleLattices S ν).Separated ((fastPoleRatio g E).value y) δu)
    (hD : 2 * ‖fastSlotAt g y.1 .shift trivial‖ ≤ 1) {Cc Pc : ℝ}
    (hC : ‖smallChargeFactor g ν y.1‖ ≤ Cc)
    (hP : ∀ l : ℕ, l < mixedSmallClusterBound S ν → ‖smallClockPrefactor g ν l y.1‖ ≤ Pc) :
    ‖smallBaseValueAt g E ε ε' ν false p y pt - smallBaseValueAt g E ε ε' ν false (p + 1) y pt‖ ≤
      Cc * ((mixedSmallClusterBound S ν : ℝ) *
        (Pc * (max 1 (mixedRetainedComponentPrefactor S ν (δu * η / (mixedRateDenominator S : ℝ)) /
            mixedSmallComponentPrefactor S ν) *
          (2 * ‖fastSlotAt g y.1 .shift trivial‖) ^ (fastCutoff ε p + 1) *
            ∑' i : MixedSmallActualIndex S, mixedSmallActualMajorant G ν i))) := by
  have hD0 : (0 : ℝ) < (mixedRateDenominator S : ℝ) := by exact_mod_cast I.costs.denominator_positive
  have hh : smallInverseRatio g E y ≠ 0 := smallInverseRatio_ne_zero_of_room g Y ε r ν (p + 1) y hy
  refine smallBaseValueAt_false_diff_le G I g ε ε' ν hν hε p y pt hcharge
    (delta := δu * η / (mixedRateDenominator S : ℝ)) (div_pos (mul_pos hδu hη) hD0)
    (smallPresRoom_false_sector I g Y ε r ν (p + 1) y hy) ?_ hpt hD hC hP
  intro T m _ hcl
  have hpole : (smallPoleLattices S ν).Separated (smallInverseRatio g E y)⁻¹ δu := by
    rw [smallInverseRatio_eq_inv_value, inv_inv]
    exact hsep
  have hmarg := smallValue_admissible_low_margin_charge I hν T m hcl (smallInverseRatio g E y) hh δu hδu hpole
  exact margin_mono_of_le (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hηle hδu.le) hD0.le) hmarg

/-- The coefficient box is open (its four defining norm inequalities are strict). -/
private theorem mixedCoefficientBox_isOpen_small (S : MixedSpec) (a r s : ℝ) :
    IsOpen (mixedCoefficientBox S a r s) := by
  unfold mixedCoefficientBox
  simp only [setOf_and]
  exact IsOpen.inter (isOpen_lt (by fun_prop) continuous_const)
    (IsOpen.inter (isOpen_lt (by fun_prop) continuous_const)
      (IsOpen.inter (isOpen_lt (by fun_prop) continuous_const) (isOpen_lt (by fun_prop) continuous_const)))

/-- Uniform data near a room point of the family `(X, v) ↦ smallSlotShift v (Y0.1 + X)`: the shifted points stay in both
rooms, the pole separation and the inverse-ratio lower bound persist, and the charge and clock-prefactor bounds hold. -/
private theorem smallValue_family_data {A : PrimitiveFlagMap (.mixed S C) D} {G : MixedTreeCoefficients S}
    (g : MixedUnbalancedGeometry A 0) (κ : MixedSmallConstants g G) (ν : ℝ) (p : ℤ)
    (Y0 : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (hY0p : Y0 ∈ smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν false p)
    (hY0p1 : Y0 ∈ smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν false (p + 1)) :
    ∃ ε1 δ1 η Cc Pc : ℝ, 0 < ε1 ∧ ε1 ≤ 1 ∧ ε1 * (2 * Real.exp (smallOmega S : ℝ)) ≤ 1 ∧ 0 < δ1 ∧
      0 < η ∧ 0 ≤ Cc ∧ 0 ≤ Pc ∧
      ∀ (X : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (v : (ℂ × ℂ) × MixedCoefficientPoint S),
        ‖X‖ < ε1 → ‖v‖ < ε1 →
        (smallSlotShift g ν v.1 (Y0.1 + X), Y0.2) ∈
            smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν false p ∧
        (smallSlotShift g ν v.1 (Y0.1 + X), Y0.2) ∈
            smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν false (p + 1) ∧
        fastCoefficientPoint (fastChartData A) Y0.2 + v.2 ∈
            mixedSmallCoefficientRoom G (64 * mixedContourBase (mixedRoomData S)) ∧
        (smallPoleLattices S ν).Separated
            ((fastPoleRatio g (fastExtension D)).value (smallSlotShift g ν v.1 (Y0.1 + X), Y0.2)) δ1 ∧
        η ≤ ‖smallInverseRatio g (fastExtension D) (smallSlotShift g ν v.1 (Y0.1 + X), Y0.2)‖ ∧
        ‖smallChargeFactor g ν (smallSlotShift g ν v.1 (Y0.1 + X))‖ ≤ Cc ∧
        ∀ l : ℕ, l < mixedSmallClusterBound S ν →
          ‖smallClockPrefactor g ν l (smallSlotShift g ν v.1 (Y0.1 + X))‖ ≤ Pc := by
  have hY0ord : Y0.2 ∈ (fastChartData A).ordinaryDomain := hY0p.1
  obtain ⟨Zf, hZf⟩ : ∃ Zf : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) ×
      ((ℂ × ℂ) × MixedCoefficientPoint S) → (Fin (Fintype.card (FastSlotIndex g)) → ℂ),
      ∀ w, Zf w = smallSlotShift g ν w.2.1 (Y0.1 + w.1) := ⟨_, fun w => rfl⟩
  have hZc : ContinuousAt Zf ((0 : Fin (Fintype.card (FastSlotIndex g)) → ℂ), (0 : (ℂ × ℂ) × MixedCoefficientPoint S)) := by
    have hfun : Zf = fun w => smallSlotShift g ν w.2.1 (Y0.1 + w.1) := funext hZf
    rw [hfun]
    exact smallSlotShift_family_continuousAt g ν Y0 hY0ord
  have hZ0 : Zf ((0 : Fin (Fintype.card (FastSlotIndex g)) → ℂ), (0 : (ℂ × ℂ) × MixedCoefficientPoint S)) = Y0.1 := by
    rw [hZf]
    simp [smallSlotShift_zero_small]
  have hden0 : 1 + ∑ t, (fastPoleRatio g (fastExtension D)).denominator t Y0.2 * Y0.1 t ≠ 0 :=
    hY0p.2.2.2.2.1
  have hinv0 : Y0.1 (fastPoleRatio g (fastExtension D)).inverseSlot ≠ 0 :=
    (hY0p.2.2.2.2.2.1 rfl).1
  have hnum0 : g.ratioUnit (fastExtension D) Y0.2 *
      (1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t Y0.2 * Y0.1 t) ≠ 0 := hY0p.2.2.2.1
  have hadm0 := (hY0p.2.2.2.2.2.1 rfl).2.2.2.2
  obtain ⟨δ0, hδ0, hsep0⟩ := hadm0
  have hh0 : smallInverseRatio g (fastExtension D) Y0 ≠ 0 :=
    smallInverseRatio_ne_zero_of_room g (fastChartData A) κ.cutoff κ.slot ν p Y0 hY0p
  have hpos0 : 0 < ‖smallInverseRatio g (fastExtension D) Y0‖ := norm_pos_iff.mpr hh0
  have hbox : IsOpen (mixedSmallCoefficientRoom G (64 * mixedContourBase (mixedRoomData S))) := by
    unfold mixedSmallCoefficientRoom
    exact mixedCoefficientBox_isOpen_small S _ _ _
  -- eventual rooms
  have hE1 : ∀ᶠ w in nhds ((0 : Fin (Fintype.card (FastSlotIndex g)) → ℂ), (0 : (ℂ × ℂ) × MixedCoefficientPoint S)),
      (Zf w, Y0.2) ∈ smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν false p := by
    have hcΨ : ContinuousAt (fun w => (Zf w, Y0.2)) ((0 : Fin (Fintype.card (FastSlotIndex g)) → ℂ),
        (0 : (ℂ × ℂ) × MixedCoefficientPoint S)) := hZc.prodMk continuousAt_const
    have hmem : (Zf ((0 : Fin (Fintype.card (FastSlotIndex g)) → ℂ), (0 : (ℂ × ℂ) × MixedCoefficientPoint S)), Y0.2) ∈
        smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν false p := by
      rw [hZ0]
      exact hY0p
    exact hcΨ.eventually_mem ((smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν false p).mem_nhds hmem)
  have hE2 : ∀ᶠ w in nhds ((0 : Fin (Fintype.card (FastSlotIndex g)) → ℂ), (0 : (ℂ × ℂ) × MixedCoefficientPoint S)),
      (Zf w, Y0.2) ∈ smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν false (p + 1) := by
    have hcΨ : ContinuousAt (fun w => (Zf w, Y0.2)) ((0 : Fin (Fintype.card (FastSlotIndex g)) → ℂ),
        (0 : (ℂ × ℂ) × MixedCoefficientPoint S)) := hZc.prodMk continuousAt_const
    have hmem : (Zf ((0 : Fin (Fintype.card (FastSlotIndex g)) → ℂ), (0 : (ℂ × ℂ) × MixedCoefficientPoint S)), Y0.2) ∈
        smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν false (p + 1) := by
      rw [hZ0]
      exact hY0p1
    exact hcΨ.eventually_mem ((smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν false (p + 1)).mem_nhds hmem)
  have hcP : ContinuousAt (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) ×
      ((ℂ × ℂ) × MixedCoefficientPoint S) => fastCoefficientPoint (fastChartData A) Y0.2 + w.2.2)
      ((0 : Fin (Fintype.card (FastSlotIndex g)) → ℂ), (0 : (ℂ × ℂ) × MixedCoefficientPoint S)) :=
    (continuous_const.add (continuous_snd.comp continuous_snd)).continuousAt
  have hmemP : fastCoefficientPoint (fastChartData A) Y0.2 + (0 : (ℂ × ℂ) × MixedCoefficientPoint S).2 ∈
      mixedSmallCoefficientRoom G (64 * mixedContourBase (mixedRoomData S)) := by
    have h := (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν false p hY0p).2.1
    simpa using h
  have hE3 := hcP.eventually_mem (hbox.mem_nhds hmemP)
  have hV : ContinuousAt (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) ×
      ((ℂ × ℂ) × MixedCoefficientPoint S) => (fastPoleRatio g (fastExtension D)).value (Zf w, Y0.2))
      ((0 : Fin (Fintype.card (FastSlotIndex g)) → ℂ), (0 : (ℂ × ℂ) × MixedCoefficientPoint S)) :=
    (poleRatioValue_continuousAt_small g (fastExtension D) Y0.2 Y0.1 hinv0 hden0).comp_of_eq hZc hZ0
  have hsep0' : (smallPoleLattices S ν).Separated
      ((fastPoleRatio g (fastExtension D)).value (Zf ((0 : Fin (Fintype.card (FastSlotIndex g)) → ℂ),
        (0 : (ℂ × ℂ) × MixedCoefficientPoint S)), Y0.2)) δ0 := by
    rw [hZ0]
    exact hsep0
  obtain ⟨δ1, hδ1, hE4⟩ := separated_eventually_of_continuousAt (smallPoleLattices S ν) hδ0 hV hsep0'
  have hHc : ContinuousAt (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) ×
      ((ℂ × ℂ) × MixedCoefficientPoint S) => ‖smallInverseRatio g (fastExtension D) (Zf w, Y0.2)‖)
      ((0 : Fin (Fintype.card (FastSlotIndex g)) → ℂ), (0 : (ℂ × ℂ) × MixedCoefficientPoint S)) :=
    ((smallInverseRatio_continuousAt_small g (fastExtension D) Y0.2 Y0.1 hinv0 hden0 hnum0).comp_of_eq
      hZc hZ0).norm
  have hltH : ‖smallInverseRatio g (fastExtension D) Y0‖ / 2 <
      ‖smallInverseRatio g (fastExtension D) (Zf ((0 : Fin (Fintype.card (FastSlotIndex g)) → ℂ),
        (0 : (ℂ × ℂ) × MixedCoefficientPoint S)), Y0.2)‖ := by
    rw [hZ0]
    exact half_lt_self hpos0
  have hE5 := Filter.Tendsto.eventually hHc (lt_mem_nhds hltH)
  have hCc : ContinuousAt (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) ×
      ((ℂ × ℂ) × MixedCoefficientPoint S) => ‖smallChargeFactor g ν (Zf w)‖)
      ((0 : Fin (Fintype.card (FastSlotIndex g)) → ℂ), (0 : (ℂ × ℂ) × MixedCoefficientPoint S)) :=
    ((smallChargeFactor_continuousAt g ν Y0.1).comp_of_eq hZc hZ0).norm
  have hltC : ‖smallChargeFactor g ν (Zf ((0 : Fin (Fintype.card (FastSlotIndex g)) → ℂ),
      (0 : (ℂ × ℂ) × MixedCoefficientPoint S)))‖ < ‖smallChargeFactor g ν Y0.1‖ + 1 := by
    rw [hZ0]
    linarith
  have hE6 := Filter.Tendsto.eventually hCc (gt_mem_nhds hltC)
  have hden0' : (g.leadingCoeff (otherMixedClock 0) : ℂ) * (1 + smallTheta g (otherMixedClock 0) Y0.1) ≠ 0 :=
    mul_ne_zero (leadingCoeff_ne_zero_small g _) hden0
  have hPl : ∀ l : ℕ, ContinuousAt (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) ×
      ((ℂ × ℂ) × MixedCoefficientPoint S) => ‖smallClockPrefactor g ν l (Zf w)‖)
      ((0 : Fin (Fintype.card (FastSlotIndex g)) → ℂ), (0 : (ℂ × ℂ) × MixedCoefficientPoint S)) :=
    fun l => ((smallClockPrefactor_continuousAt g ν l Y0.1 hden0').comp_of_eq hZc hZ0).norm
  have hE7 : ∀ᶠ w in nhds ((0 : Fin (Fintype.card (FastSlotIndex g)) → ℂ),
      (0 : (ℂ × ℂ) × MixedCoefficientPoint S)),
      ∀ l ∈ Finset.range (mixedSmallClusterBound S ν),
        ‖smallClockPrefactor g ν l (Zf w)‖ < ‖smallClockPrefactor g ν l Y0.1‖ + 1 := by
    rw [Filter.eventually_all_finset]
    intro l _
    have hl : ‖smallClockPrefactor g ν l (Zf ((0 : Fin (Fintype.card (FastSlotIndex g)) → ℂ),
        (0 : (ℂ × ℂ) × MixedCoefficientPoint S)))‖ < ‖smallClockPrefactor g ν l Y0.1‖ + 1 := by
      rw [hZ0]
      linarith
    exact Filter.Tendsto.eventually (hPl l) (gt_mem_nhds hl)
  have hall := hE1.and (hE2.and (hE3.and (hE4.and (hE5.and (hE6.and hE7)))))
  obtain ⟨ε0, hε0, hball⟩ := Metric.eventually_nhds_iff.mp hall
  refine ⟨min (min ε0 1) (1 / (2 * Real.exp (smallOmega S : ℝ))), δ1,
    ‖smallInverseRatio g (fastExtension D) Y0‖ / 2, ‖smallChargeFactor g ν Y0.1‖ + 1,
    ∑ l ∈ Finset.range (mixedSmallClusterBound S ν), (‖smallClockPrefactor g ν l Y0.1‖ + 1),
    lt_min (lt_min hε0 one_pos) (by positivity), (min_le_left _ _).trans (min_le_right _ _),
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _), hδ1,
    half_pos hpos0, by positivity, Finset.sum_nonneg (fun l _ => by positivity), ?_⟩
  intro X v hX hv
  have hX' : ‖X‖ < ε0 := lt_of_lt_of_le hX ((min_le_left _ _).trans (min_le_left _ _))
  have hv' : ‖v‖ < ε0 := lt_of_lt_of_le hv ((min_le_left _ _).trans (min_le_left _ _))
  have hd : dist (X, v) ((0 : Fin (Fintype.card (FastSlotIndex g)) → ℂ),
      (0 : (ℂ × ℂ) × MixedCoefficientPoint S)) < ε0 := by
    rw [Prod.dist_eq]
    exact max_lt (by rw [dist_zero_right]; exact hX') (by rw [dist_zero_right]; exact hv')
  obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hball hd
  have hZv : Zf (X, v) = smallSlotShift g ν v.1 (Y0.1 + X) := hZf (X, v)
  rw [hZv] at q1 q2 q4 q5 q6 q7
  refine ⟨q1, q2, q3, q4, le_of_lt q5, le_of_lt q6, fun l hl => ?_⟩
  exact le_trans (le_of_lt (q7 l (Finset.mem_range.mpr hl)))
    (Finset.single_le_sum (f := fun l => ‖smallClockPrefactor g ν l Y0.1‖ + 1)
      (fun l _ => by positivity) (Finset.mem_range.mpr hl))

/-- Neighbouring presentation values differ by a function of the shift coordinate that is `O(‖X t0‖^(M+1))`
near a base point with zero shift coordinate, where `M = fastCutoff κ.cutoff p` is the cutoff of bin `p`.
Proof route: `smallBaseValueAt_false_sub` gives the difference as a charge factor times the
clock prefactors times the window `smallRetainedSum` difference; `smallRetainedSum_window_pow_bound_charge` bounds the
window by `(2 ‖D‖)^(M+1)` with `D = X t0 · exp(…)` (`smallSlotShift`), with the sector from the room of bin `p + 1`
(`smallValue_slope_product_bound`) and the margin from `smallValue_admissible_low_margin_charge` at a point where
`Admissible` holds with a margin that stays uniform near the base point (`poleSeparated_of_close`, continuity of
`value` in the small arguments, `smallInverseRatio = (value)⁻¹`). The prefactors and the charge factor are bounded
near the base point by continuity (they are nonzero there by the room). The jet in the ordinary-slot directions is
bounded by `smallJetCauchy_norm_le` after `mixedOutputJet_sub_on` (linearity). -/
private theorem smallValue_diff_bound_near {A : PrimitiveFlagMap (.mixed S C) D}
    (G : MixedTreeCoefficients S) (g : MixedUnbalancedGeometry A 0) (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G) (aword : List (Fin a)) (ν : ℝ) (hν : 0 ≤ ν)
    (hcharge : ν ∈ smallChargeSet S) (j : Fin m) (hlead1 : g.leadingNode 1 < j)
    (hjratio : j ≤ g.ratioNode) (p : ℤ) (Y0 : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (hY0p : Y0 ∈ smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν (bandStage g.ratioNode j.val) p)
    (hY0p1 : Y0 ∈ smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν (bandStage g.ratioNode j.val) (p + 1))
    (hzero : Y0.1 (fastSlotEquiv g ⟨FastSlot.shift, fastSlot_shift_valid g⟩) = 0) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      (∀ X : Fin (Fintype.card (FastSlotIndex g)) → ℂ, (∀ i, ‖X i‖ < 2 * ρ) →
        (Y0.1 + X, Y0.2) ∈
          smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν (bandStage g.ratioNode j.val) p ∩
            smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν (bandStage g.ratioNode j.val) (p + 1)) ∧
      (∀ X : Fin (Fintype.card (FastSlotIndex g)) → ℂ, (∀ i, ‖X i‖ ≤ ρ) →
        ‖smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν (bandStage g.ratioNode j.val) p
            (Y0.1 + X, Y0.2) -
          smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν (bandStage g.ratioNode j.val) (p + 1)
            (Y0.1 + X, Y0.2)‖ ≤
          C * ‖X (fastSlotEquiv g ⟨FastSlot.shift, fastSlot_shift_valid g⟩)‖ ^ (fastCutoff κ.cutoff p + 1)) := by
  have hst : bandStage g.ratioNode j.val = false :=
    decide_eq_false (not_lt.mpr (Fin.le_iff_val_le_val.mp hjratio))
  rw [hst] at hY0p hY0p1 ⊢
  have hY0ord : Y0.2 ∈ (fastChartData A).ordinaryDomain := hY0p.1
  obtain ⟨ε1, δ1, η, Cc, Pc, hε1, hε1le, hε1D, hδ1, hη, hCc, hPc, hfam⟩ :=
    smallValue_family_data g κ ν p Y0 hY0p hY0p1
  have hωpos : 0 < Real.exp (smallOmega S : ℝ) := Real.exp_pos _
  obtain ⟨Kc, hKc⟩ : ∃ K : ℝ, K = max 1 (mixedRetainedComponentPrefactor S ν
      (δ1 * η / (mixedRateDenominator S : ℝ)) / mixedSmallComponentPrefactor S ν) := ⟨_, rfl⟩
  obtain ⟨S0, hS0⟩ : ∃ s : ℝ, s = ∑' i : MixedSmallActualIndex S, mixedSmallActualMajorant G ν i :=
    ⟨_, rfl⟩
  have hKcnn : 0 ≤ Kc := hKc ▸ le_trans zero_le_one (le_max_left _ _)
  have hS0nn : 0 ≤ S0 := hS0 ▸ tsum_nonneg (fun i => I.actual.majorant_nonnegative ν i)
  have hNn : (0 : ℝ) ≤ (mixedSmallClusterBound S ν : ℝ) := Nat.cast_nonneg _
  obtain ⟨Acoef, hAcoef⟩ : ∃ A : ℝ, A = Cc * ((mixedSmallClusterBound S ν : ℝ) * (Pc * (Kc * S0))) :=
    ⟨_, rfl⟩
  have hAnn : 0 ≤ Acoef := hAcoef ▸ mul_nonneg hCc (mul_nonneg hNn (mul_nonneg hPc (mul_nonneg hKcnn hS0nn)))
  obtain ⟨K₀, hK₀, hcau⟩ := smallJetCauchy_norm_le C aword
  have hρ : 0 < ε1 / 2 := half_pos hε1
  refine ⟨ε1 / 2, K₀ * Acoef * (2 * Real.exp (smallOmega S : ℝ)) ^ (fastCutoff κ.cutoff p + 1) /
    (ε1 / 2) ^ aword.length, hρ, ?_, ?_, ?_⟩
  · exact div_nonneg (mul_nonneg (mul_nonneg hK₀ hAnn) (pow_nonneg (by positivity) _))
      (pow_nonneg hρ.le _)
  · intro X hX
    have hXn : ‖X‖ < ε1 := (pi_norm_lt_iff hε1).mpr (fun i => by have := hX i; linarith)
    obtain ⟨q1, q2, _, _, _, _, _⟩ := hfam X 0 hXn (by simpa using hε1)
    simp only [Prod.fst_zero, smallSlotShift_zero_small] at q1 q2
    exact ⟨smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν false p q1,
      smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν false (p + 1) q2⟩
  · intro X hX
    have hXn : ‖X‖ ≤ ε1 / 2 := (pi_norm_le_iff_of_nonneg hρ.le).mpr hX
    have hXlt : ‖X‖ < ε1 := lt_of_le_of_lt hXn (half_lt_self hε1)
    have hjp : ∀ v ∈ Metric.ball (0 : (ℂ × ℂ) × MixedCoefficientPoint S) ε1,
        ((smallSlotShift g ν v.1 (Y0.1 + X), Y0.2), fastCoefficientPoint (fastChartData A) Y0.2 + v.2) ∈
          smallJointWideRoom G g (fastChartData A) κ.cutoff κ.slot ν false p := by
      intro v hv
      rw [mem_ball_zero_iff] at hv
      obtain ⟨q1, _, q3, _, _, _, _⟩ := hfam X v hXlt hv
      exact smallJointWideRoom_of_room G g (fastChartData A) κ.cutoff κ.slot ν false p
        (le_of_lt κ.slot_pos) _ _ q1 q3
    have hjp1 : ∀ v ∈ Metric.ball (0 : (ℂ × ℂ) × MixedCoefficientPoint S) ε1,
        ((smallSlotShift g ν v.1 (Y0.1 + X), Y0.2), fastCoefficientPoint (fastChartData A) Y0.2 + v.2) ∈
          smallJointWideRoom G g (fastChartData A) κ.cutoff κ.slot ν false (p + 1) := by
      intro v hv
      rw [mem_ball_zero_iff] at hv
      obtain ⟨_, q2, q3, _, _, _, _⟩ := hfam X v hXlt hv
      exact smallJointWideRoom_of_room G g (fastChartData A) κ.cutoff κ.slot ν false (p + 1)
        (le_of_lt κ.slot_pos) _ _ q2 q3
    have hA₁ := smallValueShift_analyticOnNhd_shift G g I κ ν false p (Y0.1 + X, Y0.2) hY0ord
      (Metric.ball (0 : (ℂ × ℂ) × MixedCoefficientPoint S) ε1) hjp
    have hA₂ := smallValueShift_analyticOnNhd_shift G g I κ ν false (p + 1) (Y0.1 + X, Y0.2) hY0ord
      (Metric.ball (0 : (ℂ × ℂ) × MixedCoefficientPoint S) ε1) hjp1
    have hlin := smallJet_sub_on (C := C) Metric.isOpen_ball _ _ hA₁ hA₂ aword
    have hlin0 := hlin 0 (Metric.mem_ball_self hε1)
    have hFb : ∀ v ∈ Metric.ball (0 : (ℂ × ℂ) × MixedCoefficientPoint S) (ε1 / 2),
        ‖smallValueShift g (fastChartData A) κ.cutoff κ.gevrey ν false p (Y0.1 + X, Y0.2) v -
          smallValueShift g (fastChartData A) κ.cutoff κ.gevrey ν false (p + 1) (Y0.1 + X, Y0.2) v‖ ≤
          Acoef * (2 * Real.exp (smallOmega S : ℝ) *
            ‖X (fastSlotEquiv g ⟨FastSlot.shift, fastSlot_shift_valid g⟩)‖) ^ (fastCutoff κ.cutoff p + 1) := by
      intro v hv
      rw [mem_ball_zero_iff] at hv
      have hvlt : ‖v‖ < ε1 := lt_of_lt_of_le hv (by linarith)
      obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hfam X v hXlt hvlt
      have hvn : ‖v.1‖ ≤ 1 := (norm_fst_le v).trans (hvlt.le.trans hε1le)
      have hDle : ‖fastSlotAt g (smallSlotShift g ν v.1 (Y0.1 + X), Y0.2).1 FastSlot.shift trivial‖ ≤
          Real.exp (smallOmega S : ℝ) * ‖X (fastSlotEquiv g ⟨FastSlot.shift, fastSlot_shift_valid g⟩)‖ := by
        have h2 := smallSlotShift_shift_norm_le g ν v.1 hvn (Y0.1 + X)
        simp only [Pi.add_apply, hzero, zero_add] at h2
        exact h2
      have hXt : ‖X (fastSlotEquiv g ⟨FastSlot.shift, fastSlot_shift_valid g⟩)‖ ≤ ε1 :=
        (norm_le_pi_norm X _).trans (hXlt.le.trans le_rfl)
      have hDbound : 2 * ‖fastSlotAt g (smallSlotShift g ν v.1 (Y0.1 + X), Y0.2).1 FastSlot.shift trivial‖ ≤ 1 := by
        have h4 : Real.exp (smallOmega S : ℝ) * ‖X (fastSlotEquiv g ⟨FastSlot.shift, fastSlot_shift_valid g⟩)‖ ≤
            Real.exp (smallOmega S : ℝ) * ε1 := mul_le_mul_of_nonneg_left hXt hωpos.le
        nlinarith [hε1D, hDle, h4]
      have hb1 := smallBaseValueAt_false_diff_point I g (fastChartData A) κ.cutoff κ.gevrey ν hν
        κ.cutoff_pos.le κ.slot p (smallSlotShift g ν v.1 (Y0.1 + X), Y0.2)
        (fastCoefficientPoint (fastChartData A) Y0.2 + v.2) hcharge q2 q3 hδ1 hη q5 q4 hDbound q6 q7
      rw [← hKc, ← hS0] at hb1
      have hpow : (2 * ‖fastSlotAt g (smallSlotShift g ν v.1 (Y0.1 + X), Y0.2).1 FastSlot.shift trivial‖) ^
          (fastCutoff κ.cutoff p + 1) ≤
          (2 * Real.exp (smallOmega S : ℝ) * ‖X (fastSlotEquiv g ⟨FastSlot.shift, fastSlot_shift_valid g⟩)‖) ^
            (fastCutoff κ.cutoff p + 1) :=
        pow_le_pow_left₀ (by positivity) (by linarith [hDle]) _
      have hmono : Cc * ((mixedSmallClusterBound S ν : ℝ) * (Pc * (Kc *
          (2 * ‖fastSlotAt g (smallSlotShift g ν v.1 (Y0.1 + X), Y0.2).1 FastSlot.shift trivial‖) ^
            (fastCutoff κ.cutoff p + 1) * S0))) ≤
          Cc * ((mixedSmallClusterBound S ν : ℝ) * (Pc * (Kc *
            (2 * Real.exp (smallOmega S : ℝ) * ‖X (fastSlotEquiv g ⟨FastSlot.shift, fastSlot_shift_valid g⟩)‖) ^
              (fastCutoff κ.cutoff p + 1) * S0))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hKcnn) hS0nn) hPc) hNn) hCc
      rw [hAcoef]
      exact (hb1.trans hmono).trans (le_of_eq (by ring))
    have hAF : AnalyticOnNhd ℂ (fun v => smallValueShift g (fastChartData A) κ.cutoff κ.gevrey ν false p
        (Y0.1 + X, Y0.2) v - smallValueShift g (fastChartData A) κ.cutoff κ.gevrey ν false (p + 1)
        (Y0.1 + X, Y0.2) v) (Metric.ball (0 : (ℂ × ℂ) × MixedCoefficientPoint S) (ε1 / 2)) :=
      (hA₁.sub hA₂).mono (Metric.ball_subset_ball (by linarith))
    have hcau' := hcau _ (ε1 / 2) _ hρ hAF hFb
    have hEq : smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν false p (Y0.1 + X, Y0.2) -
        smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν false (p + 1) (Y0.1 + X, Y0.2) =
        mixedOutputJet C (fun v => smallValueShift g (fastChartData A) κ.cutoff κ.gevrey ν false p
          (Y0.1 + X, Y0.2) v - smallValueShift g (fastChartData A) κ.cutoff κ.gevrey ν false (p + 1)
          (Y0.1 + X, Y0.2) v) aword 0 := hlin0.symm
    rw [hEq]
    exact hcau'.trans (le_of_eq (by rw [mul_pow]; ring))

section PointAtContinuity

variable {E : FlagChartExtension D}

private theorem ptc_continuous_complexOrdinaryPart :
    Continuous (complexOrdinaryPart : ComplexSpace (n + k) → ComplexSpace n) :=
  continuous_pi fun j => continuous_apply (Fin.castAdd k j)

private theorem ptc_continuous_complexFreePart :
    Continuous (complexFreePart : ComplexSpace (n + k) → ComplexSpace k) :=
  continuous_pi fun j => continuous_apply (Fin.natAdd n j)

private theorem ptc_continuous_flagScaleStep (F : FlagSignature m k) :
    Continuous (fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
      flagScaleStep F q.1.1 q.1.2 q.2) := by
  apply continuous_pi
  intro i
  by_cases hi : i ∈ Set.range F.freeNode
  · have heq : (fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
        flagScaleStep F q.1.1 q.1.2 q.2 i) = (fun q => q.1.2 (Classical.choose hi)) := by
      funext q
      simp [flagScaleStep, hi]
    rw [heq]
    exact (continuous_apply (Classical.choose hi)).comp (continuous_snd.comp continuous_fst)
  · have heq : (fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
        flagScaleStep F q.1.1 q.1.2 q.2 i) =
        (fun q => Complex.exp ((∑ j : Fin m, (F.coefficient i j : ℂ) * q.2 j) + q.1.1 i)) := by
      funext q
      simp [flagScaleStep, hi]
    rw [heq]
    refine Continuous.cexp ?_
    refine Continuous.add ?_ ((continuous_apply i).comp (continuous_fst.comp continuous_fst))
    exact continuous_finsetSum Finset.univ (fun j _ =>
      continuous_const.mul ((continuous_apply j).comp continuous_snd))

private theorem ptc_layerFlagScaleTransition_iter_fst (F : FlagSignature m k) (r : ℕ)
    (p : ComplexSpace m × ComplexSpace k) :
    ((fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
      (q.1, flagScaleStep F q.1.1 q.1.2 q.2))^[r] (p, (0 : ComplexSpace m))).1 = p := by
  let T : ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) →
      ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) := fun q =>
    (q.1, flagScaleStep F q.1.1 q.1.2 q.2)
  change (T^[r] (p, (0 : ComplexSpace m))).1 = p
  induction r with
  | zero => rfl
  | succ r ih =>
      rw [Function.iterate_succ_apply']
      simp [T, ih]

private theorem ptc_layerFlagScaleTransition_iter_snd (F : FlagSignature m k) (r : ℕ)
    (p : ComplexSpace m × ComplexSpace k) :
    ((fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
      (q.1, flagScaleStep F q.1.1 q.1.2 q.2))^[r] (p, (0 : ComplexSpace m))).2 =
      (flagScaleStep F p.1 p.2)^[r] 0 := by
  let T : ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) →
      ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) := fun q =>
    (q.1, flagScaleStep F q.1.1 q.1.2 q.2)
  change (T^[r] (p, (0 : ComplexSpace m))).2 = (flagScaleStep F p.1 p.2)^[r] 0
  induction r with
  | zero => rfl
  | succ r ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      simp only [T]
      rw [ptc_layerFlagScaleTransition_iter_fst F r p, ih]

private theorem ptc_continuous_flagScaleVector (F : FlagSignature m k) :
    Continuous (fun p : ComplexSpace m × ComplexSpace k => flagScaleVector F p.1 p.2) := by
  let T : ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) →
      ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) := fun q =>
    (q.1, flagScaleStep F q.1.1 q.1.2 q.2)
  have hT : Continuous T := continuous_fst.prodMk (ptc_continuous_flagScaleStep F)
  have hTiter : Continuous (T^[m]) := hT.iterate m
  have hembed : Continuous (fun p : ComplexSpace m × ComplexSpace k => (p, (0 : ComplexSpace m))) :=
    continuous_id.prodMk continuous_const
  have hcomp : Continuous (fun p => (T^[m] (p, (0 : ComplexSpace m))).2) :=
    continuous_snd.comp (hTiter.comp hembed)
  have heq : (fun p : ComplexSpace m × ComplexSpace k => (T^[m] (p, (0 : ComplexSpace m))).2) =
      (fun p => flagScaleVector F p.1 p.2) := by
    funext p
    simp only [flagScaleVector]
    exact ptc_layerFlagScaleTransition_iter_snd F m p
  rwa [heq] at hcomp

private theorem ptc_continuousOn_flagScales (P : FlagPresentation E) :
    ContinuousOn (fun x : ComplexSpace (n + k) => flagScales E x)
      {x | complexOrdinaryPart x ∈ P.ordinaryDomain} := by
  have hbackOn : ContinuousOn E.background E.domain := by
    rw [continuousOn_pi]
    intro l
    exact (E.background_analytic l).continuousOn
  have hback : ContinuousOn (fun x : ComplexSpace (n + k) => E.background (complexOrdinaryPart x))
      {x | complexOrdinaryPart x ∈ P.ordinaryDomain} := by
    refine ContinuousOn.comp' (hbackOn.mono P.ordinaryDomain_chart)
      ptc_continuous_complexOrdinaryPart.continuousOn (fun x hx => hx)
  have hfree : ContinuousOn (fun x : ComplexSpace (n + k) => complexFreePart x)
      {x | complexOrdinaryPart x ∈ P.ordinaryDomain} :=
    ptc_continuous_complexFreePart.continuousOn
  have hpair : ContinuousOn (fun x : ComplexSpace (n + k) =>
      (E.background (complexOrdinaryPart x), complexFreePart x))
      {x | complexOrdinaryPart x ∈ P.ordinaryDomain} :=
    hback.prodMk hfree
  have hscale := (ptc_continuous_flagScaleVector F).comp_continuousOn' hpair
  exact hscale

private theorem ptc_continuousOn_flagShiftFrom (P : FlagPresentation E) (j : ℕ) (ν : Space m) :
    ContinuousOn (fun x : ComplexSpace (n + k) => flagShiftFrom E j ν x)
      {x | complexOrdinaryPart x ∈ P.ordinaryDomain} := by
  have hscales : ∀ l : Fin m, ContinuousOn (fun x : ComplexSpace (n + k) => flagScales E x l)
      {x | complexOrdinaryPart x ∈ P.ordinaryDomain} := by
    intro l
    exact (continuous_apply l).comp_continuousOn' (ptc_continuousOn_flagScales P)
  have hsum : ContinuousOn (fun x : ComplexSpace (n + k) =>
      ∑ l : Fin m, if j ≤ l.val then (ν l : ℂ) * flagScales E x l else 0)
      {x | complexOrdinaryPart x ∈ P.ordinaryDomain} := by
    refine continuousOn_finsetSum Finset.univ (fun l _ => ?_)
    by_cases hj : j ≤ l.val
    · have heq : (fun x => if j ≤ l.val then (ν l : ℂ) * flagScales E x l else 0) =
          (fun x => (ν l : ℂ) * flagScales E x l) := by
        funext x
        simp [hj]
      rw [heq]
      exact continuousOn_const.mul (hscales l)
    · have heq : (fun x => if j ≤ l.val then (ν l : ℂ) * flagScales E x l else 0) =
          (fun _ => 0) := by
        funext x
        simp [hj]
      rw [heq]
      exact continuousOn_const
  have hneg : ContinuousOn (fun x : ComplexSpace (n + k) =>
      -∑ l : Fin m, if j ≤ l.val then (ν l : ℂ) * flagScales E x l else 0)
      {x | complexOrdinaryPart x ∈ P.ordinaryDomain} := hsum.neg
  change ContinuousOn (fun x => Complex.exp
    (-∑ l : Fin m, if j ≤ l.val then (ν l : ℂ) * flagScales E x l else 0))
    {x | complexOrdinaryPart x ∈ P.ordinaryDomain}
  exact hneg.cexp

private theorem ptc_continuousOn_argument (P : FlagPresentation E) (t : Fin P.count) :
    ContinuousOn (fun x : ComplexSpace (n + k) => P.argument t x)
      {x | complexOrdinaryPart x ∈ P.ordinaryDomain} := by
  have hshift := ptc_continuousOn_flagShiftFrom P 0 (P.exponent t)
  have hfactor : ContinuousOn (fun x : ComplexSpace (n + k) => P.factor t (complexOrdinaryPart x))
      {x | complexOrdinaryPart x ∈ P.ordinaryDomain} := by
    refine ContinuousOn.comp' (P.factor_analytic t).continuousOn
      ptc_continuous_complexOrdinaryPart.continuousOn (fun x hx => hx)
  change ContinuousOn (fun x => flagShiftFrom E 0 (P.exponent t) x * P.factor t (complexOrdinaryPart x))
    {x | complexOrdinaryPart x ∈ P.ordinaryDomain}
  exact hshift.mul hfactor

private theorem ptc_continuousOn_pointAt (P : FlagPresentation E) (j : ℕ) :
    ContinuousOn (fun x : ComplexSpace (n + k) => P.pointAt j x)
      {x | complexOrdinaryPart x ∈ P.ordinaryDomain} := by
  have hargs : ContinuousOn (fun x : ComplexSpace (n + k) =>
      (P.pointAt j x).1) {x | complexOrdinaryPart x ∈ P.ordinaryDomain} := by
    rw [continuousOn_pi]
    intro t
    by_cases hj : P.Early j t
    · have heq : (fun x : ComplexSpace (n + k) => (P.pointAt j x).1 t) = (fun _ => 0) := by
        funext x
        simp [FlagPresentation.pointAt, hj]
      rw [heq]
      exact continuousOn_const
    · have heq : (fun x : ComplexSpace (n + k) => (P.pointAt j x).1 t) =
          (fun x => P.argument t x) := by
        funext x
        simp [FlagPresentation.pointAt, hj]
      rw [heq]
      exact ptc_continuousOn_argument P t
  have hord : ContinuousOn (fun x : ComplexSpace (n + k) => (P.pointAt j x).2)
      {x | complexOrdinaryPart x ∈ P.ordinaryDomain} := by
    have heq : (fun x : ComplexSpace (n + k) => (P.pointAt j x).2) = complexOrdinaryPart := by
      funext x
      simp only [FlagPresentation.pointAt]
    rw [heq]
    exact ptc_continuous_complexOrdinaryPart.continuousOn
  have hprod : ContinuousOn (fun x : ComplexSpace (n + k) =>
      ((P.pointAt j x).1, (P.pointAt j x).2)) {x | complexOrdinaryPart x ∈ P.ordinaryDomain} :=
    hargs.prodMk hord
  have heq : (fun x : ComplexSpace (n + k) =>
      ((P.pointAt j x).1, (P.pointAt j x).2)) = (fun x => P.pointAt j x) := by
    funext x
    exact Prod.ext rfl rfl
  rwa [heq] at hprod


end PointAtContinuity

/-- The presentation point is continuous at a point of the ordinary domain. Its proof is the continuity of the
flag shift and of the slot factors (copy of the continuity lemma for presentation points). -/
private theorem pointAt_continuousAt_small {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ) (x : ComplexSpace (n + k))
    (hx : complexOrdinaryPart x ∈ (smallBasePres g (fastChartData A) ν hν).ordinaryDomain) :
    ContinuousAt (fun y : ComplexSpace (n + k) => (smallBasePres g (fastChartData A) ν hν).pointAt j y) x := by
  have hopen : IsOpen {y : ComplexSpace (n + k) |
      complexOrdinaryPart y ∈ (smallBasePres g (fastChartData A) ν hν).ordinaryDomain} :=
    (smallBasePres g (fastChartData A) ν hν).ordinaryDomain_open.preimage ptc_continuous_complexOrdinaryPart
  exact (ptc_continuousOn_pointAt (smallBasePres g (fastChartData A) ν hν) j).continuousAt (hopen.mem_nhds hx)

/-- At a band `j` after the leading node of the other clock, the shift coordinate of the base point is zero. -/
private theorem pointAt_shift_zero_small {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ) (hlead1 : (g.leadingNode 1).val < j) (y : ComplexSpace (n + k)) :
    ((smallBasePres g (fastChartData A) ν hν).pointAt j y).1
      (fastSlotEquiv g ⟨FastSlot.shift, fastSlot_shift_valid g⟩) = 0 := by
  unfold FlagPresentation.pointAt
  simp only [if_pos (smallShift_early g ν hν j hlead1)]

/-- Taylor coefficients at a base point of two bins agree when the base point lies in both rooms, the shift coordinate
is zero, and the order of the multi-index in the shift slot is at most the cutoff of bin `p`. -/
private theorem smallValue_taylor_agree_at {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S) (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G) (aword : List (Fin a)) (ν : ℝ) (hν : 0 ≤ ν)
    (hcharge : ν ∈ smallChargeSet S) (j : Fin m) (hlead1 : g.leadingNode 1 < j)
    (hjratio : j ≤ g.ratioNode) (p : ℤ) (Y0 : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (hY0p : Y0 ∈ smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν (bandStage g.ratioNode j.val) p)
    (hY0p1 : Y0 ∈ smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν (bandStage g.ratioNode j.val) (p + 1))
    (hzero : Y0.1 (fastSlotEquiv g ⟨FastSlot.shift, fastSlot_shift_valid g⟩) = 0)
    (β : Fin (Fintype.card (FastSlotIndex g)) → ℕ)
    (hβ : β (fastSlotEquiv g ⟨FastSlot.shift, fastSlot_shift_valid g⟩) ≤ fastCutoff κ.cutoff p) :
    smallTaylorCoeff
        (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν (bandStage g.ratioNode j.val) p) Y0 β =
      smallTaylorCoeff
        (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν (bandStage g.ratioNode j.val) (p + 1)) Y0 β := by
  have hW₁ := smallPresWideRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν (bandStage g.ratioNode j.val) p
  have hW₂ := smallPresWideRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν (bandStage g.ratioNode j.val) (p + 1)
  have hA₁ : AnalyticOnNhd ℂ
      (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν (bandStage g.ratioNode j.val) p)
      (smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν (bandStage g.ratioNode j.val) p ∩
        smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν (bandStage g.ratioNode j.val) (p + 1)) :=
    (smallValue_analytic_wide G g I κ aword ν (bandStage g.ratioNode j.val) p).mono Set.inter_subset_left
  have hA₂ : AnalyticOnNhd ℂ
      (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν (bandStage g.ratioNode j.val) (p + 1))
      (smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν (bandStage g.ratioNode j.val) p ∩
        smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν (bandStage g.ratioNode j.val) (p + 1)) :=
    (smallValue_analytic_wide G g I κ aword ν (bandStage g.ratioNode j.val) (p + 1)).mono Set.inter_subset_right
  have hY0W : Y0 ∈ smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν (bandStage g.ratioNode j.val) p ∩
      smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν (bandStage g.ratioNode j.val) (p + 1) :=
    ⟨smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν (bandStage g.ratioNode j.val) p hY0p,
      smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν (bandStage g.ratioNode j.val) (p + 1) hY0p1⟩
  obtain ⟨ρ, C, hρ, hC, hpoly, hb⟩ := smallValue_diff_bound_near G g I κ aword ν hν hcharge j hlead1 hjratio p Y0
    hY0p hY0p1 hzero
  exact smallTaylorCoeff_eq_of_coord_bound (hW₁.inter hW₂) hA₁ hA₂ hY0W _ hzero (fastCutoff κ.cutoff p) hρ hC
    hpoly hb β hβ

/-- Cutoff independence of one Taylor coefficient on a none band. For a multi-index whose shift-slot order
does not exceed the cutoff of bin `p`, the coefficients of bins `p` and `p + 1` agree near `x`: the window
between the two cutoffs is a sum of terms with the factor `D^{i.1}`, `i.1 > fastCutoff ε p`, and the shift
slot is zero at the evaluation point.

Proof route. `smallActualCoeff_bound` bounds one retained coefficient independently of its cutoff index: the
tree weight on the small coefficient room carries the factor `(64 β (1 + 4/fastLower))^{-eventCount}`
(`smallWeight_room_bound`), which pays the `mixedSmallResidueBase^{eventCount + 1}` growth of the regularized
residue (`smallRegularized_norm_le`). So the window between two cutoffs `M ≤ M'` is at most
`(M' - M) · C · ‖D‖^{M+1}` with a tree-summable constant `C`; dividing by `‖D‖^{M+1}` bounds the quotient on
a polydisc, and the coefficient vanishes by `multiTaylorCoefficient_eq_zero_of_weighted` once
`β (shift slot) ≤ M`. The remaining step is the assembly: the value difference is the charge factor times the
finite sum of the clock prefactors times the window (`smallBaseValueAt`), the word jet is transferred with
`smallJetCauchy_norm_le`, and `smallTaylorCoeff_eq_multiTaylorCoefficient` converts the coefficient.
Source: `08-mixed.tex:695–702,1185–1222`. -/
private theorem smallValue_taylor_agree_near {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S) (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G) (aword : List (Fin a)) (ν : ℝ) (hν : 0 ≤ ν)
    (hcharge : ν ∈ smallChargeSet S) (j : Fin m) (hlead1 : g.leadingNode 1 < j)
    (hjratio : j ≤ g.ratioNode) (p : ℤ) (x : ComplexSpace (n + k))
    (hx₀ : (smallBasePres g (fastChartData A) ν hν).pointAt j.val x ∈
      smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν (bandStage g.ratioNode j.val) p)
    (hx₁ : (smallBasePres g (fastChartData A) ν hν).pointAt j.val x ∈
      smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν (bandStage g.ratioNode j.val) (p + 1))
    (β : Fin (smallBasePres g (fastChartData A) ν hν).count → ℕ)
    (hβ : β (fastSlotEquiv g ⟨FastSlot.shift, fastSlot_shift_valid g⟩) ≤ fastCutoff κ.cutoff p) :
    ∀ᶠ y in nhds x,
      smallTaylorCoeff (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν
          (bandStage g.ratioNode j.val) p)
        ((smallBasePres g (fastChartData A) ν hν).pointAt j.val y) β =
      smallTaylorCoeff (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν
          (bandStage g.ratioNode j.val) (p + 1))
        ((smallBasePres g (fastChartData A) ν hν).pointAt j.val y) β := by
  have hlead1' : (g.leadingNode 1).val < j.val := Fin.lt_iff_val_lt_val.mp hlead1
  have hcont := pointAt_continuousAt_small g ν hν j.val x hx₀.1
  have hr₀ := (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν (bandStage g.ratioNode j.val) p).mem_nhds hx₀
  have hr₁ := (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν (bandStage g.ratioNode j.val) (p + 1)).mem_nhds hx₁
  filter_upwards [hcont.eventually_mem hr₀, hcont.eventually_mem hr₁] with y hy₀ hy₁
  exact smallValue_taylor_agree_at g G I κ aword ν hν hcharge j hlead1 hjratio p _ hy₀ hy₁
    (pointAt_shift_zero_small g ν hν j.val hlead1' y) β hβ

/-- The mechanism cost is at most the modulus of the node scale, since its cosine factor is at most one. -/
private theorem mechanismCost_le_norm {E : FlagChartExtension D} (node : Fin m) (cos : Option (Fin m))
    (x : ComplexSpace (n + k)) : mechanismCost E node cos x ≤ ‖flagScales E x node‖ := by
  cases cos with
  | none =>
    unfold mechanismCost
    simp
  | some l =>
    have hre : (flagScales E x l).re / ‖flagScales E x l‖ ≤ 1 :=
      div_le_one_of_le₀ (Complex.re_le_norm _) (norm_nonneg _)
    unfold mechanismCost
    exact mul_le_of_le_one_right (norm_nonneg _) hre

/-- The cutoff tail of a bin is exponentially small in any real cost below `2 ^ (p + 2)`. For the cutoff
`M = fastCutoff ε p`, `(1/8)^(M+1) ≤ exp (-(ε log 8 / 4) c)`. The rooms have slot radius at most `1/16`, so
the window of the retained sum is at most `(2 ‖D‖)^(M+1) ≤ (1/8)^(M+1)`. Source: `08-mixed.tex:707–722,1185–1222`. -/
private theorem smallCutoff_tail_le_exp {ε : ℝ} (hε : 0 < ε) (p : ℤ) {c : ℝ}
    (hc : c ≤ (2 : ℝ) ^ (p + 2)) :
    (1 / 8 : ℝ) ^ (fastCutoff ε p + 1) ≤ Real.exp (-(ε * Real.log 8 / 4) * c) := by
  have hlog8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
  have hfloor : ε * (2 : ℝ) ^ p ≤ ((fastCutoff ε p + 1 : ℕ) : ℝ) := by
    unfold fastCutoff
    have := Nat.lt_floor_add_one (ε * (2 : ℝ) ^ p)
    push_cast
    linarith
  have hpow : (2 : ℝ) ^ (p + 2) = (2 : ℝ) ^ p * 4 := by
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  have hn : (1 / 8 : ℝ) ^ (fastCutoff ε p + 1) =
      Real.exp (-(((fastCutoff ε p + 1 : ℕ) : ℝ) * Real.log 8)) := by
    rw [show -(((fastCutoff ε p + 1 : ℕ) : ℝ) * Real.log 8) =
        ((fastCutoff ε p + 1 : ℕ) : ℝ) * (-Real.log 8) by ring, Real.exp_nat_mul,
      Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 8)]
    norm_num
  have ha : 0 ≤ ε * Real.log 8 / 4 := by positivity
  have hac : ε * Real.log 8 / 4 * c ≤ ((fastCutoff ε p + 1 : ℕ) : ℝ) * Real.log 8 := by
    have h1 : ε * Real.log 8 / 4 * c ≤ ε * Real.log 8 / 4 * (2 : ℝ) ^ (p + 2) :=
      mul_le_mul_of_nonneg_left hc ha
    have h2 : ε * Real.log 8 / 4 * (2 : ℝ) ^ (p + 2) = (ε * (2 : ℝ) ^ p) * Real.log 8 := by
      rw [hpow]
      ring
    have h3 : (ε * (2 : ℝ) ^ p) * Real.log 8 ≤ ((fastCutoff ε p + 1 : ℕ) : ℝ) * Real.log 8 :=
      mul_le_mul_of_nonneg_right hfloor hlog8.le
    linarith
  rw [hn]
  apply Real.exp_le_exp.mpr
  have key : -(ε * Real.log 8 / 4) * c = -(ε * Real.log 8 / 4 * c) := by ring
  rw [key]
  exact neg_le_neg hac

/-- The triangular scale system has the scale vector as a fixed point of its step. Source: `08-mixed.tex:105–127`. -/
private theorem flagScaleVector_fixed_proof (F : FlagSignature m k) (B : ComplexSpace m)
    (X : ComplexSpace k) :
    flagScaleStep F B X (flagScaleVector F B X) = flagScaleVector F B X := by
  classical
  unfold flagScaleVector
  funext i
  let T := flagScaleStep F B X
  have hcoord : ∀ μ v, ∀ hv : v < m, m - v = μ → ∀ d, μ ≤ d →
      (T^[d] 0) ⟨v, hv⟩ = (T^[d + 1] 0) ⟨v, hv⟩ := by
    intro μ
    induction μ using Nat.strong_induction_on with
    | h μ ih =>
      intro v hv hmeasure d hd
      cases d with
      | zero => omega
      | succ d' =>
        rw [Function.iterate_succ_apply' T d' 0,
          Function.iterate_succ_apply' T (d' + 1) 0]
        by_cases hfree : (⟨v, hv⟩ : Fin m) ∈ Set.range F.freeNode
        · simp [T, flagScaleStep, hfree]
        · have hsum :
            (∑ j, (F.coefficient ⟨v, hv⟩ j : ℂ) * ((T^[d'] 0) j)) =
              (∑ j, (F.coefficient ⟨v, hv⟩ j : ℂ) * ((T^[d' + 1] 0) j)) := by
            apply Finset.sum_congr rfl
            intro j hj
            by_cases hzero : F.coefficient ⟨v, hv⟩ j = 0
            · simp [hzero]
            · have hlt : v < j.val := by
                by_contra hn
                have hle : j.val ≤ v := Nat.le_of_not_gt hn
                have htri := F.triangular ⟨v, hv⟩ j (Fin.le_iff_val_le_val.mpr hle)
                exact hzero htri
              have hmeasure' : m - j.val < μ := by omega
              have hstep : m - j.val ≤ d' := by omega
              have hrec := ih (m - j.val) hmeasure' j.val j.isLt rfl d' hstep
              rw [hrec]
          simp [T, flagScaleStep, hfree, hsum]
  have hstable := hcoord (m - i.val) i.val i.isLt rfl m (by omega)
  rw [Function.iterate_succ_apply' T m 0] at hstable
  exact hstable.symm

/-- A dependent scale of the step is the exponential of its row against the scales, plus its background. -/
private theorem flagScaleStep_dependent_proof (B : ComplexSpace m) (X : ComplexSpace k)
    (Z : Fin m → ℂ) {i : Fin m} (hi : i ∉ Set.range F.freeNode) :
    flagScaleStep F B X Z i = Complex.exp (∑ j, (F.coefficient i j : ℂ) * Z j + B i) := by
  have hstep : flagScaleStep F B X Z i =
      (if h : i ∈ Set.range F.freeNode then X (Classical.choose h)
        else Complex.exp (∑ j, (F.coefficient i j : ℂ) * Z j + B i)) := by
    classical
    rfl
  rw [hstep, dif_neg hi]

/-- A dependent flag scale is the exponential of its row of the flag matrix against the scales, plus its
background. Source: `08-mixed.tex:105–127`. -/
private theorem flagScales_dependent_eq {E : FlagChartExtension D} (x : ComplexSpace (n + k))
    {i : Fin m} (hi : i ∉ Set.range F.freeNode) :
    flagScales E x i =
      Complex.exp (∑ l, (F.coefficient i l : ℂ) * flagScales E x l + E.background (complexOrdinaryPart x) i) := by
  have hfix := flagScaleVector_fixed_proof F (E.background (complexOrdinaryPart x)) (complexFreePart x)
  have key : flagScales E x i =
      flagScaleStep F (E.background (complexOrdinaryPart x)) (complexFreePart x) (flagScales E x) i :=
    (congrFun hfix i).symm
  rw [key]
  exact flagScaleStep_dependent_proof (F := F) (E.background (complexOrdinaryPart x)) (complexFreePart x)
    (flagScales E x) hi

/-- The leading flag scale of the dominant clock is the product of the leading scale of the other clock and the
ratio scale, times the exponential of the background difference. Source: `08-mixed.tex:118–127`. -/
private theorem leading_flagScales_eq_prod {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (E : FlagChartExtension D) (x : ComplexSpace (n + k)) :
    flagScales E x (g.leadingNode 0) =
      flagScales E x (g.leadingNode (otherMixedClock 0)) * flagScales E x g.ratioNode *
        Complex.exp (E.background (complexOrdinaryPart x) (g.leadingNode 0) -
          E.background (complexOrdinaryPart x) (g.leadingNode (otherMixedClock 0)) -
          E.background (complexOrdinaryPart x) g.ratioNode) := by
  have hrow : ∀ l : Fin m, (F.coefficient (g.leadingNode 0) l : ℂ) =
      (F.coefficient (g.leadingNode (otherMixedClock 0)) l : ℂ) + (F.coefficient g.ratioNode l : ℂ) := by
    intro l
    have h := congrFun g.log_row_tie l
    simp only [Pi.add_apply] at h
    exact_mod_cast h
  rw [flagScales_dependent_eq (E := E) x (g.leading_dependent 0),
    flagScales_dependent_eq (E := E) x (g.leading_dependent (otherMixedClock 0)),
    flagScales_dependent_eq (E := E) x g.ratio_dependent]
  simp only [hrow, add_mul, Finset.sum_add_distrib]
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  ring

/-- The leading cost with the cosine node of the other clock: `exp (Re of the background difference)` times
`‖Z_ratio‖` times `Re Z_lead1`. Source: `08-mixed.tex:1185–1203`. -/
private theorem mechanismCost_leading_eq {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (E : FlagChartExtension D) (x : ComplexSpace (n + k)) :
    mechanismCost E (g.leadingNode 0) (some (g.leadingNode (otherMixedClock 0))) x =
      Real.exp ((E.background (complexOrdinaryPart x) (g.leadingNode 0) -
          E.background (complexOrdinaryPart x) (g.leadingNode (otherMixedClock 0)) -
          E.background (complexOrdinaryPart x) g.ratioNode).re) *
        ‖flagScales E x g.ratioNode‖ * (flagScales E x (g.leadingNode (otherMixedClock 0))).re := by
  have hne : flagScales E x (g.leadingNode (otherMixedClock 0)) ≠ 0 := by
    rw [flagScales_dependent_eq (E := E) x (g.leading_dependent (otherMixedClock 0))]
    exact Complex.exp_ne_zero _
  have hnorm : ‖flagScales E x (g.leadingNode 0)‖ =
      ‖flagScales E x (g.leadingNode (otherMixedClock 0))‖ * ‖flagScales E x g.ratioNode‖ *
        Real.exp ((E.background (complexOrdinaryPart x) (g.leadingNode 0) -
          E.background (complexOrdinaryPart x) (g.leadingNode (otherMixedClock 0)) -
          E.background (complexOrdinaryPart x) g.ratioNode).re) := by
    rw [leading_flagScales_eq_prod g E x, norm_mul, norm_mul, Complex.norm_exp]
  have hpos : ‖flagScales E x (g.leadingNode (otherMixedClock 0))‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  unfold mechanismCost
  rw [hnorm]
  field_simp
  try ring


/-- The leading-band tail: the shift window `(2 e^{-ωR})^N` with `N ≥ ε X` is at most `exp (-ac · U P z)`,
where `z = Re Z_lead1 ≤ Kr (Kr + R)`, `P ≤ 4X` is the ratio modulus, and `U ≤ Ub` is the background factor.
The constant `ac` depends only on `ε, ω, Kr, Ub`. -/
private theorem leading_tail_le_cost {ε ω Kr Ub : ℝ} (hε : 0 < ε) (hω : 0 < ω) (hKr : 0 < Kr) (hUb : 0 < Ub) :
    ∃ ac : ℝ, 0 < ac ∧ ∀ (X P U z R : ℝ) (N : ℕ), 0 < X → 0 ≤ P → P ≤ 4 * X → 0 < U → U ≤ Ub →
      ε * X ≤ (N : ℝ) → z ≤ Kr * (Kr + R) → 2 * Real.exp (-(ω * R)) ≤ 1 / 8 →
      (2 * Real.exp (-(ω * R))) ^ N ≤ Real.exp (-(ac * (U * P * z))) := by
  have hlog8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hT0pos : 0 < max (2 * Kr ^ 2) (4 * Kr * Real.log 2 / ω) :=
    lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hA : 0 < ε * Real.log 8 / (4 * Ub * max (2 * Kr ^ 2) (4 * Kr * Real.log 2 / ω)) := by positivity
  have hB : 0 < ε * ω / (16 * Kr * Ub) := by positivity
  refine ⟨min (ε * Real.log 8 / (4 * Ub * max (2 * Kr ^ 2) (4 * Kr * Real.log 2 / ω)))
    (ε * ω / (16 * Kr * Ub)), lt_min hA hB, ?_⟩
  intro X P U z R N hX hP0 hPX hU0 hUb' hN hz hd
  have hac1 := min_le_left (ε * Real.log 8 / (4 * Ub * max (2 * Kr ^ 2) (4 * Kr * Real.log 2 / ω)))
    (ε * ω / (16 * Kr * Ub))
  have hac2 := min_le_right (ε * Real.log 8 / (4 * Ub * max (2 * Kr ^ 2) (4 * Kr * Real.log 2 / ω)))
    (ε * ω / (16 * Kr * Ub))
  generalize hac : min (ε * Real.log 8 / (4 * Ub * max (2 * Kr ^ 2) (4 * Kr * Real.log 2 / ω)))
    (ε * ω / (16 * Kr * Ub)) = ac at hac1 hac2 ⊢
  have hac0 : 0 ≤ ac := by
    rw [← hac]
    exact (lt_min hA hB).le
  have hd0 : 0 ≤ 2 * Real.exp (-(ω * R)) := by positivity
  rcases le_or_gt z 0 with hz0 | hzpos
  · -- the cost is nonpositive: the left side is at most one
    have hUPz : U * P * z ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hU0.le hP0) hz0
    have h1 : (2 * Real.exp (-(ω * R))) ^ N ≤ 1 := pow_le_one₀ hd0 (hd.trans (by norm_num))
    have h2 : 1 ≤ Real.exp (-(ac * (U * P * z))) :=
      Real.one_le_exp (by nlinarith [mul_nonpos_of_nonneg_of_nonpos hac0 hUPz])
    exact h1.trans h2
  · have hPz : 0 ≤ P := hP0
    by_cases hzA : z < max (2 * Kr ^ 2) (4 * Kr * Real.log 2 / ω)
    · -- small cost: the window is at most `(1/8)^N`
      have hUPz : U * P * z ≤ 4 * Ub * max (2 * Kr ^ 2) (4 * Kr * Real.log 2 / ω) * X := by
        have h1 : U * P ≤ Ub * (4 * X) :=
          mul_le_mul hUb' hPX hP0 hUb.le
        have h2 : U * P * z ≤ Ub * (4 * X) * z :=
          mul_le_mul_of_nonneg_right h1 hzpos.le
        have h3 : Ub * (4 * X) * z ≤ Ub * (4 * X) * max (2 * Kr ^ 2) (4 * Kr * Real.log 2 / ω) :=
          mul_le_mul_of_nonneg_left hzA.le (by positivity)
        nlinarith
      have hcost : ac * (U * P * z) ≤ ε * Real.log 8 * X := by
        have hnn : 0 ≤ U * P * z := mul_nonneg (mul_nonneg hU0.le hP0) hzpos.le
        have h1 : ac * (U * P * z) ≤
            ε * Real.log 8 / (4 * Ub * max (2 * Kr ^ 2) (4 * Kr * Real.log 2 / ω)) * (U * P * z) :=
          mul_le_mul_of_nonneg_right hac1 hnn
        have hT : 0 < 4 * Ub * max (2 * Kr ^ 2) (4 * Kr * Real.log 2 / ω) := by positivity
        have h2 : ε * Real.log 8 / (4 * Ub * max (2 * Kr ^ 2) (4 * Kr * Real.log 2 / ω)) *
            (U * P * z) ≤
            ε * Real.log 8 / (4 * Ub * max (2 * Kr ^ 2) (4 * Kr * Real.log 2 / ω)) *
              (4 * Ub * max (2 * Kr ^ 2) (4 * Kr * Real.log 2 / ω) * X) :=
          mul_le_mul_of_nonneg_left hUPz (by positivity)
        have h3 : ε * Real.log 8 / (4 * Ub * max (2 * Kr ^ 2) (4 * Kr * Real.log 2 / ω)) *
            (4 * Ub * max (2 * Kr ^ 2) (4 * Kr * Real.log 2 / ω) * X) = ε * Real.log 8 * X := by
          field_simp
        linarith
      have hpow : (2 * Real.exp (-(ω * R))) ^ N ≤ (1 / 8 : ℝ) ^ N := pow_le_pow_left₀ hd0 hd N
      have hexp8 : (1 / 8 : ℝ) ^ N = Real.exp (-((N : ℝ) * Real.log 8)) := by
        rw [show -((N : ℝ) * Real.log 8) = (N : ℝ) * (-Real.log 8) by ring, Real.exp_nat_mul]
        rw [show -Real.log 8 = Real.log (1 / 8) by
          rw [one_div, Real.log_inv]]
        rw [Real.exp_log (by norm_num)]
      have hNle : -((N : ℝ) * Real.log 8) ≤ -(ε * Real.log 8 * X) := by
        have h := mul_le_mul_of_nonneg_right hN hlog8.le
        have e : ε * Real.log 8 * X = ε * X * Real.log 8 := by ring
        linarith
      calc (2 * Real.exp (-(ω * R))) ^ N ≤ (1 / 8 : ℝ) ^ N := hpow
        _ = Real.exp (-((N : ℝ) * Real.log 8)) := hexp8
        _ ≤ Real.exp (-(ε * Real.log 8 * X)) := Real.exp_le_exp.mpr hNle
        _ ≤ Real.exp (-(ac * (U * P * z))) := Real.exp_le_exp.mpr (by linarith)
    · -- large cost: the shift decays like `exp (-ω z / (2 Kr))`
      push_neg at hzA
      have hz2 : 2 * Kr ^ 2 ≤ z := (le_max_left _ _).trans hzA
      have hz3 : 4 * Kr * Real.log 2 / ω ≤ z := (le_max_right _ _).trans hzA
      have hR : z / (2 * Kr) ≤ R := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      set b : ℝ := ω * z / (2 * Kr) with hb
      have hb2 : 2 * Real.log 2 ≤ b := by
        rw [hb, le_div_iff₀ (by positivity)]
        rw [div_le_iff₀ hω] at hz3
        nlinarith
      have hdb : Real.exp (-(ω * R)) ≤ Real.exp (-(b)) := by
        apply Real.exp_le_exp.mpr
        have : b ≤ ω * R := by
          have e : b = ω * (z / (2 * Kr)) := by rw [hb]; ring
          rw [e]
          exact mul_le_mul_of_nonneg_left hR hω.le
        linarith
      have hs : Real.exp (-(b / 2)) ≤ 1 / 2 := by
        have h1 : Real.exp (-(b / 2)) ≤ Real.exp (-Real.log 2) :=
          Real.exp_le_exp.mpr (by linarith)
        have h2 : Real.exp (-Real.log 2) = 1 / 2 := by
          rw [Real.exp_neg, Real.exp_log (by norm_num)]
          norm_num
        linarith
      have hspos : 0 < Real.exp (-(b / 2)) := Real.exp_pos _
      have hsq : Real.exp (-b) = Real.exp (-(b / 2)) * Real.exp (-(b / 2)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have h2d : 2 * Real.exp (-(ω * R)) ≤ Real.exp (-(b / 2)) := by
        have h2s : 2 * Real.exp (-(b / 2)) ≤ 1 := by linarith
        nlinarith [mul_le_mul_of_nonneg_left h2s hspos.le, hsq, hdb]
      have hpowle : (2 * Real.exp (-(ω * R))) ^ N ≤ Real.exp (-(b / 2)) ^ N :=
        pow_le_pow_left₀ hd0 h2d N
      have hsN : Real.exp (-(b / 2)) ^ N = Real.exp ((N : ℝ) * (-(b / 2))) := by
        rw [Real.exp_nat_mul]
      have hUPz2 : U * P * z ≤ Ub * (4 * X) * z := by
        have h1 : U * P ≤ Ub * (4 * X) := mul_le_mul hUb' hPX hP0 hUb.le
        exact mul_le_mul_of_nonneg_right h1 hzpos.le
      have hcost2 : ac * (U * P * z) ≤ ε * ω / (16 * Kr * Ub) * (Ub * (4 * X) * z) :=
        mul_le_mul hac2 hUPz2 (mul_nonneg (mul_nonneg hU0.le hP0) hzpos.le) (by positivity)
      have hid : ε * ω / (16 * Kr * Ub) * (Ub * (4 * X) * z) = ε * X * (b / 2) := by
        rw [hb]
        field_simp
        ring
      have hbX : ε * X * (b / 2) ≤ (N : ℝ) * (b / 2) :=
        mul_le_mul_of_nonneg_right hN (by positivity)
      have hNexp : (N : ℝ) * (-(b / 2)) ≤ -(ac * (U * P * z)) := by
        nlinarith [hbX, hcost2, hid]
      calc (2 * Real.exp (-(ω * R))) ^ N ≤ Real.exp (-(b / 2)) ^ N := hpowle
        _ = Real.exp ((N : ℝ) * (-(b / 2))) := hsN
        _ ≤ Real.exp (-(ac * (U * P * z))) := Real.exp_le_exp.mpr hNexp


/-- The background factor of the leading cost is bounded on the box of ordinary inputs, by the box bound of the
backgrounds. Source: `08-mixed.tex:105–127,1185–1203`. -/
private theorem leading_unit_le {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S) (κ : MixedSmallConstants g G)
    (x : ComplexSpace (n + k)) (hx : complexOrdinaryPart x ∈ κ.box) :
    Real.exp ((fastExtension D).background (complexOrdinaryPart x) (g.leadingNode 0) -
        (fastExtension D).background (complexOrdinaryPart x) (g.leadingNode (otherMixedClock 0)) -
        (fastExtension D).background (complexOrdinaryPart x) g.ratioNode).re ≤
      Real.exp (3 * κ.backgroundBound) := by
  have key : ∀ a b c : ℂ, ‖a‖ ≤ κ.backgroundBound → ‖b‖ ≤ κ.backgroundBound → ‖c‖ ≤ κ.backgroundBound →
      (a - b - c).re ≤ 3 * κ.backgroundBound := by
    intro a b c ha hb hc
    have h1 := Complex.re_le_norm (a - b - c)
    have h2 := norm_sub_le (a - b) c
    have h3 := norm_sub_le a b
    linarith
  apply Real.exp_le_exp.mpr
  exact key _ _ _ (κ.box_background _ hx (g.leadingNode 0))
    (κ.box_background _ hx (g.leadingNode (otherMixedClock 0))) (κ.box_background _ hx g.ratioNode)

/-- The bin modulus of the ratio node is at most `4 · 2 ^ p` on its bin. Source: `08-mixed.tex:1185–1203`. -/
private theorem binModulus_le_four_mul (E : FlagChartExtension D) (k₀ : Fin m) (x : ComplexSpace (n + k))
    (p : ℤ) (h : binModulus E k₀ x ∈ binRange p) : binModulus E k₀ x ≤ 4 * (2 : ℝ) ^ p := by
  unfold binRange at h
  have hle : binModulus E k₀ x ≤ (2 : ℝ) ^ (p + 2) := h.2
  have hpow : (2 : ℝ) ^ (p + 2) = (2 : ℝ) ^ p * 4 := by
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  rw [hpow] at hle
  linarith

/-- The first index of a positively scaled clock row is the leading node of that clock. Source: `08-mixed.tex:105–111`. -/
private theorem flagFirstIndex_scaled_row_eq {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {ω : ℝ} (hω : 0 < ω) (c : Fin 2) :
    flagFirstIndex (ω • g.clockRow c) = (g.leadingNode c).val := by
  apply le_antisymm (flagFirstIndex_scaled_row_le g hω c)
  have hne : (ω • g.clockRow c) (g.leadingNode c) ≠ 0 := by
    rw [Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero hω.ne' (g.leading_pos c).ne'
  have hex : ∃ l : ℕ, ∃ hl : l < m, (ω • g.clockRow c) ⟨l, hl⟩ ≠ 0 :=
    ⟨(g.leadingNode c).val, (g.leadingNode c).isLt, hne⟩
  unfold flagFirstIndex
  rw [dif_pos hex]
  obtain ⟨hl, hq⟩ := Nat.find_spec hex
  by_contra hlt
  push_neg at hlt
  have hzero : g.clockRow c ⟨Nat.find hex, hl⟩ = 0 :=
    g.leading_before c _ (show (⟨Nat.find hex, hl⟩ : Fin m) < g.leadingNode c from hlt)
  apply hq
  rw [Pi.smul_apply, hzero, smul_zero]

/-- On a band not after the leading node of the other clock, the shift slot of the small base presentation is not
early. Source: `08-mixed.tex:1041–1048,1130–1135`. -/
private theorem smallShift_not_early {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ) (hj : j ≤ (g.leadingNode (otherMixedClock 0)).val) :
    ¬ (smallBasePres g (fastChartData A) ν hν).Early j (fastSlotEquiv g ⟨FastSlot.shift, fastSlot_shift_valid g⟩) := by
  have hs : (fastSlotEquiv g).symm (fastSlotEquiv g ⟨FastSlot.shift, fastSlot_shift_valid g⟩) =
      ⟨FastSlot.shift, fastSlot_shift_valid g⟩ := Equiv.symm_apply_apply _ _
  unfold FlagPresentation.Early
  change ¬ flagFirstIndex (smallSlotExponent g ν
    ((fastSlotEquiv g).symm (fastSlotEquiv g ⟨FastSlot.shift, fastSlot_shift_valid g⟩)).1) < j
  rw [hs]
  change ¬ flagFirstIndex ((smallOmega S : ℝ) • g.clockRow (otherMixedClock 0)) < j
  rw [flagFirstIndex_scaled_row_eq g (smallOmega_real_pos S) (otherMixedClock 0)]
  omega

/-- The shift argument of a band at a complex input is the exponential of minus the other clock's complex value times
the omega weight. Source: `08-mixed.tex:1041–1048,1130–1135`. -/
private theorem smallShift_argument_eq {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (hν : 0 ≤ ν) (x : ComplexSpace (n + k)) :
    (smallBasePres g (fastChartData A) ν hν).argument
        (fastSlotEquiv g ⟨FastSlot.shift, fastSlot_shift_valid g⟩) x =
      Complex.exp (-((smallOmega S : ℝ) : ℂ) *
        flagComplexClock (fastExtension D) (A.clockExpression (otherMixedClock 0))
          ((fastChartData A).clock (otherMixedClock 0)) x) := by
  have hs : (fastSlotEquiv g).symm (fastSlotEquiv g ⟨FastSlot.shift, fastSlot_shift_valid g⟩) =
      ⟨FastSlot.shift, fastSlot_shift_valid g⟩ := Equiv.symm_apply_apply _ _
  have hcc : ∀ l : Fin m, clockCoefficients (A.clockExpression (otherMixedClock 0)) l =
      g.clockRow (otherMixedClock 0) l := by
    intro l
    rw [g.primary_eq]
    rfl
  unfold FlagPresentation.argument
  change flagShiftFrom (fastExtension D) 0 (smallSlotExponent g ν
      ((fastSlotEquiv g).symm (fastSlotEquiv g ⟨FastSlot.shift, fastSlot_shift_valid g⟩)).1) x *
    smallSlotFactor g (fastChartData A) ν
      ((fastSlotEquiv g).symm (fastSlotEquiv g ⟨FastSlot.shift, fastSlot_shift_valid g⟩)).1
      (complexOrdinaryPart x) = _
  rw [hs]
  change flagShiftFrom (fastExtension D) 0 ((smallOmega S : ℝ) • g.clockRow (otherMixedClock 0)) x *
    Complex.exp (-(smallOmega S : ℂ) * ((fastChartData A).clock (otherMixedClock 0)).value (complexOrdinaryPart x)) = _
  unfold flagShiftFrom flagComplexClock
  simp only [hcc, Pi.smul_apply, smul_eq_mul, Nat.zero_le, if_true, Fin.val_zero]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  have key : ∑ l : Fin m, (smallOmega S : ℂ) * (g.clockRow (otherMixedClock 0) l : ℂ) *
      flagScales (fastExtension D) x l =
      (smallOmega S : ℂ) * ∑ l : Fin m, (g.clockRow (otherMixedClock 0) l : ℂ) *
        flagScales (fastExtension D) x l := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [key]
  ring


private theorem smallPoint_analytic_lipschitz_closedBall
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (f : ComplexSpace n → Y) (U : Set (ComplexSpace n))
    {c : ComplexSpace n} {ρ : ℝ} (hρ : 0 < ρ)
    (hball : Metric.ball c (4 * ρ) ⊆ U) (hf : AnalyticOnNhd ℂ f U) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ w ∈ Metric.closedBall c (2 * ρ), ∀ w' ∈ Metric.closedBall c (2 * ρ),
        ‖f w - f w'‖ ≤ L * ‖w - w'‖ := by
  let s := Metric.closedBall c (2 * ρ)
  have hs : IsCompact s := isCompact_closedBall _ _
  have hsub : s ⊆ U := by
    intro w hw
    apply hball
    exact Metric.closedBall_subset_ball (by nlinarith [hρ]) hw
  have hloc : LocallyLipschitzOn s f := by
    intro w hw
    obtain ⟨K, t, ht, hK⟩ := (hf w (hsub hw)).contDiffAt.exists_lipschitzOnWith
    refine ⟨K, s ∩ t, ?_, hK.mono Set.inter_subset_right⟩
    exact inter_mem_nhdsWithin _ ht
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hs hloc
  refine ⟨(K : ℝ) + 1, by positivity, ?_⟩
  intro w hw w' hw'
  have hdist := (lipschitzOnWith_iff_dist_le_mul.mp hK) w hw w' hw'
  have hnorm : ‖f w - f w'‖ ≤ (K : ℝ) * ‖w - w'‖ := by
    simpa only [dist_eq_norm] using hdist
  calc
    ‖f w - f w'‖ ≤ (K : ℝ) * ‖w - w'‖ := hnorm
    _ ≤ ((K : ℝ) + 1) * ‖w - w'‖ := by
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

private theorem smallPoint_analytic_bound_closedBall
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (f : ComplexSpace n → Y) (U : Set (ComplexSpace n))
    {c : ComplexSpace n} {r : ℝ}
    (hsub : Metric.closedBall c r ⊆ U) (hf : AnalyticOnNhd ℂ f U) :
    ∃ M : ℝ, ∀ w ∈ Metric.closedBall c r, ‖f w‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall c r).exists_bound_of_continuousOn
    (fun w hw => (hf w (hsub hw)).continuousAt.continuousWithinAt)
  exact ⟨M, hM⟩

private theorem smallPoint_norm_exp_sub_one (z : ℂ) :
    ‖Complex.exp z - 1‖ ≤ 2 * ‖z‖ * Real.exp ‖z‖ := by
  by_cases hz : ‖z‖ ≤ 1
  · calc
      ‖Complex.exp z - 1‖ ≤ 2 * ‖z‖ := Complex.norm_exp_sub_one_le hz
      _ ≤ 2 * ‖z‖ * Real.exp ‖z‖ := by
        have he : 1 ≤ Real.exp ‖z‖ := Real.one_le_exp (norm_nonneg _)
        nlinarith [mul_nonneg (by positivity : 0 ≤ 2 * ‖z‖) (sub_nonneg.mpr he)]
  · have hz' : 1 < ‖z‖ := lt_of_not_ge hz
    have he : 1 ≤ Real.exp ‖z‖ := Real.one_le_exp (norm_nonneg _)
    have hez : ‖Complex.exp z‖ ≤ Real.exp ‖z‖ := by
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.mpr (Complex.re_le_norm z)
    calc
      ‖Complex.exp z - 1‖ ≤ ‖Complex.exp z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ Real.exp ‖z‖ + 1 := add_le_add hez (by norm_num)
      _ ≤ 2 * ‖z‖ * Real.exp ‖z‖ := by
        calc
          Real.exp ‖z‖ + 1 ≤ 2 * Real.exp ‖z‖ := by linarith
          _ ≤ 2 * ‖z‖ * Real.exp ‖z‖ := by
            calc
              2 * Real.exp ‖z‖ ≤ (2 * ‖z‖) * Real.exp ‖z‖ :=
                mul_le_mul_of_nonneg_right (by nlinarith [hz']) (Real.exp_nonneg _)
              _ = 2 * ‖z‖ * Real.exp ‖z‖ := by ring

private theorem smallPoint_flagFirstIndex_zero_of_lt {ν : Space m} {l : Fin m}
    (h : l.val < flagFirstIndex ν) : ν l = 0 := by
  classical
  by_contra hne
  have hex : ∃ l' : ℕ, ∃ hl' : l' < m, ν ⟨l', hl'⟩ ≠ 0 := ⟨l.val, l.isLt, hne⟩
  have hfind : flagFirstIndex ν = Nat.find hex := by
    simp only [flagFirstIndex, dif_pos hex]
  rw [hfind] at h
  exact Nat.find_min hex h ⟨l.isLt, hne⟩

private theorem smallPoint_flagFirstIndex_lt_of_pos {ν : Space m}
    (hpos : 0 < exponentOfCoordinates m ν) : flagFirstIndex ν < m := by
  have hne : ν = 0 → False := by
    intro h0
    rw [h0, exponentOfCoordinates_zero] at hpos
    exact lt_irrefl _ hpos
  have hex : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext fun l => h l.val l.isLt)
  have hfind : flagFirstIndex ν = Nat.find hex := by
    simp only [flagFirstIndex, dif_pos hex]
  rw [hfind]
  exact (Nat.find_spec hex).1

private theorem smallPoint_flagShift_norm_le {E : FlagChartExtension D} (j : ℕ)
    (μ : Space m) (x : ComplexSpace (n + k)) {s : ℝ} (hs : 0 ≤ s)
    (hreal : ∀ l : Fin m, j ≤ l.val → |(flagScales E x l).re| ≤ s) :
    ‖flagShiftFrom E j μ x‖ ≤ Real.exp ((∑ l : Fin m, |μ l|) * s) := by
  rw [flagShiftFrom, Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have hRe : (-(∑ l : Fin m, if j ≤ l.val then
      (μ l : ℂ) * flagScales E x l else 0)).re =
      ∑ l : Fin m, if j ≤ l.val then -(μ l) * (flagScales E x l).re else 0 := by
    simp only [Complex.neg_re, Complex.re_sum]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro l hl
    by_cases hjl : j ≤ l.val
    · simp [hjl, Complex.mul_re]
    · simp [hjl]
  rw [hRe]
  calc
    (∑ l : Fin m, if j ≤ l.val then -(μ l) * (flagScales E x l).re else 0) ≤
        ∑ l : Fin m, |μ l| * s := by
      apply Finset.sum_le_sum
      intro l hl
      by_cases hjl : j ≤ l.val
      · simp only [if_pos hjl]
        have hr := hreal l hjl
        calc
          -(μ l) * (flagScales E x l).re =
              -((μ l) * (flagScales E x l).re) := by ring
          _ ≤ |(μ l) * (flagScales E x l).re| := neg_le_abs _
          _ = |μ l| * |(flagScales E x l).re| := abs_mul _ _
          _ ≤ |μ l| * s := mul_le_mul_of_nonneg_left hr (abs_nonneg _)
      · simp only [if_neg hjl]
        positivity
    _ = (∑ l : Fin m, |μ l|) * s := by rw [Finset.sum_mul]

private theorem smallPoint_coefficientPoint_lipschitz
    {A : PrimitiveFlagMap (.mixed S C) D} {g : MixedUnbalancedGeometry A 0}
    {G : MixedTreeCoefficients S} (κ : MixedSmallConstants g G) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ w ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
        ∀ w' ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
          ‖fastCoefficientPoint (fastChartData A) w - fastCoefficientPoint (fastChartData A) w'‖ ≤
            L * ‖w - w'‖ := by
  let Y := fastChartData A
  have hballj : ∀ j : Fin a,
      Metric.ball (fun i => (b i : ℂ)) (4 * κ.radius) ⊆ (Y.bounded j).domain := by
    intro j w hw
    have h := κ.ball_inside hw
    simp only [MixedChartData.ordinaryDomain, Set.mem_inter_iff] at h
    exact Set.mem_iInter.mp h.2 j
  choose Lj hLj using fun j : Fin a =>
    smallPoint_analytic_lipschitz_closedBall
      (fun w => (Y.bounded j).value w) (Y.bounded j).domain
      (c := fun i => (b i : ℂ)) (ρ := κ.radius) κ.radius_pos (hballj j)
      (Y.bounded j).analytic
  let dir : Fin a → ((ℂ × ℂ) × MixedCoefficientPoint S) :=
    fun j => mixedDirection (C.layout (Pi.single j 1))
  let L : ℝ := ∑ j : Fin a, Lj j * ‖dir j‖
  have hL : 0 ≤ L := by
    dsimp [L]
    apply Finset.sum_nonneg
    intro j hj
    exact mul_nonneg (hLj j).1 (norm_nonneg _)
  refine ⟨L, hL, ?_⟩
  intro w hw w' hw'
  let v : Fin a → ℂ := fun j => (Y.bounded j).value w
  let v' : Fin a → ℂ := fun j => (Y.bounded j).value w'
  have hlayout : mixedComplexLayout C v - mixedComplexLayout C v' =
      ∑ j : Fin a, (v j - v' j) • dir j := by
    simp only [mixedComplexLayout]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [dir, v, v']
    rw [← sub_smul]
  have hcoeff : ∀ j : Fin a, ‖v j - v' j‖ ≤ Lj j * ‖w - w'‖ := by
    intro j
    exact (hLj j).2 w hw w' hw'
  change ‖(mixedComplexLayout C v).2 - (mixedComplexLayout C v').2‖ ≤ _
  calc
    ‖(mixedComplexLayout C v).2 - (mixedComplexLayout C v').2‖ =
        ‖(mixedComplexLayout C v - mixedComplexLayout C v').2‖ := by simp
    _ ≤ ‖mixedComplexLayout C v - mixedComplexLayout C v'‖ := norm_snd_le _
    _ = ‖∑ j : Fin a, (v j - v' j) • dir j‖ := by rw [hlayout]
    _ ≤ ∑ j : Fin a, ‖(v j - v' j) • dir j‖ := norm_sum_le _ _
    _ = ∑ j : Fin a, ‖v j - v' j‖ * ‖dir j‖ := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [norm_smul]
    _ ≤ ∑ j : Fin a, (Lj j * ‖w - w'‖) * ‖dir j‖ := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_right (hcoeff j) (norm_nonneg _)
    _ = L * ‖w - w'‖ := by
      change (∑ j : Fin a, (Lj j * ‖w - w'‖) * ‖dir j‖) =
        (∑ j : Fin a, Lj j * ‖dir j‖) * ‖w - w'‖
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      ring

set_option maxHeartbeats 10000000 in
private theorem smallNeighbourPoint_motion {A : PrimitiveFlagMap (.mixed S C) D} (G : MixedTreeCoefficients S)
    (g : MixedUnbalancedGeometry A 0) (κ : MixedSmallConstants g G) (ν : ℝ) (hν : 0 ≤ ν) :
    ∃ C₀ K κ₁ c₁ : ℝ, 1 ≤ C₀ ∧ 1 ≤ K ∧ 0 < κ₁ ∧ 0 ≤ c₁ ∧
      ∀ (j : ℕ) (W s ε : ℝ), 1 ≤ W → 0 ≤ s → 0 < ε → ε ≤ 1 →
        ∀ x₀ x : ComplexSpace (n + k),
          complexOrdinaryPart x₀ ∈ Metric.ball (fun i => (b i : ℂ)) κ.radius →
          (∀ l : Fin m, j ≤ l.val → ‖flagScales (fastExtension D) x₀ l‖ ≤ W) →
          (∀ l : Fin m, j ≤ l.val → |(flagScales (fastExtension D) x₀ l).re| ≤ s) →
          ‖x - x₀‖ < ε / (C₀ * W) ^ (m + 1) →
          complexOrdinaryPart x ∈ (fastChartData A).ordinaryDomain ∧
          complexOrdinaryPart x ∈ Metric.closedBall (fun i => (b i : ℂ)) (3 / 2 * κ.radius) ∧
          (‖(fastCoefficientPoint (fastChartData A) (complexOrdinaryPart x)).1 - (fastCoefficientPoint (fastChartData A) (complexOrdinaryPart x₀)).1‖ ≤ ε ∧ ‖(fastCoefficientPoint (fastChartData A) (complexOrdinaryPart x)).2.1 - (fastCoefficientPoint (fastChartData A) (complexOrdinaryPart x₀)).2.1‖ ≤ ε ∧
            ‖(fastCoefficientPoint (fastChartData A) (complexOrdinaryPart x)).2.2.1 - (fastCoefficientPoint (fastChartData A) (complexOrdinaryPart x₀)).2.2.1‖ ≤ ε ∧ ‖(fastCoefficientPoint (fastChartData A) (complexOrdinaryPart x)).2.2.2 - (fastCoefficientPoint (fastChartData A) (complexOrdinaryPart x₀)).2.2.2‖ ≤ ε) ∧
          (∀ l : Fin m, j ≤ l.val → |(flagScales (fastExtension D) x l).re| ≤ s + 1) ∧
          (∀ t, ‖(smallBasePres g (fastChartData A) ν hν).factor t (complexOrdinaryPart x)‖ ≤ K) ∧
          ∀ t, ¬ (smallBasePres g (fastChartData A) ν hν).Early j t →
            ‖(smallBasePres g (fastChartData A) ν hν).argument t x -
                (smallBasePres g (fastChartData A) ν hν).argument t x₀‖ ≤
              ε * κ₁ * Real.exp (c₁ * s) := by
  classical
  let Y := fastChartData A
  let E := fastExtension D
  let P := smallBasePres g Y ν hν
  let c : ComplexSpace n := fun i => (b i : ℂ)
  have hBallE : Metric.ball c (4 * κ.radius) ⊆ E.domain := by
    intro w hw
    have h := κ.ball_inside hw
    exact h.1.1.1
  have hBallClock : ∀ i : Fin 2,
      Metric.ball c (4 * κ.radius) ⊆ (Y.clock i).domain := by
    intro i w hw
    have h := κ.ball_inside hw
    fin_cases i
    · exact h.1.1.2
    · exact h.1.2
  choose Lb hLb using fun l : Fin m =>
    smallPoint_analytic_lipschitz_closedBall
      (fun w => E.background w l) E.domain (c := c) (ρ := κ.radius)
      κ.radius_pos hBallE (E.background_analytic l)
  choose Lc hLc using fun i : Fin 2 =>
    smallPoint_analytic_lipschitz_closedBall
      (fun w => (Y.clock i).value w) (Y.clock i).domain (c := c) (ρ := κ.radius)
      κ.radius_pos (hBallClock i) (Y.clock i).analytic
  choose Lf hLf using fun t : Fin P.count =>
    smallPoint_analytic_lipschitz_closedBall (P.factor t) Y.ordinaryDomain
      (c := c) (ρ := κ.radius) κ.radius_pos κ.ball_inside (P.factor_analytic t)
  obtain ⟨Lp, hLp0, hLp⟩ := smallPoint_coefficientPoint_lipschitz (A := A) (g := g) (G := G) κ
  have hLb0 : ∀ l : Fin m, 0 ≤ Lb l := fun l => (hLb l).1
  have hLc0 : ∀ i : Fin 2, 0 ≤ Lc i := fun i => (hLc i).1
  have hLf0 : ∀ t : Fin P.count, 0 ≤ Lf t := fun t => (hLf t).1
  let L : ℝ := 1 + (∑ l : Fin m, Lb l) + (∑ i : Fin 2, Lc i) +
    (∑ t : Fin P.count, Lf t) + Lp
  have hsumB0 : 0 ≤ ∑ l : Fin m, Lb l := Finset.sum_nonneg fun l _ => hLb0 l
  have hsumC0 : 0 ≤ ∑ i : Fin 2, Lc i := Finset.sum_nonneg fun i _ => hLc0 i
  have hsumF0 : 0 ≤ ∑ t : Fin P.count, Lf t := Finset.sum_nonneg fun t _ => hLf0 t
  have hL0 : 0 ≤ L := by dsimp [L]; linarith [hsumB0, hsumC0, hsumF0, hLp0]
  have hLone : 1 ≤ L := by dsimp [L]; linarith [hsumB0, hsumC0, hsumF0, hLp0]
  have hLbL : ∀ l : Fin m, Lb l ≤ L := by
    intro l
    have hs := Finset.single_le_sum (f := Lb) (fun q _ => hLb0 q) (Finset.mem_univ l)
    dsimp [L]
    linarith [hs, hsumC0, hsumF0, hLp0]
  have hLcL : ∀ i : Fin 2, Lc i ≤ L := by
    intro i
    have hs := Finset.single_le_sum (f := Lc) (fun q _ => hLc0 q) (Finset.mem_univ i)
    dsimp [L]
    linarith [hs, hsumB0, hsumF0, hLp0]
  have hLfL : ∀ t : Fin P.count, Lf t ≤ L := by
    intro t
    have hs := Finset.single_le_sum (f := Lf) (fun q _ => hLf0 q) (Finset.mem_univ t)
    dsimp [L]
    linarith [hs, hsumB0, hsumC0, hLp0]
  have hLpL : Lp ≤ L := by dsimp [L]; linarith [hsumB0, hsumC0, hsumF0]
  let Sc : ℝ := ∑ i : Fin m, ∑ l : Fin m, |F.coefficient i l|
  have hSc : 0 ≤ Sc := by dsimp [Sc]; positivity
  let T : ℝ := 4 * (1 + Sc)
  have hT : 1 ≤ T := by dsimp [T]; nlinarith [hSc]
  let C₀ : ℝ := 1 + L + T + 2 / κ.radius
  have hC₀ : 1 ≤ C₀ := by
    dsimp [C₀]
    have hrad : 0 < 2 / κ.radius := div_pos (by norm_num) κ.radius_pos
    linarith [hLone, hT]
  have hC₀pos : 0 < C₀ := lt_of_lt_of_le (by norm_num) hC₀
  have hC₀L : L + 1 ≤ C₀ := by
    dsimp [C₀]
    have : 0 ≤ 2 / κ.radius := div_nonneg (by norm_num) κ.radius_pos.le
    linarith [hT]
  have hC₀T : T ≤ C₀ := by
    dsimp [C₀]
    have : 0 ≤ 1 + L := by linarith [hL0]
    have : 0 ≤ 2 / κ.radius := div_nonneg (by norm_num) κ.radius_pos.le
    linarith
  have hC₀ρ : 2 / κ.radius ≤ C₀ := by
    dsimp [C₀]
    have : 0 ≤ 1 + L + T := by linarith [hL0, hT]
    linarith
  let rowNorm : Fin P.count → ℝ := fun t => ∑ l : Fin m, |P.exponent t l|
  let c₁ : ℝ := ∑ t : Fin P.count, rowNorm t
  have hc₁ : 0 ≤ c₁ := by
    dsimp [c₁, rowNorm]
    positivity
  have hrow : ∀ t : Fin P.count, rowNorm t ≤ c₁ := by
    intro t
    dsimp [c₁]
    exact Finset.single_le_sum (f := rowNorm) (fun q _ => by
      dsimp [rowNorm]
      positivity) (Finset.mem_univ t)
  have hclosed : Metric.closedBall c (2 * κ.radius) ⊆ Y.ordinaryDomain := by
    intro w hw
    apply κ.ball_inside
    exact Metric.closedBall_subset_ball (by nlinarith [κ.radius_pos]) hw
  choose Bt hBt using fun t : Fin P.count =>
    smallPoint_analytic_bound_closedBall (P.factor t) Y.ordinaryDomain hclosed (P.factor_analytic t)
  let K₀ : ℝ := 1 + ∑ t : Fin P.count, |Bt t|
  have hK : 1 ≤ K₀ := by
    dsimp [K₀]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun t _ => abs_nonneg (Bt t))
  have hKfactor : ∀ w ∈ Metric.closedBall c (2 * κ.radius), ∀ t : Fin P.count,
      ‖P.factor t w‖ ≤ K₀ := by
    intro w hw t
    have hs := Finset.single_le_sum (f := fun q : Fin P.count => |Bt q|)
      (fun q _ => abs_nonneg _) (Finset.mem_univ t)
    calc
      ‖P.factor t w‖ ≤ Bt t := hBt t w hw
      _ ≤ |Bt t| := le_abs_self _
      _ ≤ ∑ q : Fin P.count, |Bt q| := hs
      _ ≤ K₀ := by dsimp [K₀]; linarith
  let κ₁ : ℝ := 4 * (1 + c₁) * Real.exp (2 * c₁) * (K₀ + 1)
  have hκ₁ : 0 < κ₁ := by dsimp [κ₁]; positivity
  have hκ₁arg : 2 * c₁ * Real.exp c₁ * K₀ + 1 ≤ κ₁ := by
    have hexp : Real.exp c₁ ≤ Real.exp (2 * c₁) :=
      Real.exp_le_exp.mpr (by nlinarith [hc₁])
    have hfirst : 2 * c₁ * Real.exp c₁ * K₀ ≤
        2 * (1 + c₁) * Real.exp (2 * c₁) * (K₀ + 1) := by
      calc
        2 * c₁ * Real.exp c₁ * K₀ ≤
            2 * (1 + c₁) * Real.exp (2 * c₁) * K₀ := by
          gcongr <;> linarith [hc₁, hexp]
        _ ≤ 2 * (1 + c₁) * Real.exp (2 * c₁) * (K₀ + 1) := by
          gcongr <;> linarith [hK]
    have hone : 1 ≤ 2 * (1 + c₁) * Real.exp (2 * c₁) * (K₀ + 1) := by
      have h₁ : 1 ≤ 1 + c₁ := by linarith [hc₁]
      have h₂ : 1 ≤ Real.exp (2 * c₁) := Real.one_le_exp (by nlinarith [hc₁])
      have h₃ : 1 ≤ K₀ + 1 := by linarith [hK]
      have ha : 1 ≤ 2 * (1 + c₁) := by nlinarith [h₁]
      have hb : 2 * (1 + c₁) ≤ 2 * (1 + c₁) * Real.exp (2 * c₁) := by
        nlinarith [mul_nonneg (by positivity : 0 ≤ 2 * (1 + c₁))
          (sub_nonneg.mpr h₂)]
      have hc : 2 * (1 + c₁) * Real.exp (2 * c₁) ≤
          2 * (1 + c₁) * Real.exp (2 * c₁) * (K₀ + 1) := by
        nlinarith [mul_nonneg (by positivity :
          0 ≤ 2 * (1 + c₁) * Real.exp (2 * c₁)) (sub_nonneg.mpr h₃)]
      exact le_trans (le_trans ha hb) hc
    dsimp [κ₁]
    linarith
  refine ⟨C₀, K₀, κ₁, c₁, hC₀, hK, hκ₁, hc₁, ?_⟩
  intro j W s ε hW hs hε hεle x₀ x hx₀ hW0 hs0 hclose
  let w₀ := complexOrdinaryPart x₀
  let w := complexOrdinaryPart x
  let den : ℝ := (C₀ * W) ^ (m + 1)
  have hbase : 1 ≤ C₀ * W := by
    calc
      1 = 1 * 1 := by ring
      _ ≤ C₀ * W := mul_le_mul hC₀ hW (by norm_num) (by linarith [hC₀])
  have hC₀W : C₀ ≤ C₀ * W := by
    calc
      C₀ = C₀ * 1 := by ring
      _ ≤ C₀ * W := mul_le_mul_of_nonneg_left hW (le_of_lt hC₀pos)
  have hpow : 1 ≤ (C₀ * W) ^ m := one_le_pow₀ hbase
  have hdenC₀ : C₀ ≤ den := by
    dsimp [den]
    rw [pow_succ]
    calc
      C₀ ≤ C₀ * W := hC₀W
      _ = (C₀ * W) * 1 := by ring
      _ ≤ (C₀ * W) * (C₀ * W) ^ m :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (C₀ * W) ^ m * (C₀ * W) := by ring
  have hdenpos : 0 < den := by
    dsimp [den]
    exact pow_pos (lt_of_lt_of_le (by norm_num) hbase) _
  have hrad : ε / den ≤ ε / C₀ :=
    div_le_div_of_nonneg_left hε.le hC₀pos hdenC₀
  have hdistx : ‖x - x₀‖ < ε / C₀ := lt_of_lt_of_le hclose hrad
  have hordnorm : ‖w - w₀‖ ≤ ‖x - x₀‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro q
    simpa [w, w₀, complexOrdinaryPart] using
      (norm_le_pi_norm (x - x₀) (Fin.castAdd k q))
  have hordsmall : ‖w - w₀‖ < ε / C₀ := lt_of_le_of_lt hordnorm hdistx
  have hInv : 1 / C₀ ≤ κ.radius / 2 := by
    rw [div_le_div_iff₀ hC₀pos (by norm_num)]
    have hmul : 2 ≤ C₀ * κ.radius := (div_le_iff₀ κ.radius_pos).mp hC₀ρ
    nlinarith [hmul]
  have hεC₀ : ε / C₀ ≤ κ.radius / 2 := by
    calc
      ε / C₀ ≤ 1 / C₀ := div_le_div_of_nonneg_right hεle hC₀pos.le
      _ ≤ κ.radius / 2 := hInv
  have hx₀center : dist c w₀ < κ.radius := by
    rw [dist_comm]
    exact Metric.mem_ball.mp hx₀
  have hx₀center' : dist w₀ c < κ.radius := by
    rw [dist_comm]
    exact hx₀center
  have hwdist : dist w₀ w < ε / C₀ := by
    rw [dist_comm, dist_eq_norm]
    exact hordsmall
  have hwdist' : dist w w₀ < ε / C₀ := by rw [dist_comm]; exact hwdist
  have hx₀ball2 : w₀ ∈ Metric.closedBall c (2 * κ.radius) := by
    apply Metric.ball_subset_closedBall
    exact Metric.ball_subset_ball (by nlinarith [κ.radius_pos]) hx₀
  have hball15 : w ∈ Metric.ball c (3 / 2 * κ.radius) := by
    apply Metric.mem_ball.mpr
    calc
      dist w c ≤ dist w w₀ + dist w₀ c := dist_triangle _ _ _
      _ < ε / C₀ + κ.radius := add_lt_add hwdist' hx₀center'
      _ ≤ 3 / 2 * κ.radius := by nlinarith [hεC₀]
  have hwclosed2 : w ∈ Metric.closedBall c (2 * κ.radius) := by
    apply Metric.ball_subset_closedBall
    exact Metric.ball_subset_ball (by nlinarith [κ.radius_pos]) hball15
  have hw4 : w ∈ Metric.ball c (4 * κ.radius) :=
    Metric.ball_subset_ball (by nlinarith [κ.radius_pos]) hball15
  have hwDomain : w ∈ Y.ordinaryDomain := κ.ball_inside hw4
  have hpoint :
      ‖fastCoefficientPoint Y w - fastCoefficientPoint Y w₀‖ ≤ ε := by
    have hLpC₀ : Lp ≤ C₀ := le_trans hLpL (by linarith [hC₀L])
    have hfrac : Lp / C₀ ≤ 1 := (div_le_one₀ hC₀pos).2 hLpC₀
    calc
      ‖fastCoefficientPoint Y w - fastCoefficientPoint Y w₀‖ ≤ Lp * ‖w - w₀‖ :=
        hLp w hwclosed2 w₀ hx₀ball2
      _ ≤ Lp * (ε / C₀) := mul_le_mul_of_nonneg_left (le_of_lt hordsmall) hLp0
      _ = ε * (Lp / C₀) := by ring
      _ ≤ ε := by
        calc ε * (Lp / C₀) ≤ ε * 1 := mul_le_mul_of_nonneg_left hfrac hε.le
          _ = ε := by ring
  have hFst : ‖(fastCoefficientPoint Y w).1 - (fastCoefficientPoint Y w₀).1‖ ≤ ε := by
    let p := fastCoefficientPoint Y w
    let p₀ := fastCoefficientPoint Y w₀
    have hproj : ‖p.1 - p₀.1‖ ≤ ‖p - p₀‖ := by
      calc
        ‖p.1 - p₀.1‖ = ‖(p - p₀).1‖ := by simp
        _ ≤ ‖p - p₀‖ := norm_fst_le _
    exact hproj.trans (by simpa [p, p₀] using hpoint)
  have hSnd1 : ‖(fastCoefficientPoint Y w).2.1 - (fastCoefficientPoint Y w₀).2.1‖ ≤ ε := by
    let p := fastCoefficientPoint Y w
    let p₀ := fastCoefficientPoint Y w₀
    have hproj : ‖p.2.1 - p₀.2.1‖ ≤ ‖p - p₀‖ := by
      calc
        ‖p.2.1 - p₀.2.1‖ = ‖(p - p₀).2.1‖ := by simp
        _ ≤ ‖(p - p₀).2‖ := norm_fst_le _
        _ ≤ ‖p - p₀‖ := norm_snd_le _
    exact hproj.trans (by simpa [p, p₀] using hpoint)
  have hState :
      ‖(fastCoefficientPoint Y w).2.2.1 - (fastCoefficientPoint Y w₀).2.2.1‖ ≤ ε := by
    let p := fastCoefficientPoint Y w
    let p₀ := fastCoefficientPoint Y w₀
    have hproj : ‖p.2.2.1 - p₀.2.2.1‖ ≤ ‖p - p₀‖ := by
      calc
        ‖p.2.2.1 - p₀.2.2.1‖ = ‖(p - p₀).2.2.1‖ := by simp
        _ ≤ ‖(p - p₀).2.2‖ := norm_fst_le _
        _ ≤ ‖(p - p₀).2‖ := norm_snd_le _
        _ ≤ ‖p - p₀‖ := norm_snd_le _
    exact hproj.trans (by simpa [p, p₀] using hpoint)
  have hParameter :
      ‖(fastCoefficientPoint Y w).2.2.2 - (fastCoefficientPoint Y w₀).2.2.2‖ ≤ ε := by
    let p := fastCoefficientPoint Y w
    let p₀ := fastCoefficientPoint Y w₀
    have hproj : ‖p.2.2.2 - p₀.2.2.2‖ ≤ ‖p - p₀‖ := by
      calc
        ‖p.2.2.2 - p₀.2.2.2‖ = ‖(p - p₀).2.2.2‖ := by simp
        _ ≤ ‖(p - p₀).2.2‖ := norm_snd_le _
        _ ≤ ‖(p - p₀).2‖ := norm_snd_le _
        _ ≤ ‖p - p₀‖ := norm_snd_le _
    exact hproj.trans (by simpa [p, p₀] using hpoint)
  have hScaleMove : ∀ l : Fin m, j ≤ l.val →
      ‖flagScales E x l - flagScales E x₀ l‖ ≤ ε := by
    intro l hjl
    let jf : Fin m := ⟨j, by omega⟩
    have hZ : ∀ q : Fin m, jf ≤ q → ‖flagScales E x₀ q‖ ≤ W := by
      intro q hjq
      have hval : j ≤ q.val := by exact Fin.le_def.mp hjq
      simpa [flagScales, E] using hW0 q hval
    have hB : ∀ q : Fin m, ‖E.background w q - E.background w₀ q‖ ≤
        (L + 1) * ‖x - x₀‖ := by
      intro q
      calc
        ‖E.background w q - E.background w₀ q‖ ≤ Lb q * ‖w - w₀‖ :=
          (hLb q).2 w hwclosed2 w₀ hx₀ball2
        _ ≤ L * ‖x - x₀‖ := by
          exact mul_le_mul (hLbL q) hordnorm (norm_nonneg _) hL0
        _ ≤ (L + 1) * ‖x - x₀‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have hX : ∀ q : Fin k, jf ≤ F.freeNode q →
        ‖complexFreePart x q - complexFreePart x₀ q‖ ≤ (L + 1) * ‖x - x₀‖ := by
      intro q _
      have hcoord : ‖complexFreePart x q - complexFreePart x₀ q‖ ≤ ‖x - x₀‖ := by
        simpa [complexFreePart] using (norm_le_pi_norm (x - x₀) (Fin.natAdd n q))
      have hOne : 1 ≤ L + 1 := by linarith [hL0]
      calc
        ‖complexFreePart x q - complexFreePart x₀ q‖ ≤ ‖x - x₀‖ := hcoord
        _ ≤ (L + 1) * ‖x - x₀‖ :=
          calc
            ‖x - x₀‖ = 1 * ‖x - x₀‖ := by ring
            _ ≤ (L + 1) * ‖x - x₀‖ :=
              mul_le_mul_of_nonneg_right hOne (norm_nonneg _)
    have hdelta : 0 ≤ (L + 1) * ‖x - x₀‖ := by positivity
    have hWnonneg : 0 ≤ W := by linarith [hW]
    have hTW : T * W ≤ C₀ * W := mul_le_mul_of_nonneg_right hC₀T hWnonneg
    have hpowTW : (T * W) ^ m ≤ (C₀ * W) ^ m :=
      pow_le_pow_left₀ (by positivity) hTW m
    have hbudget0 : (L + 1) * (T * W) ^ m ≤ den := by
      dsimp [den]
      rw [pow_succ]
      have hLplusC0 : L + 1 ≤ C₀ := hC₀L
      calc
        (L + 1) * (T * W) ^ m ≤ C₀ * (C₀ * W) ^ m :=
          mul_le_mul hLplusC0 hpowTW (pow_nonneg (by positivity) m) (by positivity)
        _ ≤ (C₀ * W) * (C₀ * W) ^ m :=
          mul_le_mul_of_nonneg_right hC₀W (by positivity)
        _ = (C₀ * W) ^ m * (C₀ * W) := by ring
    have hfrac : ((L + 1) * (T * W) ^ m) / den ≤ 1 :=
      (div_le_one₀ hdenpos).2 hbudget0
    have hscaleBudget : (L + 1) * ‖x - x₀‖ * (T * W) ^ m ≤ ε := by
      calc
        (L + 1) * ‖x - x₀‖ * (T * W) ^ m ≤
            ((L + 1) * (ε / den)) * (T * W) ^ m := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (le_of_lt hclose) (by linarith [hL0]))
                (pow_nonneg (by positivity) _)
        _ = ε * (((L + 1) * (T * W) ^ m) / den) := by ring
        _ ≤ ε := by
          calc
            ε * (((L + 1) * (T * W) ^ m) / den) ≤ ε * 1 :=
              mul_le_mul_of_nonneg_left hfrac hε.le
            _ = ε := by ring
    have hsmall : (L + 1) * ‖x - x₀‖ * (T * W) ^ m ≤ 1 :=
      hscaleBudget.trans hεle
    have hpert := flagScaleVector_perturb F jf hW hdelta hZ hB hX (by
      simpa [T, Sc] using hsmall)
    have hpertl := hpert l (Fin.le_def.mpr hjl)
    have hscale : ‖flagScales E x l - flagScales E x₀ l‖ ≤
        (L + 1) * ‖x - x₀‖ * (T * W) ^ m := by
      simpa [flagScales, E] using hpertl
    exact hscale.trans hscaleBudget
  have hScaleReal : ∀ l : Fin m, j ≤ l.val →
      |(flagScales E x l).re| ≤ s + 1 := by
    intro l hjl
    have hmove := hScaleMove l hjl
    calc
      |(flagScales E x l).re| =
          |((flagScales E x l - flagScales E x₀ l).re) + (flagScales E x₀ l).re| := by
            congr 1
            rw [Complex.sub_re]
            ring
      _ ≤ |(flagScales E x l - flagScales E x₀ l).re| +
            |(flagScales E x₀ l).re| := abs_add_le _ _
      _ ≤ ‖flagScales E x l - flagScales E x₀ l‖ + s :=
        add_le_add (Complex.abs_re_le_norm _) (hs0 l hjl)
      _ ≤ ε + s := add_le_add hmove (le_refl s)
      _ ≤ s + 1 := by linarith [hεle]
  have hFactorMove : ∀ t : Fin P.count,
      ‖P.factor t w - P.factor t w₀‖ ≤ ε := by
    intro t
    have hLfC₀ : Lf t ≤ C₀ := le_trans (hLfL t) (by linarith [hC₀L])
    have hfrac : Lf t / C₀ ≤ 1 := (div_le_one₀ hC₀pos).2 hLfC₀
    calc
      ‖P.factor t w - P.factor t w₀‖ ≤ Lf t * ‖w - w₀‖ :=
        (hLf t).2 w hwclosed2 w₀ hx₀ball2
      _ ≤ Lf t * (ε / C₀) := mul_le_mul_of_nonneg_left (le_of_lt hordsmall) (hLf0 t)
      _ = ε * (Lf t / C₀) := by ring
      _ ≤ ε := by
        calc ε * (Lf t / C₀) ≤ ε * 1 := mul_le_mul_of_nonneg_left hfrac hε.le
          _ = ε := by ring
  have hFactorBound : ∀ t : Fin P.count, ‖P.factor t w‖ ≤ K₀ :=
    fun t => hKfactor w hwclosed2 t
  refine ⟨hwDomain, Metric.ball_subset_closedBall hball15, ⟨hFst, hSnd1, hState, hParameter⟩,
    hScaleReal, hFactorBound, ?_⟩
  intro t hnotEarly
  change ¬ flagFirstIndex (P.exponent t) < j at hnotEarly
  have hfirst : j ≤ flagFirstIndex (P.exponent t) := Nat.le_of_not_gt hnotEarly
  have hfirstlt : flagFirstIndex (P.exponent t) < m :=
    smallPoint_flagFirstIndex_lt_of_pos (P.exponent_positive t)
  have hzero : ∀ l : Fin m, l.val < j → P.exponent t l = 0 := by
    intro l hl
    exact smallPoint_flagFirstIndex_zero_of_lt (lt_of_lt_of_le hl hfirst)
  have hshiftEq : ∀ y : ComplexSpace (n + k),
      flagShiftFrom E 0 (P.exponent t) y = flagShiftFrom E j (P.exponent t) y := by
    intro y
    unfold flagShiftFrom
    apply congrArg Complex.exp
    apply congrArg Neg.neg
    apply Finset.sum_congr rfl
    intro l hl
    by_cases hjl : j ≤ l.val
    · simp [hjl]
    · have hz := hzero l (Nat.lt_of_not_ge hjl)
      simp [hjl, hz]
  let Δ : ℂ := ∑ l : Fin m, if j ≤ l.val then
    (P.exponent t l : ℂ) * (flagScales E x l - flagScales E x₀ l) else 0
  have hΔ : ‖Δ‖ ≤ c₁ * ε := by
    have hsum : ‖Δ‖ ≤ (∑ l : Fin m, |P.exponent t l|) * ε := by
      dsimp [Δ]
      calc
        ‖∑ l : Fin m, if j ≤ l.val then
            (P.exponent t l : ℂ) * (flagScales E x l - flagScales E x₀ l) else 0‖ ≤
            ∑ l : Fin m, ‖if j ≤ l.val then
              (P.exponent t l : ℂ) * (flagScales E x l - flagScales E x₀ l) else 0‖ :=
                norm_sum_le _ _
        _ ≤ ∑ l : Fin m, |P.exponent t l| * ε := by
          apply Finset.sum_le_sum
          intro l hl
          by_cases hjl : j ≤ l.val
          · simp only [if_pos hjl]
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hScaleMove l hjl) (abs_nonneg _)
          · simp only [if_neg hjl]
            simp only [norm_zero]
            exact mul_nonneg (abs_nonneg _) hε.le
        _ = (∑ l : Fin m, |P.exponent t l|) * ε := by rw [Finset.sum_mul]
    calc
      ‖Δ‖ ≤ (∑ l : Fin m, |P.exponent t l|) * ε := hsum
      _ ≤ c₁ * ε := mul_le_mul_of_nonneg_right (hrow t) hε.le
  let V : ComplexSpace (n + k) → ℂ := fun y =>
    ∑ l : Fin m, if j ≤ l.val then
      (P.exponent t l : ℂ) * flagScales E y l else 0
  have hV : V x = V x₀ + Δ := by
    dsimp [V, Δ]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l hl
    by_cases hjl : j ≤ l.val
    · simp only [if_pos hjl]
      ring
    · simp only [if_neg hjl]
      ring
  have hshiftExp : flagShiftFrom E j (P.exponent t) x =
      flagShiftFrom E j (P.exponent t) x₀ * Complex.exp (-Δ) := by
    change Complex.exp (-V x) = Complex.exp (-V x₀) * Complex.exp (-Δ)
    rw [hV, show -(V x₀ + Δ) = -V x₀ + -Δ by ring, Complex.exp_add]
  have hshiftDiffEq :
      ‖flagShiftFrom E j (P.exponent t) x - flagShiftFrom E j (P.exponent t) x₀‖ =
        ‖flagShiftFrom E j (P.exponent t) x₀‖ * ‖Complex.exp (-Δ) - 1‖ := by
    have hdiff : flagShiftFrom E j (P.exponent t) x - flagShiftFrom E j (P.exponent t) x₀ =
        flagShiftFrom E j (P.exponent t) x₀ * (Complex.exp (-Δ) - 1) := by
      rw [hshiftExp]
      ring
    rw [hdiff, norm_mul]
  have hshift0 : ‖flagShiftFrom E j (P.exponent t) x₀‖ ≤ Real.exp (c₁ * s) := by
    calc
      ‖flagShiftFrom E j (P.exponent t) x₀‖ ≤
          Real.exp ((∑ l : Fin m, |P.exponent t l|) * s) :=
        smallPoint_flagShift_norm_le (E := E) j (P.exponent t) x₀ hs
          (fun l hl => hs0 l (by omega))
      _ ≤ Real.exp (c₁ * s) := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (hrow t) hs)
  have hExpΔ : ‖Complex.exp (-Δ) - 1‖ ≤ 2 * c₁ * ε * Real.exp c₁ := by
    have hglob := smallPoint_norm_exp_sub_one (-Δ)
    have hεc₁ : c₁ * ε ≤ c₁ := by nlinarith [hc₁, hεle]
    calc
      ‖Complex.exp (-Δ) - 1‖ ≤ 2 * ‖Δ‖ * Real.exp ‖Δ‖ := by
        simpa only [norm_neg] using hglob
      _ ≤ 2 * (c₁ * ε) * Real.exp (c₁ * ε) := by
        have hfirst : 2 * ‖Δ‖ * Real.exp ‖Δ‖ ≤
            2 * (c₁ * ε) * Real.exp ‖Δ‖ := by gcongr
        have hsecond : 2 * (c₁ * ε) * Real.exp ‖Δ‖ ≤
            2 * (c₁ * ε) * Real.exp (c₁ * ε) := by
          exact mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr hΔ) (by positivity)
        exact le_trans hfirst hsecond
      _ ≤ 2 * c₁ * ε * Real.exp c₁ := by
        have hexp := Real.exp_le_exp.mpr hεc₁
        calc
          2 * (c₁ * ε) * Real.exp (c₁ * ε) ≤
              2 * (c₁ * ε) * Real.exp c₁ :=
                mul_le_mul_of_nonneg_left hexp (by positivity)
          _ = 2 * c₁ * ε * Real.exp c₁ := by ring
  have hshiftDiff :
      ‖flagShiftFrom E j (P.exponent t) x - flagShiftFrom E j (P.exponent t) x₀‖ ≤
        ε * (2 * c₁ * Real.exp c₁) * Real.exp (c₁ * s) := by
    rw [hshiftDiffEq]
    calc
      ‖flagShiftFrom E j (P.exponent t) x₀‖ * ‖Complex.exp (-Δ) - 1‖ ≤
          Real.exp (c₁ * s) * (2 * c₁ * ε * Real.exp c₁) :=
        mul_le_mul hshift0 hExpΔ (norm_nonneg _) (by positivity)
      _ = ε * (2 * c₁ * Real.exp c₁) * Real.exp (c₁ * s) := by ring
  have hargIdentity : P.argument t x - P.argument t x₀ =
      (flagShiftFrom E j (P.exponent t) x - flagShiftFrom E j (P.exponent t) x₀) *
        P.factor t w + flagShiftFrom E j (P.exponent t) x₀ * (P.factor t w - P.factor t w₀) := by
    change flagShiftFrom E 0 (P.exponent t) x * P.factor t w -
      flagShiftFrom E 0 (P.exponent t) x₀ * P.factor t w₀ = _
    rw [hshiftEq x, hshiftEq x₀]
    ring
  have hargbound : ‖P.argument t x - P.argument t x₀‖ ≤
      ε * (2 * c₁ * Real.exp c₁) * Real.exp (c₁ * s) * K₀ +
        Real.exp (c₁ * s) * ε := by
    rw [hargIdentity]
    calc
      ‖(flagShiftFrom E j (P.exponent t) x - flagShiftFrom E j (P.exponent t) x₀) *
          P.factor t w + flagShiftFrom E j (P.exponent t) x₀ *
            (P.factor t w - P.factor t w₀)‖ ≤
          ‖(flagShiftFrom E j (P.exponent t) x - flagShiftFrom E j (P.exponent t) x₀) *
            P.factor t w‖ +
          ‖flagShiftFrom E j (P.exponent t) x₀ * (P.factor t w - P.factor t w₀)‖ :=
            norm_add_le _ _
      _ = ‖flagShiftFrom E j (P.exponent t) x - flagShiftFrom E j (P.exponent t) x₀‖ *
            ‖P.factor t w‖ + ‖flagShiftFrom E j (P.exponent t) x₀‖ *
              ‖P.factor t w - P.factor t w₀‖ := by simp [norm_mul]
      _ ≤ ε * (2 * c₁ * Real.exp c₁) * Real.exp (c₁ * s) * K₀ +
            Real.exp (c₁ * s) * ε := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul (by
                simpa [mul_assoc, mul_left_comm, mul_comm] using hshiftDiff)
              (hFactorBound t) (norm_nonneg _) (by positivity)
          · exact mul_le_mul hshift0 (hFactorMove t) (norm_nonneg _) (by positivity)
  calc
    ‖P.argument t x - P.argument t x₀‖ ≤
        ε * (2 * c₁ * Real.exp c₁) * Real.exp (c₁ * s) * K₀ +
          Real.exp (c₁ * s) * ε := hargbound
    _ = ε * Real.exp (c₁ * s) * (2 * c₁ * Real.exp c₁ * K₀ + 1) := by ring
    _ ≤ ε * Real.exp (c₁ * s) * κ₁ := by
      exact mul_le_mul_of_nonneg_left hκ₁arg
        (mul_nonneg hε.le (Real.exp_nonneg _))
    _ = ε * κ₁ * Real.exp (c₁ * s) := by ring


/-- The leading band of the dominant clock `0`: the node is the leading node of `0`, the cosine node that of the other
clock, and the band is not after either the other leading node or the ratio node. -/
private theorem smallNB_source_leading {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    {j : Fin m} {node other : Fin m} (hsource : g.sourceMechanism j.val = some (node, some other)) :
    node = g.leadingNode 0 ∧ other = g.leadingNode (otherMixedClock 0) ∧
      j.val ≤ (g.leadingNode (otherMixedClock 0)).val ∧ j.val ≤ g.ratioNode.val := by
  unfold MixedUnbalancedGeometry.sourceMechanism at hsource
  split_ifs at hsource with h1 h2
  · simp only [Option.some.injEq, Prod.mk.injEq] at hsource
    obtain ⟨hn, ho⟩ := hsource
    refine ⟨hn.symm, ho.symm, ?_, ?_⟩
    · exact le_trans h1.2 (min_le_left _ _)
    · exact le_trans h1.2 (min_le_right _ _)
  · simp at hsource

/-- The ratio band: the node is the ratio node and the band lies after it and up to the last band with bins. -/
private theorem smallNB_source_ratio {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    {j : Fin m} {node : Fin m} (hsource : g.sourceMechanism j.val = some (node, none)) :
    node = g.ratioNode ∧ g.ratioNode.val < j.val ∧ j.val ≤ g.retirementNode.val := by
  unfold MixedUnbalancedGeometry.sourceMechanism at hsource
  split_ifs at hsource with h1 h2
  · simp at hsource
  · simp only [Option.some.injEq, Prod.mk.injEq] at hsource
    exact ⟨hsource.1.symm, h2.1, h2.2⟩

/-- The pole-preserving loss of the retained components is polynomial in the inverse margin. -/
private theorem smallNB_prefactor_poly (S : MixedSpec) (ν : ℝ) :
    ∃ (Kq : ℝ) (Nq : ℕ), 0 ≤ Kq ∧ ∀ δ' : ℝ, 0 < δ' → δ' ≤ 1 →
      max 1 (mixedRetainedComponentPrefactor S ν δ' / mixedSmallComponentPrefactor S ν) ≤ Kq * δ'⁻¹ ^ Nq := by
  set cnt := pairProductLowCount S.fastLower (2 * ν + 1) with hcnt
  set cl := mixedSmallClusterBound S ν with hcl
  set cc : ℝ := max 1 (4 / (2 * ν + 1)) with hcc
  set Lq : ℝ := ∑ q ∈ Finset.range (cl + 1), (1 + |mixedPolynomialLoss q|) with hLq
  set Mi : ℝ := max 1 (mixedSmallInnerPrefactor S ν) with hMi
  set K₁ : ℝ := Mi * (cc ^ cnt * (cnt.factorial : ℝ)) * 4 ^ cl * Lq with hK₁
  have hLq0 : 0 ≤ Lq := Finset.sum_nonneg fun q _ => by positivity
  have hcc1 : 1 ≤ cc := le_max_left _ _
  have hMi1 : 1 ≤ Mi := le_max_left _ _
  have hK₁0 : 0 ≤ K₁ := by positivity
  refine ⟨1 + K₁ * |(mixedSmallComponentPrefactor S ν)⁻¹|, cnt + cl, by positivity, ?_⟩
  intro δ' hδ' hδ'1
  set B : ℝ := δ'⁻¹ with hB
  have hB1 : 1 ≤ B := (one_le_inv₀ hδ').mpr hδ'1
  have hmax1 : max 1 B = B := max_eq_right hB1
  have hweak : max 1 (mixedRetainedWeakPrefactor S ν δ') ≤ cc ^ cnt * (cnt.factorial : ℝ) * B ^ cnt := by
    have hw : mixedRetainedWeakPrefactor S ν δ' =
        (max 1 (max B (4 / (2 * ν + 1)))) ^ cnt * (cnt.factorial : ℝ) := by
      unfold mixedRetainedWeakPrefactor pairProductPrefactor
      rw [hmax1]
    have hm : max 1 (max B (4 / (2 * ν + 1))) ≤ cc * B := by
      refine max_le (by nlinarith) (max_le (by nlinarith) ?_)
      calc 4 / (2 * ν + 1) ≤ cc := le_max_right _ _
        _ ≤ cc * B := le_mul_of_one_le_right (by linarith) hB1
    have hfac : (1 : ℝ) ≤ cnt.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hrhs : 1 ≤ cc ^ cnt * (cnt.factorial : ℝ) * B ^ cnt := by
      have h1 : 1 ≤ cc ^ cnt := one_le_pow₀ hcc1
      have h2 : 1 ≤ B ^ cnt := one_le_pow₀ hB1
      nlinarith [mul_le_mul h1 hfac zero_le_one (by positivity)]
    refine max_le hrhs ?_
    rw [hw]
    calc (max 1 (max B (4 / (2 * ν + 1)))) ^ cnt * (cnt.factorial : ℝ) ≤ (cc * B) ^ cnt * (cnt.factorial : ℝ) := by
          gcongr
      _ = cc ^ cnt * (cnt.factorial : ℝ) * B ^ cnt := by rw [mul_pow]; ring
  have h4 : (max 4 B) ^ cl ≤ 4 ^ cl * B ^ cl := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (max_le (by nlinarith) (by nlinarith)) _
  have hP : mixedRetainedComponentPrefactor S ν δ' ≤ K₁ * B ^ (cnt + cl) := by
    unfold mixedRetainedComponentPrefactor
    rw [← hcl, ← hLq, ← hMi, ← hB]
    calc Mi * max 1 (mixedRetainedWeakPrefactor S ν δ') * (max 4 B) ^ cl * Lq ≤
          Mi * (cc ^ cnt * (cnt.factorial : ℝ) * B ^ cnt) * (4 ^ cl * B ^ cl) * Lq := by gcongr
      _ = K₁ * B ^ (cnt + cl) := by rw [hK₁, pow_add]; ring
  have hP0 : 0 ≤ mixedRetainedComponentPrefactor S ν δ' := by
    unfold mixedRetainedComponentPrefactor
    have : 0 ≤ Lq := hLq0
    positivity
  have hBN : 1 ≤ B ^ (cnt + cl) := one_le_pow₀ hB1
  refine max_le ?_ ?_
  · nlinarith [mul_nonneg hK₁0 (abs_nonneg (mixedSmallComponentPrefactor S ν)⁻¹)]
  · calc mixedRetainedComponentPrefactor S ν δ' / mixedSmallComponentPrefactor S ν =
          mixedRetainedComponentPrefactor S ν δ' * (mixedSmallComponentPrefactor S ν)⁻¹ := div_eq_mul_inv _ _
      _ ≤ mixedRetainedComponentPrefactor S ν δ' * |(mixedSmallComponentPrefactor S ν)⁻¹| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hP0
      _ ≤ (K₁ * B ^ (cnt + cl)) * |(mixedSmallComponentPrefactor S ν)⁻¹| :=
          mul_le_mul_of_nonneg_right hP (abs_nonneg _)
      _ ≤ (1 + K₁ * |(mixedSmallComponentPrefactor S ν)⁻¹|) * B ^ (cnt + cl) := by
          nlinarith [abs_nonneg (mixedSmallComponentPrefactor S ν)⁻¹]

/-- Neighbouring cutoffs at a point of the joint wide room of stage `false` at bin `p + 1` whose ratio is separated
by `δu` and whose inverse ratio is at least `η`: the omitted charges of the retained sums.
Source: `08-mixed.tex:525–565,707–722`. -/
private theorem smallNB_value_cutoff_bound {A : PrimitiveFlagMap (.mixed S C) D} {G : MixedTreeCoefficients S}
    (I : MixedSmallInputs G) (g : MixedUnbalancedGeometry A 0) (κ : MixedSmallConstants g G) (ν : ℝ) (hν : 0 ≤ ν)
    (hcharge : ν ∈ smallChargeSet S) (p : ℤ)
    (z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) (pt : MixedCoefficientPoint S)
    (hz : (z, pt) ∈ smallJointWideRoom G g (fastChartData A) κ.cutoff κ.slot ν false (p + 1))
    {δu η : ℝ} (hδu : 0 < δu) (hη : 0 < η) (hηle : η ≤ ‖smallInverseRatio g (fastExtension D) z‖)
    (hsep : (smallPoleLattices S ν).Separated ((fastPoleRatio g (fastExtension D)).value z) δu)
    (hD : 2 * ‖fastSlotAt g z.1 .shift trivial‖ ≤ 1) :
    ‖smallBaseValueAt g (fastExtension D) κ.cutoff κ.gevrey ν false p z pt -
        smallBaseValueAt g (fastExtension D) κ.cutoff κ.gevrey ν false (p + 1) z pt‖ ≤
      ‖smallChargeFactor g ν z.1‖ * ((mixedSmallClusterBound S ν : ℝ) *
        ((∑ l ∈ Finset.range (mixedSmallClusterBound S ν), ‖smallClockPrefactor g ν l z.1‖) *
          (max 1 (mixedRetainedComponentPrefactor S ν (δu * η / (mixedRateDenominator S : ℝ)) /
            mixedSmallComponentPrefactor S ν) *
          (2 * ‖fastSlotAt g z.1 .shift trivial‖) ^ (fastCutoff κ.cutoff p + 1) *
            ∑' i : MixedSmallActualIndex S, mixedSmallActualMajorant G ν i))) := by
  have hD0 : (0 : ℝ) < (mixedRateDenominator S : ℝ) := by exact_mod_cast I.costs.denominator_positive
  obtain ⟨_hord, hpt, _hslots, hnum, hden, hstage, _hunit⟩ := hz
  obtain ⟨hinv, hR, hre, hbud, _⟩ := hstage rfl
  have hh : smallInverseRatio g (fastExtension D) z ≠ 0 := by
    unfold smallInverseRatio
    exact div_ne_zero (mul_ne_zero hinv hden) hnum
  have hsector : ∀ m : ℕ, m ≤ fastCutoff κ.cutoff (p + 1) →
      MixedRetainedSector S (mixedSmallSlopeIndex S ν m) (smallInverseRatio g (fastExtension D) z) :=
    fun m hm => ⟨hh, hR.le, by linarith [hre],
      smallValue_slope_product_bound I ν (fastCutoff κ.cutoff (p + 1)) m _ hm hbud⟩
  refine smallBaseValueAt_false_diff_le G I g κ.cutoff κ.gevrey ν hν κ.cutoff_pos.le p z pt hcharge
    (delta := δu * η / (mixedRateDenominator S : ℝ)) (div_pos (mul_pos hδu hη) hD0)
    hsector ?_ hpt hD le_rfl (fun l hl => Finset.single_le_sum (f := fun l => ‖smallClockPrefactor g ν l z.1‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr hl))
  intro T m _ hcl
  have hpole : (smallPoleLattices S ν).Separated (smallInverseRatio g (fastExtension D) z)⁻¹ δu := by
    rw [smallInverseRatio_eq_inv_value, inv_inv]
    exact hsep
  have hmarg := smallValue_admissible_low_margin_charge I hν T m hcl (smallInverseRatio g (fastExtension D) z) hh
    δu hδu hpole
  exact margin_mono_of_le (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hηle hδu.le) hD0.le) hmarg

/-- The joint wide room of stage `false` shrinks with the bin. -/
private theorem smallNB_joint_mono {A : PrimitiveFlagMap (.mixed S C) D} (G : MixedTreeCoefficients S)
    (g : MixedUnbalancedGeometry A 0) (κ : MixedSmallConstants g G) (ν : ℝ) (p : ℤ) :
    smallJointWideRoom G g (fastChartData A) κ.cutoff κ.slot ν false (p + 1) ⊆
      smallJointWideRoom G g (fastChartData A) κ.cutoff κ.slot ν false p := by
  intro q hq
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hq
  refine ⟨h1, h2, h3, h4, h5, fun hs => ?_, h7⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := h6 hs
  refine ⟨a1, a2, a3, lt_of_le_of_lt ?_ a4, a5⟩
  have hN : (fastCutoff κ.cutoff p : ℝ) ≤ fastCutoff κ.cutoff (p + 1) := by
    exact_mod_cast fastCutoff_mono_of_le κ.cutoff_pos.le (by omega)
  have := norm_nonneg (smallInverseRatio g (fastExtension D) q.1)
  nlinarith

set_option maxHeartbeats 3200000 in
/-- At a separated band point of bin size before the bin transition, where the inverse slot and the damping argument
are late, the Taylor coefficients in the early small arguments of the stage-false values of the bins `p` and `p + 1`
along a word differ by `M₀ δ^{-N₀} 2^{p N₀} (3 ‖D‖)^{N_p + 1}`: Cauchy estimates in the extracted slots and the word
shifts on the polydisc of radius `c₂ δ 2^{-p}` (`smallNeighbour_polydisc_room`) of the omitted charges.
Source: `08-mixed.tex:525–570,646–675,707–722,1130–1135`. -/
private theorem smallNB_cutoff_smallTaylorCoeff {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S) (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G) (word : List (Fin a)) (ν : ℝ) (hν : 0 ≤ ν) (hcharge : ν ∈ smallChargeSet S)
    (early : Fin (Fintype.card (FastSlotIndex g)) → Prop) [DecidablePred early]
    (hinv : ¬ early (fastPoleRatio g (fastExtension D)).inverseSlot)
    (hshE : ¬ early (fastSlotEquiv g ⟨.shift, trivial⟩)) :
    ∀ β : Fin (Fintype.card (FastSlotIndex g)) → ℕ, (∀ t, β t ≠ 0 → early t) →
    ∃ (M₀ : ℝ) (N₀ : ℕ), 0 ≤ M₀ ∧ ∀ (p : ℤ) (δ : ℝ), 1 ≤ (2 : ℝ) ^ p → 0 < δ → δ ≤ 1 →
      ∀ y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n,
      y.2 ∈ (fastChartData A).ordinaryDomain →
      y.2 ∈ Metric.ball (fun i => (b i : ℂ)) (2 * κ.radius) →
      (∀ t, ‖y.1 t‖ ≤ 5 / 4 * κ.slot) →
      y.1 (fastPoleRatio g (fastExtension D)).inverseSlot ≠ 0 →
      7 / (36 * ((g.leadingCoeff 0 / g.leadingCoeff 1) * Real.exp (3 * κ.backgroundBound))) * (2 : ℝ) ^ (-p) / 2 ≤
        ‖smallInverseRatio g (fastExtension D) y‖ →
      ‖smallInverseRatio g (fastExtension D) y‖ ≤
        2 * (6 / ((g.leadingCoeff 0 / g.leadingCoeff 1) * Real.exp (-3 * κ.backgroundBound))) * (2 : ℝ) ^ (-p) →
      ‖smallInverseRatio g (fastExtension D) y‖ ≤ 9 / 8 * smallPoleInverseRadius S ν →
      -‖smallInverseRatio g (fastExtension D) y‖ / 3 ≤ (smallInverseRatio g (fastExtension D) y).re →
      (smallPoleLattices S ν).Separated ((fastPoleRatio g (fastExtension D)).value y) δ →
      ‖smallTaylorCoeff (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν false p) y β -
          smallTaylorCoeff (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν false (p + 1)) y β‖ ≤
        M₀ * δ⁻¹ ^ N₀ * ((2 : ℝ) ^ p) ^ N₀ *
          (3 * ‖fastSlotAt g y.1 .shift trivial‖) ^ (fastCutoff κ.cutoff p + 1) := by
  classical
  let X := (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n
  let Vclock := (ℂ × ℂ) × MixedCoefficientPoint S
  obtain ⟨c₂, Kp, hc₂, hKp, hroom⟩ := smallNeighbour_polydisc_room g G I κ ν
  obtain ⟨Kq, Nq, hKq, hpoly⟩ := smallNB_prefactor_poly S ν
  obtain ⟨K₀, hK₀, hCauchy⟩ := fastTaylorFalse_jointCauchy C word
  set S0 : ℝ := ∑' i : MixedSmallActualIndex S, mixedSmallActualMajorant G ν i with hS0
  have hS00 : 0 ≤ S0 := tsum_nonneg (fun i => I.actual.majorant_nonnegative ν i)
  set Ncl : ℝ := (mixedSmallClusterBound S ν : ℝ) with hNcl
  have hNcl0 : 0 ≤ Ncl := Nat.cast_nonneg _
  set qd : ℝ := (mixedRateDenominator S : ℝ) with hqd
  have hqd1 : 1 ≤ qd := by
    have := I.costs.denominator_positive
    rw [hqd]; exact_mod_cast this
  set R := g.leadingCoeff 0 / g.leadingCoeff 1 with hR
  have hRpos : 0 < R := div_pos (g.leading_pos 0) (g.leading_pos 1)
  set cLc : ℝ := 7 / (36 * (R * Real.exp (3 * κ.backgroundBound))) with hcLc
  have hcLc0 : 0 < cLc := by positivity
  intro β hβ
  set qorder := word.length + ∑ t, β t with hqorder
  refine ⟨K₀ * (Kp * (Ncl * (Kq * (8 * qd / cLc) ^ Nq * S0))) * c₂⁻¹ ^ qorder, Nq + qorder, by positivity, ?_⟩
  intro p δ hp1 hδ hδ1 y hord hyb hyslot hyinv hhlo hhhi hhρ hhre hsep
  set r := c₂ * δ * (2 : ℝ) ^ (-p) with hr_def
  have hT := (zpow_pos (by norm_num : (0 : ℝ) < 2) (-p))
  have hr : 0 < r := by positivity
  set s := fastCutoff κ.cutoff p + 1 with hs
  set hy₀ := smallInverseRatio g (fastExtension D) y with hhy₀
  have hhy0 : 0 < ‖hy₀‖ := lt_of_lt_of_le (by positivity) hhlo
  -- the prefactor loss at the shifted points
  set δ' : ℝ := δ / 2 * (‖hy₀‖ / 2) / qd with hδ'
  have hδ'0 : 0 < δ' := by positivity
  have hρ1 : smallPoleInverseRadius S ν ≤ 1 := by
    unfold smallPoleInverseRadius mixedRetainedRadius
    have hc := (show 0 ≤ mixedNegativeSlopeConstant S by unfold mixedNegativeSlopeConstant; positivity)
    have hσ : (0 : ℝ) ≤ (mixedSmallSlopeShift S ν : ℝ) := Nat.cast_nonneg _
    rw [div_le_one (by positivity)]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hδ'1 : δ' ≤ 1 := by
    rw [hδ', div_le_one (by positivity)]
    have : ‖hy₀‖ ≤ 9 / 8 := hhρ.trans (by linarith)
    nlinarith
  have hPf : max 1 (mixedRetainedComponentPrefactor S ν δ' / mixedSmallComponentPrefactor S ν) ≤
      Kq * (8 * qd / cLc) ^ Nq * δ⁻¹ ^ Nq * ((2 : ℝ) ^ p) ^ Nq := by
    refine (hpoly δ' hδ'0 hδ'1).trans ?_
    have hinvle : δ'⁻¹ ≤ 8 * qd / cLc * δ⁻¹ * (2 : ℝ) ^ p := by
      rw [hδ', inv_div, div_le_iff₀ (by positivity)]
      have hp0 : (0 : ℝ) < 2 ^ p := by positivity
      have h2p : (2 : ℝ) ^ (-p) * 2 ^ p = 1 := by rw [zpow_neg, inv_mul_cancel₀ hp0.ne']
      have hk : cLc / 2 ≤ ‖hy₀‖ * 2 ^ p := by
        have h1 := mul_le_mul_of_nonneg_right hhlo hp0.le
        have e : cLc * (2 : ℝ) ^ (-p) / 2 * 2 ^ p = cLc / 2 := by
          rw [show cLc * (2 : ℝ) ^ (-p) / 2 * 2 ^ p = cLc / 2 * ((2 : ℝ) ^ (-p) * 2 ^ p) by ring, h2p, mul_one]
        linarith
      have e2 : 8 * qd / cLc * δ⁻¹ * (2 : ℝ) ^ p * (δ / 2 * (‖hy₀‖ / 2)) = 2 * qd / cLc * (‖hy₀‖ * 2 ^ p) := by
        field_simp; ring
      rw [e2]
      calc qd = 2 * qd / cLc * (cLc / 2) := by field_simp
        _ ≤ 2 * qd / cLc * (‖hy₀‖ * 2 ^ p) := by gcongr
    calc Kq * δ'⁻¹ ^ Nq ≤ Kq * (8 * qd / cLc * δ⁻¹ * (2 : ℝ) ^ p) ^ Nq := by gcongr
      _ = Kq * (8 * qd / cLc) ^ Nq * δ⁻¹ ^ Nq * ((2 : ℝ) ^ p) ^ Nq := by rw [mul_pow, mul_pow]; ring
  let freeze : X → X := fun x => ((fun t => if early t then x.1 t else y.1 t), x.2)
  have hfreeze_y : freeze y = y := by
    apply Prod.ext
    · funext t
      simp [freeze]
    · rfl
  have hfreezeAna : ∀ x : X, AnalyticAt ℂ freeze x := by
    intro x
    have hslot : AnalyticAt ℂ (fun x' : X => fun t => if early t then x'.1 t else y.1 t) x := by
      apply analyticAt_pi_iff.mpr
      intro t
      by_cases ht : early t
      · simp only [ht, ite_true]
        exact ((ContinuousLinearMap.proj t).comp
          (ContinuousLinearMap.fst ℂ (Fin (Fintype.card (FastSlotIndex g)) → ℂ) (ComplexSpace n))).analyticAt x
      · simp only [ht, ite_false]
        exact analyticAt_const
    exact hslot.prod analyticAt_snd
  let Ψ : X × Vclock → X × Vclock := fun q => (freeze q.1, q.2)
  have hΨ : ∀ q : X × Vclock, AnalyticAt ℂ Ψ q := by
    intro q
    have hp1' : AnalyticAt ℂ (fun r : X × Vclock => r.1) q := analyticAt_fst
    have hp2' : AnalyticAt ℂ (fun r : X × Vclock => r.2) q := analyticAt_snd
    exact ((hfreezeAna q.1).comp hp1').prod hp2'
  let fF : X × Vclock → ℂ := fun q =>
    smallValueShift g (fastChartData A) κ.cutoff κ.gevrey ν false p (freeze q.1) q.2
  let fT : X × Vclock → ℂ := fun q =>
    smallValueShift g (fastChartData A) κ.cutoff κ.gevrey ν false (p + 1) (freeze q.1) q.2
  let f : X × Vclock → ℂ := fun q => fF q - fT q
  let V : Set (X × Vclock) := {q | AnalyticAt ℂ fF q ∧ AnalyticAt ℂ fT q}
  have hVopen : IsOpen V := (isOpen_analyticAt ℂ fF).inter (isOpen_analyticAt ℂ fT)
  have hf : AnalyticOnNhd ℂ f V := fun q hq => hq.1.sub hq.2
  set Bnd : ℝ := Kp * (Ncl * (Kq * (8 * qd / cLc) ^ Nq * δ⁻¹ ^ Nq * ((2 : ℝ) ^ p) ^ Nq *
    (3 * ‖fastSlotAt g y.1 .shift trivial‖) ^ s * S0)) with hBnd
  have hboxBound : ∀ x : X, x.2 = y.2 → (∀ t, ‖x.1 t - y.1 t‖ ≤ r) →
      ∀ v : Vclock, ‖v‖ < r → (x, v) ∈ V ∧ ‖f (x, v)‖ ≤ Bnd := by
    intro x hxOrd hxSlots v hv
    obtain ⟨hmem, hsep', hh', hD3, hD1, hKpz⟩ := hroom p δ hp1 hδ hδ1 y hord hyb hyslot hyinv hhlo hhhi hhρ hhre hsep
      early hinv hshE x hxOrd hxSlots v hv
    have hfr : freeze x = ((fun t => if early t then x.1 t else y.1 t), y.2) := Prod.ext rfl hxOrd
    have hordx : (freeze x).2 ∈ (fastChartData A).ordinaryDomain := by rw [hfr]; exact hord
    have hmem1 : ((smallSlotShift g ν v.1 (freeze x).1, (freeze x).2),
        fastCoefficientPoint (fastChartData A) (freeze x).2 + v.2) ∈
        smallJointWideRoom G g (fastChartData A) κ.cutoff κ.slot ν false (p + 1) := by rw [hfr]; exact hmem
    have hanaF : AnalyticAt ℂ fF (x, v) := by
      have h1 := smallNeighbour_valueShift_analyticAt g G I κ ν false p (freeze x, v) hordx
        (smallNB_joint_mono G g κ ν p hmem1)
      exact AnalyticAt.comp (f := Ψ) h1 (hΨ (x, v))
    have hanaT : AnalyticAt ℂ fT (x, v) := by
      have h1 := smallNeighbour_valueShift_analyticAt g G I κ ν false (p + 1) (freeze x, v) hordx hmem1
      exact AnalyticAt.comp (f := Ψ) h1 (hΨ (x, v))
    refine ⟨⟨hanaF, hanaT⟩, ?_⟩
    have hfx : f (x, v) = smallBaseValueAt g (fastExtension D) κ.cutoff κ.gevrey ν false p
          ((smallSlotShift g ν v.1 (fun t => if early t then x.1 t else y.1 t)), y.2)
          (fastCoefficientPoint (fastChartData A) y.2 + v.2) -
        smallBaseValueAt g (fastExtension D) κ.cutoff κ.gevrey ν false (p + 1)
          ((smallSlotShift g ν v.1 (fun t => if early t then x.1 t else y.1 t)), y.2)
          (fastCoefficientPoint (fastChartData A) y.2 + v.2) := by
      show smallValueShift g (fastChartData A) κ.cutoff κ.gevrey ν false p (freeze x) v -
        smallValueShift g (fastChartData A) κ.cutoff κ.gevrey ν false (p + 1) (freeze x) v = _
      rw [hfr]
      rfl
    rw [hfx]
    have hval := smallNB_value_cutoff_bound I g κ ν hν hcharge p _ _ hmem (δu := δ / 2) (η := ‖hy₀‖ / 2)
      (by positivity) (by positivity) hh' hsep' hD1
    refine hval.trans ?_
    set z' := smallSlotShift g ν v.1 (fun t => if early t then x.1 t else y.1 t) with hz'
    set Pf := max 1 (mixedRetainedComponentPrefactor S ν (δ / 2 * (‖hy₀‖ / 2) / qd) /
      mixedSmallComponentPrefactor S ν) with hPfdef
    have hPf0 : 0 ≤ Pf := le_trans zero_le_one (le_max_left _ _)
    have hDpow : (2 * ‖fastSlotAt g z' .shift trivial‖) ^ s ≤ (3 * ‖fastSlotAt g y.1 .shift trivial‖) ^ s :=
      pow_le_pow_left₀ (by positivity) hD3 s
    have hSum0 : 0 ≤ ∑ l ∈ Finset.range (mixedSmallClusterBound S ν), ‖smallClockPrefactor g ν l z'‖ :=
      Finset.sum_nonneg fun l _ => norm_nonneg _
    calc ‖smallChargeFactor g ν z'‖ * (Ncl *
          ((∑ l ∈ Finset.range (mixedSmallClusterBound S ν), ‖smallClockPrefactor g ν l z'‖) *
            (Pf * (2 * ‖fastSlotAt g z' .shift trivial‖) ^ s * S0))) =
          (‖smallChargeFactor g ν z'‖ *
            ∑ l ∈ Finset.range (mixedSmallClusterBound S ν), ‖smallClockPrefactor g ν l z'‖) *
            (Ncl * (Pf * (2 * ‖fastSlotAt g z' .shift trivial‖) ^ s * S0)) := by ring
      _ ≤ Kp * (Ncl * ((Kq * (8 * qd / cLc) ^ Nq * δ⁻¹ ^ Nq * ((2 : ℝ) ^ p) ^ Nq) *
            (3 * ‖fastSlotAt g y.1 .shift trivial‖) ^ s * S0)) := by
          gcongr
      _ = Bnd := by rw [hBnd]
  have hcoef := hCauchy (Fintype.card (FastSlotIndex g)) n f V hVopen hf y r Bnd hr hboxBound β
  have hcenterV : (y, (0 : Vclock)) ∈ V :=
    (hboxBound y rfl (fun t => by simpa using hr.le) 0 (by simpa using hr)).1
  let Vr : ℤ → Set (X × Vclock) := fun q =>
    {z | AnalyticAt ℂ (fun z : X × Vclock => smallValueShift g (fastChartData A) κ.cutoff κ.gevrey ν false q z.1 z.2) z}
  have hVr : ∀ q, IsOpen (Vr q) := fun q => isOpen_analyticAt ℂ _
  have hcenter1 : ((smallSlotShift g ν (0 : Vclock).1 y.1, y.2), fastCoefficientPoint (fastChartData A) y.2 +
      (0 : Vclock).2) ∈ smallJointWideRoom G g (fastChartData A) κ.cutoff κ.slot ν false (p + 1) := by
    obtain ⟨hmem, -⟩ := hroom p δ hp1 hδ hδ1 y hord hyb hyslot hyinv hhlo hhhi hhρ hhre hsep early hinv hshE y rfl
      (fun t => by rw [sub_self, norm_zero]; exact hr.le) 0 (by rw [norm_zero]; exact hr)
    have hfy : (fun t => if early t then y.1 t else y.1 t) = y.1 := by funext t; simp
    rwa [hfy] at hmem
  have hcenterR : ∀ q : ℤ, q = p ∨ q = p + 1 → (y, (0 : Vclock)) ∈ Vr q := by
    intro q hq
    rcases hq with rfl | rfl
    · exact smallNeighbour_valueShift_analyticAt g G I κ ν false q (y, 0) hord (smallNB_joint_mono G g κ ν q hcenter1)
    · exact smallNeighbour_valueShift_analyticAt g G I κ ν false (p + 1) (y, 0) hord hcenter1
  have hparam : ∀ q : ℤ, q = p ∨ q = p + 1 →
      AnalyticAt ℂ (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν false q) y := by
    intro q hq
    have hp := analyticOnNhd_mixedOutputJet_param C word (hVr q) (fun z hz => hz)
    have hmap : AnalyticAt ℂ (fun x : X => (x, (0 : Vclock))) y := analyticAt_id.prod analyticAt_const
    exact (hp (y, 0) (hcenterR q hq)).comp (f := fun x : X => (x, (0 : Vclock))) hmap
  have hValueF := hparam p (Or.inl rfl)
  have hValueT := hparam (p + 1) (Or.inr rfl)
  have hValueFf : AnalyticAt ℂ (fun x => smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν false p
      (freeze x)) y := by
    have := hValueF
    rw [← hfreeze_y] at this
    exact this.comp (hfreezeAna y)
  have hValueTf : AnalyticAt ℂ (fun x => smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν false (p + 1)
      (freeze x)) y := by
    have := hValueT
    rw [← hfreeze_y] at this
    exact this.comp (hfreezeAna y)
  have hjet_eq : (fun x : X => mixedOutputJet C (fun v => f (x, v)) word 0) =ᶠ[nhds y]
      (fun x => smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν false p (freeze x) -
        smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν false (p + 1) (freeze x)) := by
    have hnb : ∀ᶠ x in nhds y, (x, (0 : Vclock)) ∈ V := by
      have hc : Continuous (fun x : X => (x, (0 : Vclock))) := continuous_id.prodMk continuous_const
      exact hc.continuousAt.preimage_mem_nhds (hVopen.mem_nhds hcenterV)
    filter_upwards [hnb] with x hx
    let Ux : Set Vclock := {v | (x, v) ∈ V}
    have hUx : IsOpen Ux := hVopen.preimage (continuous_const.prodMk continuous_id)
    have hFx : AnalyticOnNhd ℂ (fun v => fF (x, v)) Ux := fun v hv =>
      hv.1.comp (analyticAt_const.prod analyticAt_id)
    have hTx : AnalyticOnNhd ℂ (fun v => fT (x, v)) Ux := fun v hv =>
      hv.2.comp (analyticAt_const.prod analyticAt_id)
    exact smallNeighbour_mixedOutputJet_sub_on (C := C) hUx (fun v => fF (x, v)) (fun v => fT (x, v)) hFx hTx word 0 hx
  rw [smallNeighbour_smallTaylorCoeff_congr hjet_eq β, smallNeighbour_smallTaylorCoeff_sub hValueFf hValueTf β]
    at hcoef
  have hfrF := @fastTaylorFalse_coeff_freeze (Fintype.card (FastSlotIndex g)) n early _
    (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν false p) y β hβ hValueF
  have hfrT := @fastTaylorFalse_coeff_freeze (Fintype.card (FastSlotIndex g)) n early _
    (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν false (p + 1)) y β hβ hValueT
  change smallTaylorCoeff (fun x => smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν false p
    (freeze x)) y β = _ at hfrF
  change smallTaylorCoeff (fun x => smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν false (p + 1)
    (freeze x)) y β = _ at hfrT
  rw [hfrF, hfrT] at hcoef
  refine hcoef.trans (le_of_eq ?_)
  have h2p : (2 : ℝ) ^ (-p) = ((2 : ℝ) ^ p)⁻¹ := zpow_neg _ _
  have hrq : (r ^ qorder)⁻¹ = c₂⁻¹ ^ qorder * δ⁻¹ ^ qorder * ((2 : ℝ) ^ p) ^ qorder := by
    rw [hr_def, h2p, ← inv_pow, mul_inv, mul_inv, inv_inv, ← mul_pow, ← mul_pow]
  rw [div_eq_mul_inv, hrq, hBnd, pow_add, pow_add]
  ring

set_option maxHeartbeats 3200000 in
/-- Before the bin transition, at a band up to the leading node of the other clock and the ratio node, the extractions
of the bins `p` and `p + 1` differ, on the ball of radius `c δ / (W^{m+1} 2^p)` about a separated box point of the room
of bin `p`, by at most `K δ^{-N₁} W^{N₁} 2^{p N₁} (6 ‖D‖)^{N_p + 1}`, `D` the damping argument at the centre; the
difference is holomorphic there. Source: `08-mixed.tex:525–570,646–675,707–722`. -/
private theorem smallNB_lead_ball {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (G : MixedTreeCoefficients S) (I : MixedSmallInputs G) (κ : MixedSmallConstants g G)
    (aword : List (Fin a)) (ν : ℝ) (hν : 0 ≤ ν) (hcharge : ν ∈ smallChargeSet S) (j : Fin m) (α : Space j.val)
    (hjlead : j.val ≤ (g.leadingNode (otherMixedClock 0)).val) (hjret : j.val ≤ g.retirementNode.val) :
    ∃ (K c : ℝ) (N₁ : ℕ), 0 ≤ K ∧ 0 < c ∧
      ∀ (p : ℤ) (W δ : ℝ) (x : ComplexSpace (n + k)),
        1 ≤ (2 : ℝ) ^ p → 1 ≤ W → 0 < δ → δ ≤ 1 →
        poleRatioSector (smallPoleInverseRadius S ν) ((fastPoleRatio g (fastExtension D)).value
          ((smallBasePres g (fastChartData A) ν hν).pointAt j.val x)) →
        (smallPoleLattices S ν).Separated ((fastPoleRatio g (fastExtension D)).value
          ((smallBasePres g (fastChartData A) ν hν).pointAt j.val x)) δ →
        complexOrdinaryPart x ∈ κ.box →
        (smallBasePres g (fastChartData A) ν hν).pointAt j.val x ∈
          smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν false p →
        binModulus (fastExtension D) g.ratioNode x ∈ binRange p →
        (∀ t, ‖(smallBasePres g (fastChartData A) ν hν).shifted j.val t x‖ ≤ W) →
        (∀ l : Fin m, j.val ≤ l.val → ‖flagScales (fastExtension D) x l‖ ≤ W) →
        AnalyticOnNhd ℂ (fun y : ComplexSpace (n + k) =>
            ((smallBasePres g (fastChartData A) ν hν).withRoomValue
              (smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν false p)
              (smallPresWideRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν false p)
              (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν false p)
              (smallValue_analytic_wide G g I κ aword ν false p)).extract j.val (LT.lt.le j.isLt) α y -
            ((smallBasePres g (fastChartData A) ν hν).withRoomValue
              (smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν false (p + 1))
              (smallPresWideRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν false (p + 1))
              (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν false (p + 1))
              (smallValue_analytic_wide G g I κ aword ν false (p + 1))).extract j.val (LT.lt.le j.isLt) α y)
          (Metric.ball x (c * δ / (W ^ (m + 1) * 2 ^ p))) ∧
        ∀ y ∈ Metric.ball x (c * δ / (W ^ (m + 1) * 2 ^ p)),
          ‖((smallBasePres g (fastChartData A) ν hν).withRoomValue
              (smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν false p)
              (smallPresWideRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν false p)
              (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν false p)
              (smallValue_analytic_wide G g I κ aword ν false p)).extract j.val (LT.lt.le j.isLt) α y -
            ((smallBasePres g (fastChartData A) ν hν).withRoomValue
              (smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν false (p + 1))
              (smallPresWideRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν false (p + 1))
              (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν false (p + 1))
              (smallValue_analytic_wide G g I κ aword ν false (p + 1))).extract j.val (LT.lt.le j.isLt) α y‖ ≤
            K * δ⁻¹ ^ N₁ * W ^ N₁ * ((2 : ℝ) ^ p) ^ N₁ *
              (6 * ‖fastSlotAt g ((smallBasePres g (fastChartData A) ν hν).pointAt j.val x).1
                .shift trivial‖) ^ (fastCutoff κ.cutoff p + 1) := by
  classical
  set B := smallBasePres g (fastChartData A) ν hν with hB
  obtain ⟨c₀, K₆, hc₀, hK₆, hpts⟩ := smallNeighbour_point_facts g κ ν hν
  obtain ⟨c₁, hc₁, hshb⟩ := smallNeighbour_shift_ball g κ
  obtain ⟨c₂, Kp, hc₂, hKp, hroom⟩ := smallNeighbour_polydisc_room g G I κ ν
  let early := B.Early j.val
  let decEarly : DecidablePred early := fun t => Classical.propDecidable (early t)
  letI : DecidablePred early := decEarly
  have hinvLate : ¬ early (fastPoleRatio g (fastExtension D)).inverseSlot :=
    smallNeighbour_inverse_late g ν hν j.val hjret
  have hshiftLate : ¬ early (fastSlotEquiv g ⟨.shift, trivial⟩) := smallShift_not_early g ν hν j.val hjlead
  have hcoefAll := @smallNB_cutoff_smallTaylorCoeff m n k F b D S a K C A g G I κ aword ν hν hcharge early decEarly
    hinvLate hshiftLate
  have hfin := B.matches_finite j.val (LT.lt.le j.isLt) α
  set T := hfin.toFinset with hTdef
  have hTβ : ∀ β ∈ T, ∀ t, β t ≠ 0 → early t := by
    intro β hβT t ht
    have hm : B.Matches j.val (LT.lt.le j.isLt) α β := (Set.Finite.mem_toFinset hfin).mp hβT
    by_contra hE
    exact ht (hm.1 t hE)
  have key := fun β (hβT : β ∈ T) => hcoefAll β (hTβ β hβT)
  choose M₀f N₀f hM₀f hbdf using key
  set K₆' : ℝ := max 1 K₆ with hK₆'
  have hK₆'1 : 1 ≤ K₆' := le_max_left _ _
  set N₁ : ℕ := ∑ β ∈ T.attach, (N₀f β.1 β.2 + ∑ t, β.1 t) with hN₁
  set Kc : ℝ := ∑ β ∈ T.attach, M₀f β.1 β.2 * 2 ^ N₀f β.1 β.2 * K₆' ^ (∑ t, β.1 t) with hKc
  have hKc0 : 0 ≤ Kc := Finset.sum_nonneg fun β _ => by have := hM₀f β.1 β.2; positivity
  set c : ℝ := min c₀ c₁ with hc
  have hc0 : 0 < c := lt_min hc₀ hc₁
  refine ⟨Kc, c, N₁, hKc0, hc0, ?_⟩
  intro p W δ x hp1 hW hδ hδ1 hsec hsep hbox hroomX hbin hshift hscale
  have hWpos : 0 < W := zero_lt_one.trans_le hW
  have hTp0 : (0 : ℝ) < 2 ^ p := by positivity
  set X := B.pointAt j.val x with hX
  have hXslot : ∀ t, ‖X.1 t‖ < κ.slot := hroomX.2.2.1
  have hXslot' : ∀ t, ‖X.1 t‖ ≤ κ.slot := fun t => (hXslot t).le
  have hsubBall : ∀ y ∈ Metric.ball x (c * δ / (W ^ (m + 1) * 2 ^ p)),
      y ∈ Metric.ball x (c₀ * δ / (W ^ (m + 1) * 2 ^ p)) ∧ y ∈ Metric.ball x (c₁ * δ / (W ^ (m + 1) * 2 ^ p)) := by
    intro y hy
    have hd : 0 < W ^ (m + 1) * 2 ^ p := by positivity
    refine ⟨Metric.ball_subset_ball ?_ hy, Metric.ball_subset_ball ?_ hy⟩
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) hδ.le) hd.le
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _) hδ.le) hd.le
  have hfacts := fun y (hy : y ∈ Metric.ball x (c * δ / (W ^ (m + 1) * 2 ^ p))) =>
    hpts j.val p W δ x hjret hp1 hW hδ hδ1 hbox hXslot hbin hscale hshift y (hsubBall y hy).1
  have hDball := fun y (hy : y ∈ Metric.ball x (c * δ / (W ^ (m + 1) * 2 ^ p))) =>
    (hshb ν hν j.val p W δ x hjlead hp1 hW hδ hδ1 hbox hscale y (hsubBall y hy).2).2
  -- the inverse ratio at the centre
  have hbox' : complexOrdinaryPart x ∈ Metric.ball (fun i => (b i : ℂ)) (κ.radius / 2) := κ.box_inner hbox
  have hxcl : complexOrdinaryPart x ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius) :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [κ.radius_pos]) hbox')
  have hnotE : ¬ B.Early j.val (fastPoleRatio g (fastExtension D)).inverseSlot := hinvLate
  have hXinv : X.1 (fastPoleRatio g (fastExtension D)).inverseSlot =
      B.argument (fastPoleRatio g (fastExtension D)).inverseSlot x := by
    simp [hX, FlagPresentation.pointAt, hnotE]
  obtain ⟨hinvlo, hinvhi⟩ := smallNeighbour_inverse_bin g ν hν p x hbin
  rw [← hXinv] at hinvlo hinvhi
  obtain ⟨hhlo, hhhi⟩ := smallNeighbour_inverseRatio_bounds g κ X hxcl hXslot' p hinvlo hinvhi
  set hX₀ := smallInverseRatio g (fastExtension D) X with hhX₀
  have hCinv : ((fastPoleRatio g (fastExtension D)).value X)⁻¹ = hX₀ := by
    rw [smallStage_value_eq_inv g (fastExtension D) X, inv_inv]
  obtain ⟨_, hsecρ, hsecre⟩ := hsec
  rw [hCinv] at hsecρ hsecre
  have hT := (zpow_pos (by norm_num : (0 : ℝ) < 2) (-p))
  have hRpos : 0 < g.leadingCoeff 0 / g.leadingCoeff 1 := div_pos (g.leading_pos 0) (g.leading_pos 1)
  have hX0pos : 0 < ‖hX₀‖ := lt_of_lt_of_le (by positivity) hhlo
  have hMr : (0 : ℝ) < (mixedRetainedLatticeBound S ν : ℝ) := by
    have : 1 ≤ mixedRetainedLatticeBound S ν := by unfold mixedRetainedLatticeBound; omega
    exact_mod_cast this
  -- the band points of the ball
  have hYfacts : ∀ y ∈ Metric.ball x (c * δ / (W ^ (m + 1) * 2 ^ p)),
      (B.pointAt j.val y).2 ∈ (fastChartData A).ordinaryDomain ∧
      (B.pointAt j.val y).2 ∈ Metric.ball (fun i => (b i : ℂ)) (2 * κ.radius) ∧
      (∀ t, ‖(B.pointAt j.val y).1 t‖ ≤ 5 / 4 * κ.slot) ∧
      (B.pointAt j.val y).1 (fastPoleRatio g (fastExtension D)).inverseSlot ≠ 0 ∧
      7 / (36 * ((g.leadingCoeff 0 / g.leadingCoeff 1) * Real.exp (3 * κ.backgroundBound))) * (2 : ℝ) ^ (-p) / 2 ≤
        ‖smallInverseRatio g (fastExtension D) (B.pointAt j.val y)‖ ∧
      ‖smallInverseRatio g (fastExtension D) (B.pointAt j.val y)‖ ≤
        2 * (6 / ((g.leadingCoeff 0 / g.leadingCoeff 1) * Real.exp (-3 * κ.backgroundBound))) * (2 : ℝ) ^ (-p) ∧
      ‖smallInverseRatio g (fastExtension D) (B.pointAt j.val y)‖ ≤ 9 / 8 * smallPoleInverseRadius S ν ∧
      -‖smallInverseRatio g (fastExtension D) (B.pointAt j.val y)‖ / 3 ≤
        (smallInverseRatio g (fastExtension D) (B.pointAt j.val y)).re ∧
      (smallPoleLattices S ν).Separated ((fastPoleRatio g (fastExtension D)).value (B.pointAt j.val y)) (δ / 2) ∧
      (∀ t, ‖B.shifted j.val t y‖ ≤ K₆ * W) := by
    intro y hy
    obtain ⟨hOrd, hyb, hYX, hrel, hCm, hsh⟩ := hfacts y hy
    set hY₀ := smallInverseRatio g (fastExtension D) (B.pointAt j.val y) with hhY₀
    have hlo' : ‖hX₀‖ - ‖hX₀‖ / 64 ≤ ‖hY₀‖ := by
      have := norm_sub_norm_le hX₀ hY₀
      rw [norm_sub_rev] at this
      linarith
    have hhi' : ‖hY₀‖ ≤ ‖hX₀‖ + ‖hX₀‖ / 64 := by
      have := norm_le_norm_add_norm_sub' hY₀ hX₀
      linarith
    have hYinv : (B.pointAt j.val y).1 (fastPoleRatio g (fastExtension D)).inverseSlot =
        B.argument (fastPoleRatio g (fastExtension D)).inverseSlot y := by
      simp [FlagPresentation.pointAt, hnotE]
    refine ⟨hOrd, hyb, fun t => ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsh⟩
    · have h1 := norm_le_norm_add_norm_sub' ((B.pointAt j.val y).1 t) (X.1 t)
      have h2 := hYX t
      have h3 := hXslot' t
      linarith [κ.slot_pos]
    · rw [hYinv]
      have hmul := smallPreChart_inverse_mul_scale g ν hν y
      exact left_ne_zero_of_mul_eq_one hmul
    · linarith
    · nlinarith
    · nlinarith
    · have h1 : hX₀.re - ‖hY₀ - hX₀‖ ≤ hY₀.re := by
        have := Complex.abs_re_le_norm (hY₀ - hX₀)
        rw [Complex.sub_re] at this
        have := neg_abs_le (hY₀.re - hX₀.re)
        linarith
      nlinarith
    · refine smallNeighbour_separated_of_close S ν hsep (hCm.trans ?_)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
  -- the band points lie in the wide rooms of bins `p` and `p + 1`
  have hwide1 : ∀ y ∈ Metric.ball x (c * δ / (W ^ (m + 1) * 2 ^ p)),
      B.pointAt j.val y ∈ smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν false (p + 1) := by
    intro y hy
    obtain ⟨hOrd, hyb, hslots, hyinv, hhlo', hhhi', hhρ', hhre', hsep', _⟩ := hYfacts y hy
    have hδ2 : 0 < δ / 2 := by positivity
    have hq := (@hroom p (δ / 2) hp1 hδ2 (by linarith) (B.pointAt j.val y) hOrd hyb hslots hyinv hhlo' hhhi' hhρ'
      hhre' hsep' early decEarly hinvLate hshiftLate (B.pointAt j.val y) rfl
      (fun t => by rw [sub_self, norm_zero]; positivity) 0 (by rw [norm_zero]; positivity)).1
    simp only [ite_self, Prod.fst_zero, Prod.snd_zero, add_zero, smallSlotShift_zero_small] at hq
    exact hq
  have hwideMono : smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν false (p + 1) ⊆
      smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν false p := fun q hq =>
    smallNB_joint_mono G g κ ν p (show (q, fastCoefficientPoint (fastChartData A) q.2) ∈
      smallJointWideRoom G g (fastChartData A) κ.cutoff κ.slot ν false (p + 1) from hq)
  set PFw := B.withRoomValue
    (smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν false p)
    (smallPresWideRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν false p)
    (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν false p) (smallValue_analytic_wide G g I κ aword ν false p)
    with hPFw
  set PTw := B.withRoomValue
    (smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν false (p + 1))
    (smallPresWideRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν false (p + 1))
    (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν false (p + 1))
    (smallValue_analytic_wide G g I κ aword ν false (p + 1)) with hPTw
  refine ⟨?_, ?_⟩
  · have hsubF : Metric.ball x (c * δ / (W ^ (m + 1) * 2 ^ p)) ⊆ PFw.extractDomain j.val :=
      fun y hy => ⟨(hYfacts y hy).1, hwideMono (hwide1 y hy)⟩
    have hsubT : Metric.ball x (c * δ / (W ^ (m + 1) * 2 ^ p)) ⊆ PTw.extractDomain j.val :=
      fun y hy => ⟨(hYfacts y hy).1, hwide1 y hy⟩
    exact ((PFw.analyticOnNhd_extract _ (LT.lt.le j.isLt) α).mono hsubF).sub
      ((PTw.analyticOnNhd_extract _ (LT.lt.le j.isLt) α).mono hsubT)
  · intro y hy
    obtain ⟨hOrd, hyb, hslots, hyinv, hhlo', hhhi', hhρ', hhre', hsep', hsh⟩ := hYfacts y hy
    have hDY := hDball y hy
    set Y := B.pointAt j.val y with hY
    have hEF : PFw.extract j.val (LT.lt.le j.isLt) α y = ∑ β ∈ T,
        smallTaylorCoeff (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν false p) Y β *
          ∏ t, B.shifted j.val t y ^ β t :=
      PFw.extract_eq_sum _ (LT.lt.le j.isLt) α hfin y
    have hET : PTw.extract j.val (LT.lt.le j.isLt) α y = ∑ β ∈ T,
        smallTaylorCoeff (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν false (p + 1)) Y β *
          ∏ t, B.shifted j.val t y ^ β t :=
      PTw.extract_eq_sum _ (LT.lt.le j.isLt) α hfin y
    rw [hEF, hET, ← Finset.sum_sub_distrib]
    set s : ℕ := fastCutoff κ.cutoff p + 1 with hs
    set dX : ℝ := ‖fastSlotAt g X.1 .shift trivial‖ with hdX
    have hd1 : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).mpr hδ1
    have hTp1 : 1 ≤ ((2 : ℝ) ^ p) := hp1
    have hterm : ∀ β (hβT : β ∈ T),
        ‖smallTaylorCoeff (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν false p) Y β *
            ∏ t, B.shifted j.val t y ^ β t -
          smallTaylorCoeff (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν false (p + 1)) Y β *
            ∏ t, B.shifted j.val t y ^ β t‖ ≤
        M₀f β hβT * 2 ^ N₀f β hβT * K₆' ^ (∑ t, β t) *
          δ⁻¹ ^ N₁ * W ^ N₁ * ((2 : ℝ) ^ p) ^ N₁ * (6 * dX) ^ s := by
      intro β hβT
      have hcf := hbdf β hβT p (δ / 2) hp1 (by positivity) (by linarith) Y hOrd hyb hslots hyinv hhlo' hhhi' hhρ'
        hhre' hsep'
      set N₀ := N₀f β hβT
      set M₀ := M₀f β hβT
      have hM₀ := hM₀f β hβT
      have hprod : ‖∏ t, B.shifted j.val t y ^ β t‖ ≤ (K₆' * W) ^ (∑ t, β t) := by
        rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_le_prod₀ (fun t _ => norm_nonneg _) fun t _ => ?_
        rw [norm_pow]
        refine pow_le_pow_left₀ (norm_nonneg _) ((hsh t).trans ?_) _
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) hWpos.le
      have hNle : N₀ + ∑ t, β t ≤ N₁ := by
        have := Finset.single_le_sum (f := fun β : T => N₀f β.1 β.2 + ∑ t, β.1 t) (fun _ _ => Nat.zero_le _)
          (Finset.mem_attach T ⟨β, hβT⟩)
        simpa [hN₁] using this
      have hN0le : N₀ ≤ N₁ := le_trans (Nat.le_add_right _ _) hNle
      have hW1 : W ^ (∑ t, β t) ≤ W ^ N₁ := pow_le_pow_right₀ hW (le_trans (Nat.le_add_left _ _) hNle)
      have hd2 : δ⁻¹ ^ N₀ ≤ δ⁻¹ ^ N₁ := pow_le_pow_right₀ hd1 hN0le
      have hT2 : ((2 : ℝ) ^ p) ^ N₀ ≤ ((2 : ℝ) ^ p) ^ N₁ := pow_le_pow_right₀ hTp1 hN0le
      have hDle : (3 * ‖fastSlotAt g Y.1 .shift trivial‖) ^ s ≤ (6 * dX) ^ s := by
        refine pow_le_pow_left₀ (by positivity) ?_ s
        rw [hdX]; linarith
      rw [← sub_mul, norm_mul]
      have hδ2 : (δ / 2)⁻¹ ^ N₀ = 2 ^ N₀ * δ⁻¹ ^ N₀ := by
        rw [inv_div, div_eq_mul_inv, mul_pow]
      have hK6W : (K₆' * W) ^ (∑ t, β t) = K₆' ^ (∑ t, β t) * W ^ (∑ t, β t) := mul_pow _ _ _
      calc _ ≤ M₀ * (δ / 2)⁻¹ ^ N₀ * ((2 : ℝ) ^ p) ^ N₀ * (3 * ‖fastSlotAt g Y.1 .shift trivial‖) ^ s *
            (K₆' * W) ^ (∑ t, β t) :=
            mul_le_mul hcf hprod (norm_nonneg _) (by positivity)
        _ = M₀ * 2 ^ N₀ * K₆' ^ (∑ t, β t) * δ⁻¹ ^ N₀ * W ^ (∑ t, β t) * ((2 : ℝ) ^ p) ^ N₀ *
              (3 * ‖fastSlotAt g Y.1 .shift trivial‖) ^ s := by
            rw [hδ2, hK6W]; ring
        _ ≤ M₀ * 2 ^ N₀ * K₆' ^ (∑ t, β t) * δ⁻¹ ^ N₁ * W ^ N₁ * ((2 : ℝ) ^ p) ^ N₁ * (6 * dX) ^ s := by
            gcongr
    refine (norm_sum_le _ _).trans ?_
    rw [← Finset.sum_attach T]
    refine (Finset.sum_le_sum fun β _ => hterm β.1 β.2).trans (le_of_eq ?_)
    rw [hKc, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]

/-- The Cauchy estimate at the centre of a ball, with the radius share `R / (|word| + 1)`. -/
private theorem smallNB_jet_of_ball {d : ℕ} {f : ComplexSpace d → ℂ} {x : ComplexSpace d} {R M : ℝ} (hR : 0 < R)
    (hana : AnalyticOnNhd ℂ f (Metric.ball x R)) (hbnd : ∀ y ∈ Metric.ball x R, ‖f y‖ ≤ M)
    (word : List (ComplexDerivativeSlot d)) :
    ‖complexIndependentJet word f x‖ ≤ M * (((word.length : ℝ) + 1) / R) ^ word.length := by
  have hL1 : (0 : ℝ) < (word.length : ℝ) + 1 := by positivity
  have hδ : 0 < R / ((word.length : ℝ) + 1) := div_pos hR hL1
  have hsub : R - (word.length : ℝ) * (R / ((word.length : ℝ) + 1)) = R / ((word.length : ℝ) + 1) := by
    field_simp
    ring
  have hy : x ∈ Metric.ball x (R - (word.length : ℝ) * (R / ((word.length : ℝ) + 1))) := by
    rw [Metric.mem_ball, dist_self, hsub]
    exact hδ
  have h := Hilbert16.ExactZeroCharts.complexIndependentJet_bound_of_ball hana hbnd word hδ hy
  rw [div_eq_mul_inv, ← inv_pow, inv_div] at h
  exact h

/-- Every lower bound is eventually below the dyadic scale. -/
private theorem smallNB_eventually_two_zpow (T : ℝ) : ∃ p₀ : ℤ, ∀ p : ℤ, p₀ ≤ p → T ≤ (2 : ℝ) ^ p := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt T (by norm_num : (1 : ℝ) < 2)
  refine ⟨N, fun p hp => ?_⟩
  have h1 : (2 : ℝ) ^ (N : ℤ) ≤ (2 : ℝ) ^ p := zpow_le_zpow_right₀ (by norm_num) hp
  rw [zpow_natCast] at h1
  linarith

/-- Neighbouring bins agree up to the cost of the band's mechanism (`08-mixed.tex:695–702`). On a meromorphic band the bound carries the finite pole-preserving loss of a separation margin. On the leading band it is asked only where `Re Z_l ≤ Kr (Kr + Re R)` for the cosine node `l` and the other clock `R` (the usable-band comparison, `08-mixed.tex:111–117`): then `Re R ≥ Re Z_l / Kr - Kr`, so the omitted charges `e^{-B R}`, `B ≳ |Z_k|`, pay the cost `|Z_k| e^{Re b} Re Z_l` of the row tie after reducing the rate by a factor depending on `Kr`. Source: `08-mixed.tex:111–117,08-mixed.tex:646–675,707–768,1041–1071,1185–1222`. -/
theorem smallPreChart_neighbour_close {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S) (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G) (aword : List (Fin a)) :
    ∀ (ν : ℝ) (hν : 0 ≤ ν) (j : Fin m) (α : Space j.val)
      (word : List (ComplexDerivativeSlot (n + k))) (Kr : ℝ),
      0 < Kr →
      g.leadingNode 0 < j →
        j.val < g.retirementNode.val + 1 →
          ∃ (p₀ : ℤ) (Kc : ℝ) (ac : ℝ) (N : ℕ),
            0 < ac ∧
              ∀ (p : ℤ),
                p₀ ≤ p →
                  ∀ (W delta : ℝ) (x : ComplexSpace (n + k)),
                    1 ≤ W →
                      0 < delta →
                        delta ≤ 1 →
                          (j ≤ g.ratioNode →
                              (fastPoleRatio g (fastExtension D)).Regular
                                  ((smallBasePres g (fastChartData A) ν hν).pointAt j.val x) ∧
                                poleRatioSector (smallPoleInverseRadius S ν)
                                    ((fastPoleRatio g (fastExtension D)).value
                                      ((smallBasePres g (fastChartData A) ν hν).pointAt j.val x)) ∧
                                  (smallPoleLattices S ν).Separated
                                    ((fastPoleRatio g (fastExtension D)).value
                                      ((smallBasePres g (fastChartData A) ν hν).pointAt j.val x))
                                    delta) →
                            complexOrdinaryPart x ∈ κ.box →
                            x ∈
                                ((smallBasePres g (fastChartData A) ν hν).withRoomValue
                                      (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν
                                        (bandStage g.ratioNode j.val) p)
                                      (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot
                                        ν (bandStage g.ratioNode j.val) p)
                                      (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν (bandStage g.ratioNode j.val) p)
                                      (AnalyticOnNhd.mono (smallValue_analytic_wide G g I κ aword ν (bandStage g.ratioNode j.val) p)
                                        (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν (bandStage g.ratioNode j.val) p))).extractDomain
                                  j.val →
                              x ∈
                                  ((smallBasePres g (fastChartData A) ν hν).withRoomValue
                                        (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν
                                          (bandStage g.ratioNode j.val) (p + 1))
                                        (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν (bandStage g.ratioNode j.val) (p + 1))
                                        (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν (bandStage g.ratioNode j.val)
                                          (p + 1))
                                        (AnalyticOnNhd.mono
                                          (smallValue_analytic_wide G g I κ aword ν (bandStage g.ratioNode j.val)
                                            (p + 1))
                                          (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν (bandStage g.ratioNode j.val) (p + 1)))).extractDomain
                                    j.val →
                                binModulus (fastExtension D) g.ratioNode x ∈ binRange p →
                                  (∀ (t : Fin (smallBasePres g (fastChartData A) ν hν).count),
                                      ‖(smallBasePres g (fastChartData A) ν hν).shifted j.val t x‖ ≤ W) →
                                    (∀ l : Fin m, j.val ≤ l.val → ‖flagScales (fastExtension D) x l‖ ≤ W) →
                                    (∀ (node l : Fin m), g.sourceMechanism j.val = some (node, some l) →
                                        (flagScales (fastExtension D) x l).re ≤
                                          Kr * (Kr + (flagComplexClock (fastExtension D) (A.clockExpression (otherMixedClock 0))
                                            ((fastChartData A).clock (otherMixedClock 0)) x).re)) →
                                    ‖complexIndependentJet word
                                          (fun (y : ComplexSpace (n + k)) =>
                                            ((smallBasePres g (fastChartData A) ν hν).withRoomValue
                                                    (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν (bandStage g.ratioNode j.val) p)
                                                    (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν (bandStage g.ratioNode j.val) p)
                                                    (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν
                                                      (bandStage g.ratioNode j.val) p)
                                                    (AnalyticOnNhd.mono
                                                      (smallValue_analytic_wide G g I κ aword ν (bandStage g.ratioNode j.val) p)
                                                      (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν (bandStage g.ratioNode j.val) p))).extract
                                                j.val (LT.lt.le j.isLt) α y -
                                              ((smallBasePres g (fastChartData A) ν hν).withRoomValue
                                                    (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν (bandStage g.ratioNode j.val) (p + 1))
                                                    (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν (bandStage g.ratioNode j.val)
                                                      (p + 1))
                                                    (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν
                                                      (bandStage g.ratioNode j.val) (p + 1))
                                                    (AnalyticOnNhd.mono
                                                      (smallValue_analytic_wide G g I κ aword ν (bandStage g.ratioNode j.val)
                                                        (p + 1))
                                                      (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν (bandStage g.ratioNode j.val)
                                                        (p + 1)))).extract
                                                j.val (LT.lt.le j.isLt) α y)
                                          x‖ ≤
                                      match g.sourceMechanism j.val with
                                      | none => 0
                                      | some (node, cos) =>
                                        Kc * delta⁻¹ ^ N * W ^ N *
                                          Real.exp (-(ac * mechanismCost (fastExtension D) node cos x)) := by
  intro ν hν j α word Kr hKr hlead hret
  by_cases hcharge : ν ∈ smallChargeSet S
  · by_cases hnone : g.sourceMechanism j.val = none
    · obtain ⟨hlead1, hjratio⟩ := none_band_facts g hlead hret hnone
      obtain ⟨Dd, hDd⟩ := matches_coord_bounded (smallBasePres g (fastChartData A) ν hν)
        j.val (LT.lt.le j.isLt) α (fastSlotEquiv g ⟨FastSlot.shift, fastSlot_shift_valid g⟩)
      obtain ⟨p₀, hp₀⟩ := fastCutoff_eventually_ge κ.cutoff_pos Dd
      refine ⟨p₀, 0, 1, 0, by norm_num, ?_⟩
      intro p hp W delta x hW hdelta hdelta1 _hratio _hbox hx₀ hx₁ _hbin _hslots _hscales _hcmp
      let P₀ :=
        (smallBasePres g (fastChartData A) ν hν).withRoomValue
          (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν (bandStage g.ratioNode j.val) p)
          (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν (bandStage g.ratioNode j.val) p)
          (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν (bandStage g.ratioNode j.val) p)
          (AnalyticOnNhd.mono
            (smallValue_analytic_wide G g I κ aword ν (bandStage g.ratioNode j.val) p)
            (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν (bandStage g.ratioNode j.val) p))
      let P₁ :=
        (smallBasePres g (fastChartData A) ν hν).withRoomValue
          (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν (bandStage g.ratioNode j.val) (p + 1))
          (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν (bandStage g.ratioNode j.val) (p + 1))
          (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν (bandStage g.ratioNode j.val) (p + 1))
          (AnalyticOnNhd.mono
            (smallValue_analytic_wide G g I κ aword ν (bandStage g.ratioNode j.val) (p + 1))
            (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν (bandStage g.ratioNode j.val) (p + 1)))
      have hagree : ∀ β, (smallBasePres g (fastChartData A) ν hν).Matches j.val (LT.lt.le j.isLt) α β →
          ∀ᶠ y in nhds x,
            smallTaylorCoeff (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν
                (bandStage g.ratioNode j.val) p)
              ((smallBasePres g (fastChartData A) ν hν).pointAt j.val y) β =
            smallTaylorCoeff (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν
                (bandStage g.ratioNode j.val) (p + 1))
              ((smallBasePres g (fastChartData A) ν hν).pointAt j.val y) β :=
        fun β hβ => smallValue_taylor_agree_near g G I κ aword ν hν hcharge j hlead1 hjratio p x
          hx₀.2 hx₁.2 β (le_trans (hDd β hβ) (hp₀ p hp))
      have hdiff : ∀ᶠ y in nhds x,
          P₀.extract j.val (LT.lt.le j.isLt) α y - P₁.extract j.val (LT.lt.le j.isLt) α y = 0 :=
        extract_sub_eventually_zero (smallBasePres g (fastChartData A) ν hν) _ _ _ _ _ _ _ _
          j.val (LT.lt.le j.isLt) α x hagree
      have hjet : complexIndependentJet word
          (fun y => P₀.extract j.val (LT.lt.le j.isLt) α y - P₁.extract j.val (LT.lt.le j.isLt) α y) x = 0 :=
        complexIndependentJet_eq_zero_of_eventually _ word x hdiff
      change ‖complexIndependentJet word
          (fun y => P₀.extract j.val (LT.lt.le j.isLt) α y - P₁.extract j.val (LT.lt.le j.isLt) α y) x‖ ≤ _
      rw [hjet]
      simp [hnone]
    · rcases hsrc : g.sourceMechanism j.val with _ | ⟨node, _ | l⟩
      · exact absurd hsrc hnone
      · -- the ratio band: neighbouring truncation degrees
        obtain ⟨hnode, hkj, hjr⟩ := smallNB_source_ratio g hsrc
        subst hnode
        have hstage : bandStage g.ratioNode j.val = true := by
          simp only [bandStage, decide_eq_true_eq]
          exact hkj
        rw [hstage]
        obtain ⟨Kb, c₀, N₁, hKb, hc₀, hball⟩ := smallNeighbour_ratio_ball g G I κ aword ν hν j α hjr
        obtain ⟨K₃, ac, hac, hK₃, harith⟩ := smallNeighbour_ratio_arith κ.gevrey word.length κ.gevrey_pos
        obtain ⟨p₀, hp₀⟩ := smallNB_eventually_two_zpow 1
        refine ⟨p₀, Kb * ((word.length : ℝ) + 1) ^ word.length * c₀⁻¹ ^ word.length * K₃, ac,
          N₁ + (m + 1) * word.length, hac, ?_⟩
        intro p hp W δ x hW hδ hδ1 _hratio hbox hx _hx' hbin hshift hscale _hcmp
        have hT1 : 1 ≤ (2 : ℝ) ^ p := hp₀ p hp
        obtain ⟨hana, hbnd⟩ := hball p W x hT1 hW hbox hx.2.2.2.1 hbin hshift hscale
        have hWpos : 0 < W := zero_lt_one.trans_le hW
        have hT0 : 0 < (2 : ℝ) ^ p := by positivity
        have hR : 0 < c₀ / (W ^ (m + 1) * 2 ^ p) := by positivity
        have hjet := smallNB_jet_of_ball hR hana hbnd word
        refine hjet.trans ?_
        show _ ≤ Kb * ((word.length : ℝ) + 1) ^ word.length * c₀⁻¹ ^ word.length * K₃ *
          δ⁻¹ ^ (N₁ + (m + 1) * word.length) * W ^ (N₁ + (m + 1) * word.length) *
          Real.exp (-(ac * mechanismCost (fastExtension D) g.ratioNode none x))
        have hcost : mechanismCost (fastExtension D) g.ratioNode none x =
            ‖flagScales (fastExtension D) x g.ratioNode‖ := by
          simp [mechanismCost]
        rw [hcost]
        have hz : ‖flagScales (fastExtension D) x g.ratioNode‖ ≤ 4 * (2 : ℝ) ^ p :=
          binModulus_le_four_mul (fastExtension D) g.ratioNode x p hbin
        have hA : ((2 : ℝ) ^ p) ^ word.length * (1 / 2) ^ fastGevreyDegree κ.gevrey p ≤
            K₃ * Real.exp (-(ac * ‖flagScales (fastExtension D) x g.ratioNode‖)) :=
          harith ((2 : ℝ) ^ p) ‖flagScales (fastExtension D) x g.ratioNode‖ hT1 hz
        have hRinv : ((word.length : ℝ) + 1) / (c₀ / (W ^ (m + 1) * 2 ^ p)) =
            ((word.length : ℝ) + 1) * c₀⁻¹ * W ^ (m + 1) * 2 ^ p := by
          field_simp
        have hd1 : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).mpr hδ1
        have hδN : 1 ≤ δ⁻¹ ^ (N₁ + (m + 1) * word.length) := one_le_pow₀ hd1
        have hE := Real.exp_pos (-(ac * ‖flagScales (fastExtension D) x g.ratioNode‖))
        calc Kb * W ^ N₁ * (1 / 2) ^ fastGevreyDegree κ.gevrey p *
              (((word.length : ℝ) + 1) / (c₀ / (W ^ (m + 1) * 2 ^ p))) ^ word.length =
            Kb * ((word.length : ℝ) + 1) ^ word.length * c₀⁻¹ ^ word.length *
              W ^ (N₁ + (m + 1) * word.length) *
              (((2 : ℝ) ^ p) ^ word.length * (1 / 2) ^ fastGevreyDegree κ.gevrey p) := by
              have hWp : W ^ (N₁ + (m + 1) * word.length) = W ^ N₁ * (W ^ (m + 1)) ^ word.length := by
                rw [pow_add, pow_mul]
              have hpw : (((word.length : ℝ) + 1) * c₀⁻¹ * W ^ (m + 1) * 2 ^ p) ^ word.length =
                  ((word.length : ℝ) + 1) ^ word.length * c₀⁻¹ ^ word.length * (W ^ (m + 1)) ^ word.length *
                    ((2 : ℝ) ^ p) ^ word.length := by
                rw [mul_pow, mul_pow, mul_pow]
              rw [hRinv, hpw, hWp]
              ring
          _ ≤ Kb * ((word.length : ℝ) + 1) ^ word.length * c₀⁻¹ ^ word.length *
              W ^ (N₁ + (m + 1) * word.length) *
              (K₃ * Real.exp (-(ac * ‖flagScales (fastExtension D) x g.ratioNode‖))) := by
            gcongr
          _ = Kb * ((word.length : ℝ) + 1) ^ word.length * c₀⁻¹ ^ word.length * K₃ * 1 *
              W ^ (N₁ + (m + 1) * word.length) *
              Real.exp (-(ac * ‖flagScales (fastExtension D) x g.ratioNode‖)) := by ring
          _ ≤ _ := by gcongr
      · -- the leading band: neighbouring cutoffs
        obtain ⟨hnode, hl, hj1, hjk⟩ := smallNB_source_leading g hsrc
        subst hnode
        subst hl
        have hstage : bandStage g.ratioNode j.val = false := by
          simp only [bandStage, decide_eq_false_iff_not, not_lt]
          exact hjk
        rw [hstage]
        have hjr : j.val ≤ g.retirementNode.val := by omega
        obtain ⟨Kb, c, N₁, hKb, hc, hball⟩ := smallNB_lead_ball g G I κ aword ν hν hcharge j α hj1 hjr
        have hω0 : 0 < (smallOmega S : ℝ) := smallOmega_pos S
        have hBc : 0 < 4 * Real.exp (3 * κ.backgroundBound) := by positivity
        obtain ⟨K₃, ac, hac, hK₃, harith⟩ := smallNeighbour_lead_arith κ.cutoff (smallOmega S : ℝ) Kr
          (4 * Real.exp (3 * κ.backgroundBound)) (N₁ + word.length) κ.cutoff_pos hω0 hKr hBc
        obtain ⟨p₀, hp₀⟩ := smallNB_eventually_two_zpow 1
        refine ⟨p₀, Kb * ((word.length : ℝ) + 1) ^ word.length * c⁻¹ ^ word.length * K₃, ac,
          N₁ + (m + 1) * word.length, hac, ?_⟩
        intro p hp W δ x hW hδ hδ1 hratio hbox hx _hx' hbin hshift hscale hcmp
        have hT1 : 1 ≤ (2 : ℝ) ^ p := hp₀ p hp
        have hjk' : j ≤ g.ratioNode := Fin.le_iff_val_le_val.mpr hjk
        obtain ⟨_hreg, hsec, hsep⟩ := hratio hjk'
        obtain ⟨hana, hbnd⟩ := hball p W δ x hT1 hW hδ hδ1 hsec hsep hbox hx.2 hbin hshift hscale
        have hWpos : 0 < W := zero_lt_one.trans_le hW
        have hT0 : 0 < (2 : ℝ) ^ p := by positivity
        have hR : 0 < c * δ / (W ^ (m + 1) * 2 ^ p) := by positivity
        have hjet := smallNB_jet_of_ball hR hana hbnd word
        refine hjet.trans ?_
        show _ ≤ Kb * ((word.length : ℝ) + 1) ^ word.length * c⁻¹ ^ word.length * K₃ *
          δ⁻¹ ^ (N₁ + (m + 1) * word.length) * W ^ (N₁ + (m + 1) * word.length) *
          Real.exp (-(ac * mechanismCost (fastExtension D) (g.leadingNode 0)
            (some (g.leadingNode (otherMixedClock 0))) x))
        set Rx := flagComplexClock (fastExtension D) (A.clockExpression (otherMixedClock 0))
          ((fastChartData A).clock (otherMixedClock 0)) x with hRx
        set Λ : ℝ := (smallOmega S : ℝ) * Rx.re with hΛ
        have hDX : ‖fastSlotAt g ((smallBasePres g (fastChartData A) ν hν).pointAt j.val x).1
            .shift trivial‖ = Real.exp (-Λ) := by
          rw [smallNeighbour_shift_eq g ν hν j.val hj1 x, Complex.norm_exp, ← hRx]
          congr 1
          simp [hΛ, Complex.mul_re]
        have hDsmall : ‖fastSlotAt g ((smallBasePres g (fastChartData A) ν hν).pointAt j.val x).1
            .shift trivial‖ < 1 / 16 := by
          have h1 : ‖((smallBasePres g (fastChartData A) ν hν).pointAt j.val x).1
              (fastSlotEquiv g ⟨.shift, trivial⟩)‖ < κ.slot := hx.2.2.2.1 _
          have h2 := κ.slot_le
          unfold fastSlotAt
          linarith
        have hΛ16 : Real.log 16 ≤ Λ := by
          rw [hDX] at hDsmall
          have h1 : Real.exp (-Λ) < Real.exp (-Real.log 16) := by
            rw [Real.exp_neg (Real.log 16), Real.exp_log (by norm_num)]
            linarith
          have := Real.exp_lt_exp.mp h1
          linarith
        have hΛpos : 0 < Λ := lt_of_lt_of_le (Real.log_pos (by norm_num)) hΛ16
        have hRre : Rx.re = Λ / (smallOmega S : ℝ) := by
          rw [hΛ]; field_simp
        have hcost : mechanismCost (fastExtension D) (g.leadingNode 0) (some (g.leadingNode (otherMixedClock 0))) x ≤
            4 * Real.exp (3 * κ.backgroundBound) * (2 : ℝ) ^ p * (Kr * (Kr + Λ / (smallOmega S : ℝ))) := by
          rw [mechanismCost_leading_eq g (fastExtension D) x]
          have hU := leading_unit_le g G κ x hbox
          have hU0 := Real.exp_pos ((fastExtension D).background (complexOrdinaryPart x) (g.leadingNode 0) -
            (fastExtension D).background (complexOrdinaryPart x) (g.leadingNode (otherMixedClock 0)) -
            (fastExtension D).background (complexOrdinaryPart x) g.ratioNode).re
          have hbm : ‖flagScales (fastExtension D) x g.ratioNode‖ ≤ 4 * (2 : ℝ) ^ p :=
            binModulus_le_four_mul (fastExtension D) g.ratioNode x p hbin
          have hbm0 := norm_nonneg (flagScales (fastExtension D) x g.ratioNode)
          have hKK : 0 < Kr * (Kr + Λ / (smallOmega S : ℝ)) := by positivity
          have hcm := hcmp (g.leadingNode 0) (g.leadingNode (otherMixedClock 0)) rfl
          rw [hRre] at hcm
          rcases le_or_gt 0 (flagScales (fastExtension D) x (g.leadingNode (otherMixedClock 0))).re with hre | hre
          · calc Real.exp ((fastExtension D).background (complexOrdinaryPart x) (g.leadingNode 0) -
                  (fastExtension D).background (complexOrdinaryPart x) (g.leadingNode (otherMixedClock 0)) -
                  (fastExtension D).background (complexOrdinaryPart x) g.ratioNode).re *
                  ‖flagScales (fastExtension D) x g.ratioNode‖ *
                  (flagScales (fastExtension D) x (g.leadingNode (otherMixedClock 0))).re ≤
                  Real.exp (3 * κ.backgroundBound) * (4 * (2 : ℝ) ^ p) *
                    (Kr * (Kr + Λ / (smallOmega S : ℝ))) := by gcongr
              _ = 4 * Real.exp (3 * κ.backgroundBound) * (2 : ℝ) ^ p * (Kr * (Kr + Λ / (smallOmega S : ℝ))) := by
                  ring
          · have h1 : Real.exp ((fastExtension D).background (complexOrdinaryPart x) (g.leadingNode 0) -
                  (fastExtension D).background (complexOrdinaryPart x) (g.leadingNode (otherMixedClock 0)) -
                  (fastExtension D).background (complexOrdinaryPart x) g.ratioNode).re *
                  ‖flagScales (fastExtension D) x g.ratioNode‖ *
                  (flagScales (fastExtension D) x (g.leadingNode (otherMixedClock 0))).re ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hU0.le hbm0) hre.le
            have h2 : 0 ≤ 4 * Real.exp (3 * κ.backgroundBound) * (2 : ℝ) ^ p *
                (Kr * (Kr + Λ / (smallOmega S : ℝ))) := by positivity
            linarith
        have hA := harith ((2 : ℝ) ^ p) Λ (mechanismCost (fastExtension D) (g.leadingNode 0)
          (some (g.leadingNode (otherMixedClock 0))) x) hT1 hΛ16 hcost
        have hA' : ((2 : ℝ) ^ p) ^ (N₁ + word.length) *
            (6 * Real.exp (-Λ)) ^ (fastCutoff κ.cutoff p + 1) ≤
            K₃ * Real.exp (-(ac * mechanismCost (fastExtension D) (g.leadingNode 0)
              (some (g.leadingNode (otherMixedClock 0))) x)) := hA
        rw [hDX]
        have hRinv : ((word.length : ℝ) + 1) / (c * δ / (W ^ (m + 1) * 2 ^ p)) =
            ((word.length : ℝ) + 1) * c⁻¹ * δ⁻¹ * W ^ (m + 1) * 2 ^ p := by
          field_simp
        have hd1 : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).mpr hδ1
        have hδN : δ⁻¹ ^ (N₁ + word.length) ≤ δ⁻¹ ^ (N₁ + (m + 1) * word.length) :=
          pow_le_pow_right₀ hd1 (by nlinarith)
        have hE := Real.exp_pos (-(ac * mechanismCost (fastExtension D) (g.leadingNode 0)
          (some (g.leadingNode (otherMixedClock 0))) x))
        calc Kb * δ⁻¹ ^ N₁ * W ^ N₁ * ((2 : ℝ) ^ p) ^ N₁ *
              (6 * Real.exp (-Λ)) ^ (fastCutoff κ.cutoff p + 1) *
              (((word.length : ℝ) + 1) / (c * δ / (W ^ (m + 1) * 2 ^ p))) ^ word.length =
            Kb * ((word.length : ℝ) + 1) ^ word.length * c⁻¹ ^ word.length * δ⁻¹ ^ (N₁ + word.length) *
              W ^ (N₁ + (m + 1) * word.length) *
              (((2 : ℝ) ^ p) ^ (N₁ + word.length) * (6 * Real.exp (-Λ)) ^ (fastCutoff κ.cutoff p + 1)) := by
              have hWp : W ^ (N₁ + (m + 1) * word.length) = W ^ N₁ * (W ^ (m + 1)) ^ word.length := by
                rw [pow_add, pow_mul]
              have hδp : δ⁻¹ ^ (N₁ + word.length) = δ⁻¹ ^ N₁ * δ⁻¹ ^ word.length := pow_add _ _ _
              have hTp : ((2 : ℝ) ^ p) ^ (N₁ + word.length) = ((2 : ℝ) ^ p) ^ N₁ * ((2 : ℝ) ^ p) ^ word.length :=
                pow_add _ _ _
              have hpw : (((word.length : ℝ) + 1) * c⁻¹ * δ⁻¹ * W ^ (m + 1) * 2 ^ p) ^ word.length =
                  ((word.length : ℝ) + 1) ^ word.length * c⁻¹ ^ word.length * δ⁻¹ ^ word.length *
                    (W ^ (m + 1)) ^ word.length * ((2 : ℝ) ^ p) ^ word.length := by
                rw [mul_pow, mul_pow, mul_pow, mul_pow]
              rw [hRinv, hpw, hWp, hδp, hTp]
              ring
          _ ≤ Kb * ((word.length : ℝ) + 1) ^ word.length * c⁻¹ ^ word.length * δ⁻¹ ^ (N₁ + word.length) *
              W ^ (N₁ + (m + 1) * word.length) *
              (K₃ * Real.exp (-(ac * mechanismCost (fastExtension D) (g.leadingNode 0)
                (some (g.leadingNode (otherMixedClock 0))) x))) := by
            gcongr
          _ ≤ Kb * ((word.length : ℝ) + 1) ^ word.length * c⁻¹ ^ word.length *
              δ⁻¹ ^ (N₁ + (m + 1) * word.length) * W ^ (N₁ + (m + 1) * word.length) *
              (K₃ * Real.exp (-(ac * mechanismCost (fastExtension D) (g.leadingNode 0)
                (some (g.leadingNode (otherMixedClock 0))) x))) := by
            gcongr
          _ = _ := by ring
  · refine ⟨0, 0, 1, 0, by norm_num, ?_⟩
    intro p hp W delta x hW hdelta hdelta1 hratio _hbox hx₀ hx₁ hbin hslots _hscales _hcmp
    let P₀ :=
      (smallBasePres g (fastChartData A) ν hν).withRoomValue
        (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν (bandStage g.ratioNode j.val) p)
        (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν (bandStage g.ratioNode j.val) p)
        (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν (bandStage g.ratioNode j.val) p)
        (AnalyticOnNhd.mono
          (smallValue_analytic_wide G g I κ aword ν (bandStage g.ratioNode j.val) p)
          (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν (bandStage g.ratioNode j.val) p))
    let P₁ :=
      (smallBasePres g (fastChartData A) ν hν).withRoomValue
        (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν (bandStage g.ratioNode j.val) (p + 1))
        (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν (bandStage g.ratioNode j.val) (p + 1))
        (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν (bandStage g.ratioNode j.val) (p + 1))
        (AnalyticOnNhd.mono
          (smallValue_analytic_wide G g I κ aword ν (bandStage g.ratioNode j.val) (p + 1))
          (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν (bandStage g.ratioNode j.val) (p + 1)))
    have hP₀ : P₀.value = fun _ => (0 : ℂ) := by
      funext y
      change smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν
        (bandStage g.ratioNode j.val) p y = 0
      exact smallValue_zero_of_not_charge g aword κ.cutoff κ.gevrey ν
        (bandStage g.ratioNode j.val) p hcharge y
    have hP₁ : P₁.value = fun _ => (0 : ℂ) := by
      funext y
      change smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν
        (bandStage g.ratioNode j.val) (p + 1) y = 0
      exact smallValue_zero_of_not_charge g aword κ.cutoff κ.gevrey ν
        (bandStage g.ratioNode j.val) (p + 1) hcharge y
    have hE₀ := presentation_extract_zero P₀ j.val (LT.lt.le j.isLt) α hP₀
    have hE₁ := presentation_extract_zero P₁ j.val (LT.lt.le j.isLt) α hP₁
    change ‖complexIndependentJet word
      (fun y => P₀.extract j.val (LT.lt.le j.isLt) α y -
        P₁.extract j.val (LT.lt.le j.isLt) α y) x‖ ≤ _
    rw [hE₀, hE₁]
    simp [complexIndependentJet_zero]
    cases hsource : g.sourceMechanism j.val <;> simp [hsource]

end Hilbert16.MixedLayers
