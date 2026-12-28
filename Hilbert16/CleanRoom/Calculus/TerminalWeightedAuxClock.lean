import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockFreeFarThreshold
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.TerminalWeightedComparisons
import Hilbert16.Separation.BoundedWeights
import Hilbert16.Separation.FringeLeftHeights
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.LeftHeights
import Hilbert16.Separation.SlopeWeights
/-! # Readiness of the left columns and bounded-slope weights

Source: `03-separation.tex:799–943,1380–1407`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The fixed left-column estimate uses the inherited clock. -/
theorem exists_central_left_height_fraction_clockWithin (B : CoupledProxyFamily G)
    (ratios : CoupledSourceRatios G B) {v : ℝ} (clock : ClockValuesAtMost ratios.far.threshold v)
    {growth : CoupledProxyGrowth G B} (L : CoupledLeftColumns G B growth)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ far : CoupledFarThreshold G, ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u →
        ratios.far.threshold.Ready (A.test i).path u) ∧
      ∀ i a, a ∈ centralCoupledTargets B i → (A.test i).workingAnchor ≤ a.re →
        far.threshold.Ready (A.test i).path a.re → L.column i < a.re ∧
        sSup (leftProxyHeights B i (L.column i)) ≤ ρ * B.x i a := by
  let c := ρ / (B.comparison * ratios.comparison)
  have hc : 0 < c := div_pos hρ (mul_pos B.comparison_positive ratios.comparison_positive)
  obtain ⟨T, hT1, hT⟩ := exists_exp_half_le_scaled_exp_div_of_polylog 1 c 0 zero_lt_one hc
  let far := enlargeCoupledFarThresholdClockFree ratios.far T
  refine ⟨far, clock.enlargeClockFree _, fun _ _ h => raiseComparisonThreshold_ready_base h, ?_⟩
  intro i a ha hanchor hready
  refine ⟨(left_column_lt_workingAnchor B L i).trans_le hanchor, ?_⟩
  obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons p
  have hfT := enlargeClockFree_level hready he (by rw [hexpr]; trivial)
  rw [hexpr] at hfT
  change T ≤ (A.test i).path.referenceLog p a.re at hfT
  let f := (A.test i).path.referenceLog p a.re
  have hf1 : 1 ≤ f := hT1.trans hfT
  have hexp : Real.exp (f / 4) ≤ c * Real.exp f := by
    calc
      _ ≤ Real.exp (f / 2) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ _ := by
        simpa only [mul_one, pow_zero, div_one] using
          (hT f 1 hfT zero_lt_one (by simpa using hf1))
  have hcomparison := (ratios.central_comparison i a ha
    (raiseComparisonThreshold_ready_base hready)).1
  calc
    _ ≤ B.comparison * Real.exp (f / 4) := leftProxyHeights_le_quarter_exp B L hanchor
    _ ≤ B.comparison * (c * Real.exp f) :=
      mul_le_mul_of_nonneg_left hexp B.comparison_positive.le
    _ = ρ * ((A.test i).path.scale p a.re / ratios.comparison) := by
      dsimp only [c, f, FreePath.scale]
      field_simp [ne_of_gt B.comparison_positive, ne_of_gt ratios.comparison_positive]
    _ ≤ ρ * B.x i a := mul_le_mul_of_nonneg_left hcomparison hρ.le

/-- The fixed left-column estimate uses the inherited clock. -/
theorem exists_bounded_fringe_left_height_fraction_clockWithin (Q : CoupledQuantitativeControl G)
    (B : CoupledProxyFamily G) (ratios : CoupledSourceRatios G B) {v : ℝ} (clock : ClockValuesAtMost ratios.far.threshold v)
    {growth : CoupledProxyGrowth G B} (L : CoupledLeftColumns G B growth)
    {ρ M : ℝ} (hρ : 0 < ρ) (hM : 0 < M) :
    ∃ far : CoupledFarThreshold G, ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u →
        ratios.far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (hp : 0 < p.val) a, a ∈ precedingFringeTargets B i sign hp →
        (A.test i).workingAnchor ≤ a.re → far.threshold.Ready (A.test i).path a.re →
        precedingSlope (A.test i).path p hp a.re ≤ M → L.column i < a.re ∧
        sSup (leftProxyHeights B i (L.column i)) ≤ ρ * B.x i a := by
  let η := ρ / (B.comparison * ratios.comparison * (1 + M))
  have hη : 0 < η := div_pos hρ
    (mul_pos (mul_pos B.comparison_positive ratios.comparison_positive) (by linarith))
  obtain ⟨T, hT1, hT⟩ := exists_exp_half_le_scaled_exp_div_of_polylog
    A.commonBound η Q.polylogPower A.commonBound_positive hη
  let level := max T (max 1 A.commonBound)
  let far := enlargeCoupledFarThresholdClockFree ratios.far level
  refine ⟨far, clock.enlargeClockFree _, fun _ _ h => raiseComparisonThreshold_ready_base h, ?_⟩
  intro i sign hp a ha hanchor hready hslope
  refine ⟨(left_column_lt_workingAnchor B L i).trans_le hanchor, ?_⟩
  have horiginal := (B.narrowing i).coupled_subset sign ha.1
  obtain ⟨j, _, hband, _⟩ := horiginal
  have hstart : (A.test i).geometry.commonStart < a.re := by
    simpa only [(A.test i).geometry.common_start] using hband.1
  have hroom : ((A.test i).geometry.room true p).start < a.re := by
    rwa [(A.test i).geometry.common_start]
  have hratepos := (A.test i).geometry.rates_positive true p a.re hroom
  let f := (A.test i).path.referenceLog p a.re
  let rate := (A.test i).path.rate p a.re
  let speed := precedingGapSpeed (A.test i).path p hp a.re
  have hlevels : previousLevel p hp < p := by change p.val - 1 < p.val; omega
  obtain ⟨elog, helog, hlogexpr⟩ := A.logarithm_comparisons p
  have hflevel := enlargeClockFree_level hready helog (by rw [hlogexpr]; trivial)
  rw [hlogexpr] at hflevel
  change level ≤ f at hflevel
  have hfT : T ≤ f := (le_max_left _ _).trans hflevel
  have hf1 : 1 ≤ f := hT1.trans hfT
  obtain ⟨egap, hegap, hgapexpr⟩ := A.gap_comparisons (previousLevel p hp) p hlevels
  have hgaplevel := enlargeClockFree_level hready hegap (by rw [hgapexpr]; trivial)
  rw [hgapexpr] at hgaplevel
  dsimp only [RateExpression.eval] at hgaplevel
  have hlevelcost : A.commonBound ≤ level :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hgap : A.commonBound ≤ precedingGap (A.test i).path p hp a.re := by
    dsimp only [precedingGap]
    linarith
  have hgaprate := ((A.test i).geometry.real_gap_bounds true p
    (previousLevel p hp) p a.re hroom hlevels).1
  have hspeed : 1 ≤ speed := by
    have hconst : (A.test i).geometry.constant ≤ precedingGap (A.test i).path p hp a.re :=
      (A.geometry_bound i).trans hgap
    have hone : 1 ≤ precedingGap (A.test i).path p hp a.re / (A.test i).geometry.constant :=
      (le_div_iff₀ (A.test i).geometry.constant_positive).mpr (by simpa only [one_mul] using hconst)
    exact hone.trans hgaprate
  have hexp : Real.exp (f / 4) ≤ η * (Real.exp f / rate) := by
    calc
      _ ≤ Real.exp (f / 2) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ _ := hT f rate hfT hratepos (rate_le_common_polylog Q p hstart hf1)
  have hfrac := inv_rate_le_bounded_slope_fraction hratepos hspeed hM hslope
  have hcomparison := (ratios.fringe_comparison i sign hp a ha
    (raiseComparisonThreshold_ready_base hready)).1
  have hbarrier : ((A.test i).path.scale p a.re / (rate * (1 + M))) /
      ratios.comparison ≤ B.x i a := by
    refine le_trans ?_ hcomparison
    apply div_le_div_of_nonneg_right _ ratios.comparison_positive.le
    calc
      _ = (A.test i).path.scale p a.re * (1 / (rate * (1 + M))) := by ring
      _ ≤ (A.test i).path.scale p a.re * ((speed / rate) / (1 + speed / rate)) :=
        mul_le_mul_of_nonneg_left hfrac (Real.exp_pos _).le
      _ = _ := by dsimp only [precedingSlope]; ring
  calc
    _ ≤ B.comparison * Real.exp (f / 4) := leftProxyHeights_le_quarter_exp B L hanchor
    _ ≤ B.comparison * (η * (Real.exp f / rate)) :=
      mul_le_mul_of_nonneg_left hexp B.comparison_positive.le
    _ = ρ * (((A.test i).path.scale p a.re / (rate * (1 + M))) / ratios.comparison) := by
      dsimp only [η, f, FreePath.scale]
      field_simp [ne_of_gt B.comparison_positive, ne_of_gt ratios.comparison_positive,
        ne_of_gt hratepos, ne_of_gt (show 0 < 1 + M by linarith)]
    _ ≤ ρ * B.x i a := mul_le_mul_of_nonneg_left hbarrier hρ.le

/-- The floor for the bounded-slope weight uses a gap comparison. -/
theorem exists_bounded_weight_floor_clockWithin (Q : CoupledQuantitativeControl G)
    (B : CoupledProxyFamily G) (base : CoupledFarThreshold G) {v : ℝ} (clock : ClockValuesAtMost base.threshold v)
    {c D : ℝ} (hc : 0 < c) (hD : 0 < D) :
    ∃ far : CoupledFarThreshold G, ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ i (hp : 0 < p.val) z, z ∈ B.domain i → far.threshold.Ready (A.test i).path z.re →
        D ≤ c * Real.exp (precedingGap (A.test i).path p hp z.re) /
          precedingGapSpeed (A.test i).path p hp z.re := by
  obtain ⟨T, hT1, hT⟩ := exists_exp_half_le_scaled_exp_div_of_polylog
    A.commonBound (c / D) Q.polylogPower A.commonBound_positive (div_pos hc hD)
  let far := enlargeCoupledFarThresholdClockFree base T
  refine ⟨far, clock.enlargeClockFree _, fun _ _ h => raiseComparisonThreshold_ready_base h, ?_⟩
  intro i hp z hz hready
  have hlevels : previousLevel p hp < p := by change p.val - 1 < p.val; omega
  obtain ⟨e, he, hexpr⟩ := A.gap_comparisons (previousLevel p hp) p hlevels
  have hgapT := enlargeClockFree_level hready he (by rw [hexpr]; trivial)
  rw [hexpr] at hgapT
  dsimp only [RateExpression.eval] at hgapT
  have hgT : T ≤ precedingGap (A.test i).path p hp z.re := by
    dsimp only [precedingGap]
    linarith
  have hg1 := hT1.trans hgT
  have hspeed := precedingGapSpeed_pos_of_proxy_mem B hp hz
  have hnum : 1 ≤ (c / D) *
      (Real.exp (precedingGap (A.test i).path p hp z.re) /
        precedingGapSpeed (A.test i).path p hp z.re) := by
    calc
      1 = Real.exp 0 := by simp
      _ ≤ Real.exp (precedingGap (A.test i).path p hp z.re / 2) :=
        Real.exp_le_exp.mpr (by linarith)
      _ ≤ _ := hT _ _ hgT hspeed (precedingGapSpeed_le_common_polylog Q hp
        (original_commonStart_lt_of_proxy_mem B hz) hg1)
  calc
    D = D * 1 := by ring
    _ ≤ D * ((c / D) * (Real.exp (precedingGap (A.test i).path p hp z.re) /
        precedingGapSpeed (A.test i).path p hp z.re)) := mul_le_mul_of_nonneg_left hnum hD.le
    _ = _ := by field_simp [hD.ne', hspeed.ne']

#print axioms exists_central_left_height_fraction_clockWithin
#print axioms exists_bounded_fringe_left_height_fraction_clockWithin
#print axioms exists_bounded_weight_floor_clockWithin

end Hilbert16.CleanRoom
