import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.BoundedSlopeSuppression.LeftHeights
import Hilbert16.PackageProofs.HolomorphicProxies.Top.ComparisonThresholds
import Hilbert16.PackageProofs.HolomorphicProxies.Top.PolylogThresholds
/-!
A common polylogarithmic rate bound and a positive preceding gap speed
control the inverse-rate factor in the fringe barrier. They make the fixed
left-column height a small target fraction for bounded fringe slopes, as
in §3, lines 909–943.
-/

open Set Hilbert16.Blueprint Hilbert16.PackageProofs.HolomorphicProxies

namespace Hilbert16.PackageProofs.BoundedSlopeSuppression

/-- A gap speed at least one controls the inverse-rate factor uniformly
over a bounded range of positive slopes. -/
theorem inv_rate_le_bounded_slope_fraction {L speed M : ℝ}
    (hL : 0 < L) (hspeed : 1 ≤ speed) (hM : 0 < M) (hslope : speed / L ≤ M) :
    1 / (L * (1 + M)) ≤ (speed / L) / (1 + speed / L) := by
  have hr : 0 < speed / L := div_pos (zero_lt_one.trans_le hspeed) hL
  apply (div_le_div_iff₀ (mul_pos hL (by linarith)) (by linarith)).mpr
  calc
    1 * (1 + speed / L) ≤ 1 + M := by linarith
    _ ≤ speed * (1 + M) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hspeed (show 0 ≤ 1 + M by linarith)
    _ = (speed / L) * (L * (1 + M)) := by rw [← mul_assoc, div_mul_cancel₀ _ hL.ne']

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Original rate bounds use one common constant and polylogarithmic
power throughout the finite controlled family. -/
theorem rate_le_common_polylog (Q : CoupledQuantitativeControl G)
    {i : ι} (j : Fin m) {u : ℝ} (hstart : (A.test i).geometry.commonStart < u)
    (hf : 1 ≤ (A.test i).path.referenceLog j u) :
    (A.test i).path.rate j u ≤ A.commonBound * (A.test i).path.referenceLog j u *
      (1 + Real.log ((A.test i).path.referenceLog j u)) ^ Q.polylogPower := by
  have hroom : ((A.test i).geometry.room true j).start < u := by
    rwa [(A.test i).geometry.common_start]
  have hrate := ((A.test i).geometry.real_rate_bounds true j j u hroom).2
  have hlog := Real.log_nonneg hf
  have hfpos : 0 < (A.test i).path.referenceLog j u := zero_lt_one.trans_le hf
  have hpow := pow_le_pow_right₀
    (show 1 ≤ 1 + Real.log ((A.test i).path.referenceLog j u) by linarith) (Q.polylog_bound i)
  calc
    _ ≤ (A.test i).geometry.constant * (A.test i).path.referenceLog j u *
        (1 + Real.log ((A.test i).path.referenceLog j u)) ^ (A.test i).geometry.polylogPower := hrate
    _ ≤ A.commonBound * (A.test i).path.referenceLog j u *
        (1 + Real.log ((A.test i).path.referenceLog j u)) ^ (A.test i).geometry.polylogPower :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (A.geometry_bound i) hfpos.le) (pow_nonneg (by linarith) _)
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (mul_nonneg A.commonBound_positive.le hfpos.le)

/-- One common allowed threshold makes the actual fixed left height a
small fraction of every bounded-slope preceding-fringe target barrier. -/
theorem exists_bounded_fringe_left_height_fraction (Q : CoupledQuantitativeControl G)
    (B : CoupledProxyFamily G) (ratios : CoupledSourceRatios G B)
    {growth : CoupledProxyGrowth G B} (L : CoupledLeftColumns G B growth)
    {ρ M : ℝ} (hρ : 0 < ρ) (hM : 0 < M) :
    ∃ far : CoupledFarThreshold G,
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
  let far := enlargeCoupledFarThreshold ratios.far level
  refine ⟨far, fun _ _ h => raiseComparisonThreshold_ready_base h, ?_⟩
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
  have hflevel := raiseComparisonThreshold_level hready helog
  rw [hlogexpr] at hflevel
  change level ≤ f at hflevel
  have hfT : T ≤ f := (le_max_left _ _).trans hflevel
  have hf1 : 1 ≤ f := hT1.trans hfT
  obtain ⟨egap, hegap, hgapexpr⟩ := A.gap_comparisons (previousLevel p hp) p hlevels
  have hgaplevel := raiseComparisonThreshold_level hready hegap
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

end Hilbert16.PackageProofs.BoundedSlopeSuppression
