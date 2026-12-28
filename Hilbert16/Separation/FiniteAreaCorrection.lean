import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.ComplexCorrectionPackage
import Hilbert16.Separation.Continuity
import Hilbert16.Separation.DomainArea
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.NonnegativeScale
import Hilbert16.Separation.RateDefects
import Hilbert16.Separation.WeightedCorrection
import Hilbert16.Separation.WeightedDefects
import Hilbert16.Separation.WeightedHeights
/-!
The finite area of the entire angular domain turns the weighted source
height into a common Cauchy correction bound. The bound is independent
of every weight and of numerical source-envelope return times.
Source: §3, lines 337–377 and 823–853.
-/

open Set Filter MeasureTheory Hilbert16.Blueprint
open scoped Topology BigOperators

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The actual weighted defect is bounded by its source height on the
whole selected cut, before any additional source-envelope threshold. -/
theorem norm_coupledWeightedSource_le_height_on_safe_cut
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    (growth : CoupledProxyGrowth G B) (ratios : CoupledSourceRatios G B)
    (L : CoupledLeftColumns G B growth) (i : ι) (H D : ℝ) (hH : 0 < H) (hD : 0 ≤ D)
    (hbarrier : DifferentiableOn ℂ (B.barrier i)
      (B.domain i ∩ {w : ℂ | L.column i < w.re})) (z : ℂ) :
    ‖coupledWeightedSource B i (L.column i) H D z‖ ≤
      ((G.sourceCount : ℝ) * G.commonBound) *
        Real.exp (sSup (weightedSourceHeights B i (L.column i) H G.sourcePrecision)) := by
  classical
  let U := B.domain i ∩ {w : ℂ | L.column i < w.re}
  let s := sSup (weightedSourceHeights B i (L.column i) H G.sourcePrecision)
  let termBound := G.commonBound * Real.exp s
  have htermBound : 0 ≤ termBound := mul_nonneg G.commonBound_positive.le (Real.exp_pos _).le
  by_cases hz : z ∈ U
  · have hU : IsOpen U := (B.domain_open i).inter (isOpen_lt continuous_const Complex.continuous_re)
    have hscale := proxy_scale_re_nonneg_on_cut_closure B growth L i (subset_closure hz)
    obtain ⟨sign, hsign⟩ := hz.1
    have hterm (q : Fin (G.packet i sign).sourceCount) :
        ‖coupledGauge B i H D z * ((G.packet i sign).source q).value z‖ ≤ termBound := by
      by_cases hzero : ((G.packet i sign).source q).value z = 0
      · simpa only [hzero, mul_zero, norm_zero] using htermBound
      · have hcost := proxy_source_cost_positive B hsign hzero
        have hsource := norm_gauged_proxy_source_le_weighted_height B ratios (L.column i) H D
          G.sourcePrecision hH G.sourcePrecision_positive le_rfl hsign hz.2 hzero
        have hexps : Real.exp s *
            Real.exp (-(G.sourcePrecision / 2) * ((G.packet i sign).source q).cost z) *
              Real.exp (-D * (B.scale i p z).re) ≤ Real.exp s := by
          rw [← Real.exp_add, ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          nlinarith [mul_nonneg (show 0 ≤ G.sourcePrecision / 2 by
            exact div_nonneg G.sourcePrecision_positive.le (by norm_num)) hcost.le,
            mul_nonneg hD hscale]
        exact hsource.trans (mul_le_mul_of_nonneg_left hexps G.commonBound_positive.le)
    have hdom : z ∈ B.domain i := ⟨sign, hsign⟩
    rw [coupledWeightedSource, indicator_of_mem hz]
    change ‖pathDefect (coupledWeightedValue B i H D) z‖ ≤ _
    rw [pathDefect_coupledWeightedValue_at B H D hdom (lt_of_le_of_lt (L.backstep i) hz.2)
        (hbarrier.differentiableAt (hU.mem_nhds hz)),
      pathDefect_proxyValue Q B hdom,
      show pathDefect (fullCoupledValue G i) z =
        ∑ q, ((G.packet i sign).source q).value z from
          fullCoupledValue_exact_defect Q ((B.narrowing i).coupled_subset sign hsign)
            ⟨(L.backstep i).trans hz.2.le, B.far.packet_ready i z.re (B.ready i z hdom)⟩,
        Finset.mul_sum]
    calc
      _ ≤ ∑ q, ‖coupledGauge B i H D z * ((G.packet i sign).source q).value z‖ := norm_sum_le _ _
      _ ≤ ∑ _q : Fin (G.packet i sign).sourceCount, termBound :=
        Finset.sum_le_sum fun q _ => hterm q
      _ = ((G.packet i sign).sourceCount : ℝ) * termBound := by simp
      _ ≤ (G.sourceCount : ℝ) * termBound := mul_le_mul_of_nonneg_right
        (by exact_mod_cast G.source_count i sign) htermBound
      _ = _ := by dsimp only [termBound, s]; ring
  · rw [coupledWeightedSource, indicator_of_notMem hz, norm_zero]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) G.commonBound_positive.le) (Real.exp_pos _).le

/-- Finite area supplies the actual weighted source's integrability and
common L1 bound with no source-envelope readiness premise. -/
theorem integrable_coupledWeightedSource_of_finite_area
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    (growth : CoupledProxyGrowth G B) (ratios : CoupledSourceRatios G B)
    (L : CoupledLeftColumns G B growth) (i : ι) (H D : ℝ) (hH : 0 < H) (hD : 0 ≤ D)
    (hbarrier : DifferentiableOn ℂ (B.barrier i)
      (B.domain i ∩ {w : ℂ | L.column i < w.re})) :
    Integrable (coupledWeightedSource B i (L.column i) H D) ∧
      (∫ z : ℂ, ‖coupledWeightedSource B i (L.column i) H D z‖) ≤
        (4 * A.commonBound) * ((G.sourceCount : ℝ) * G.commonBound) *
          Real.exp (sSup (weightedSourceHeights B i (L.column i) H G.sourcePrecision)) := by
  classical
  let U := B.domain i ∩ {w : ℂ | L.column i < w.re}
  let M := ((G.sourceCount : ℝ) * G.commonBound) *
    Real.exp (sSup (weightedSourceHeights B i (L.column i) H G.sourcePrecision))
  have hM : 0 ≤ M :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) G.commonBound_positive.le) (Real.exp_pos _).le
  have hU : MeasurableSet U :=
    ((B.domain_open i).inter (isOpen_lt continuous_const Complex.continuous_re)).measurableSet
  have hmajor : Integrable (U.indicator (fun _ : ℂ => M)) :=
    (integrableOn_const (C := M) (volume_proxy_cut_lt_top B i (L.column i)).ne).integrable_indicator hU
  have hbound : ∀ z : ℂ, ‖coupledWeightedSource B i (L.column i) H D z‖ ≤
      U.indicator (fun _ : ℂ => M) z := by
    intro z
    by_cases hz : z ∈ U
    · rw [indicator_of_mem hz]
      exact norm_coupledWeightedSource_le_height_on_safe_cut Q B growth ratios L i H D hH hD hbarrier z
    · have hnot : z ∉ B.domain i ∩ {w : ℂ | L.column i < w.re} := hz
      rw [coupledWeightedSource, indicator_of_notMem hnot, indicator_of_notMem hz, norm_zero]
  have hint : Integrable (coupledWeightedSource B i (L.column i) H D) :=
    hmajor.mono' (aestronglyMeasurable_coupledWeightedSource_on_cut B i (L.column i) H D hbarrier
      (L.backstep i))
      (Eventually.of_forall hbound)
  have harea : (volume U).toReal ≤ 4 * A.commonBound := by
    have hvolume : volume U ≤ ENNReal.ofReal (4 * A.commonBound) :=
      (measure_mono inter_subset_left).trans (volume_proxy_domain_le B i)
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvolume
    rw [ENNReal.toReal_ofReal (show 0 ≤ 4 * A.commonBound from
      mul_nonneg (by norm_num) A.commonBound_positive.le)] at h
    exact h
  refine ⟨hint, ?_⟩
  calc
    _ ≤ ∫ z : ℂ, U.indicator (fun _ : ℂ => M) z :=
      integral_mono_ae hint.norm hmajor (Eventually.of_forall hbound)
    _ = M * (volume U).toReal := by
      rw [integral_indicator hU, setIntegral_const, smul_eq_mul, measureReal_def, mul_comm]
    _ ≤ M * (4 * A.commonBound) := mul_le_mul_of_nonneg_left harea hM
    _ = _ := by dsimp only [M]; ring

/-- The actual weighted Cauchy correction has a common bound chosen
before every member, weight and damping coefficient. Finite angular area
removes the source-envelope threshold from all correction conclusions. -/
theorem exists_safe_left_finite_area_correction (Q : CoupledQuantitativeControl G)
    (B : CoupledProxyFamily G) (growth : CoupledProxyGrowth G B)
    (ratios : CoupledSourceRatios G B) (L : CoupledLeftColumns G B growth) :
    ∃ K : ℝ, 0 < K ∧ ∀ (i : ι) (H D : ℝ), 0 < H → 0 ≤ D →
      DifferentiableOn ℂ (B.barrier i) (B.domain i ∩ {w : ℂ | L.column i < w.re}) →
      Integrable (coupledWeightedSource B i (L.column i) H D) ∧
      DifferentiableOn ℂ (fun z => coupledWeightedValue B i H D z -
        (Complex.I / 2) * areaCauchyTransform (coupledWeightedSource B i (L.column i) H D) z)
          (B.domain i ∩ {w : ℂ | L.column i < w.re}) ∧
      Continuous (fun z => (Complex.I / 2) *
        areaCauchyTransform (coupledWeightedSource B i (L.column i) H D) z) ∧
      (∀ z : ℂ, ‖(Complex.I / 2) * areaCauchyTransform
        (coupledWeightedSource B i (L.column i) H D) z‖ ≤
          K * Real.exp (sSup (weightedSourceHeights B i (L.column i) H G.sourcePrecision))) := by
  obtain ⟨C₀, hC₀, hCauchy⟩ := exists_areaCauchyTransform_bound
  let N := (G.sourceCount : ℝ) * G.commonBound
  let K := C₀ * (1 + 4 * A.commonBound) * N + 1
  have hN : 0 ≤ N := mul_nonneg (Nat.cast_nonneg _) G.commonBound_positive.le
  have hK : 0 < K := by
    have hbase : 0 ≤ C₀ * (1 + 4 * A.commonBound) * N :=
      mul_nonneg (mul_nonneg hC₀.le (by linarith [A.commonBound_positive])) hN
    dsimp only [K]
    linarith
  refine ⟨K, hK, ?_⟩
  intro i H D hH hD hbarrier
  let U := B.domain i ∩ {w : ℂ | L.column i < w.re}
  let a := coupledWeightedSource B i (L.column i) H D
  let s := sSup (weightedSourceHeights B i (L.column i) H G.sourcePrecision)
  let M := N * Real.exp s
  have hM : 0 ≤ M := mul_nonneg hN (Real.exp_pos _).le
  have hU : IsOpen U := (B.domain_open i).inter (isOpen_lt continuous_const Complex.continuous_re)
  obtain ⟨hint, hL1⟩ := integrable_coupledWeightedSource_of_finite_area Q B growth ratios L i H D hH hD hbarrier
  have hbound : ∀ᵐ z : ℂ, ‖a z‖ ≤ M := Eventually.of_forall
    (norm_coupledWeightedSource_le_height_on_safe_cut Q B growth ratios L i H D hH hD hbarrier)
  refine ⟨hint, ?_, ?_, ?_⟩
  · apply Hilbert16.Blueprint.Packages.holomorphic_cauchy_correction_proof U hU
      (coupledWeightedValue B i H D) a
      (contDiffOn_coupledWeightedValue_on_cut B i (L.column i) H D hbarrier (L.backstep i))
      hint M hM hbound
    intro z hz
    exact (indicator_of_mem hz (pathDefect (coupledWeightedValue B i H D))).symm
  · exact continuous_const.mul (continuous_areaCauchyTransform hint hM hbound)
  · intro z
    have hconstant : C₀ * (1 + 4 * A.commonBound) * N ≤ K := by dsimp only [K]; linarith
    calc
      _ ≤ ‖areaCauchyTransform a z‖ := by
        rw [norm_mul]
        apply mul_le_of_le_one_left (norm_nonneg _)
        norm_num [norm_div]
      _ ≤ C₀ * (M + ∫ w : ℂ, ‖a w‖) := (hCauchy a M hM hint hbound z).2
      _ ≤ C₀ * (M + (4 * A.commonBound) * N * Real.exp s) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hL1) hC₀.le
      _ = (C₀ * (1 + 4 * A.commonBound) * N) * Real.exp s := by dsimp only [M]; ring
      _ ≤ K * Real.exp s := mul_le_mul_of_nonneg_right hconstant (Real.exp_pos _).le

end Hilbert16.Separation

#print axioms Hilbert16.Separation.norm_coupledWeightedSource_le_height_on_safe_cut
#print axioms Hilbert16.Separation.integrable_coupledWeightedSource_of_finite_area
#print axioms Hilbert16.Separation.exists_safe_left_finite_area_correction
