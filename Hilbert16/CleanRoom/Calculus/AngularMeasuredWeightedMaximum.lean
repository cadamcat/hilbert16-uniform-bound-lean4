import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularMeasuredRectanglePayment
import Hilbert16.CleanRoom.Calculus.NumberWeightedPrecision
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.ComplexCorrectionPackage
import Hilbert16.Separation.Continuity
import Hilbert16.Separation.DomainArea
import Hilbert16.Separation.FixedCutEstimate
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.NonnegativeScale
import Hilbert16.Separation.RateDefects
import Hilbert16.Separation.WeightedCorrection
import Hilbert16.Separation.WeightedDefects
import Hilbert16.Separation.WeightedGrowth
import Hilbert16.Separation.WeightedHeights
/-! # The weighted maximum with measured source heights

The anti-Cauchy–Riemann defect on the full cut has finite area. A
height bound for the weight against each actual source gives a
correction with a common constant, independent of the weight and the
individual decay numbers. Source: 03-separation.tex:807–899,1396–1407.
-/

set_option autoImplicit false

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology BigOperators

namespace Hilbert16.CleanRoom

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

set_option maxHeartbeats 6000000 in
/-- The measured source heights and the left column control the weighted maximum. -/
theorem exists_measured_weighted_maximum (Q : CoupledQuantitativeControl G)
    (B : CoupledProxyFamily G) (growth : CoupledProxyGrowth G B)
    (L : CoupledLeftColumns G B growth) (preliminary : PreliminaryCoupledDecay G B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (i : ι) (H height : ℝ), 0 ≤ H → 0 ≤ height →
      (∀ sign (q : Fin (G.packet i sign).sourceCount) z,
        z ∈ coupledDomain (B.narrowing i).geometry sign p → L.column i < z.re →
        ((G.packet i sign).source q).value z ≠ 0 →
        H * B.x i z - ((G.packet i sign).source q).precision / 2 *
          ((G.packet i sign).source q).cost z ≤ height) →
      ∀ z, z ∈ B.domain i → L.column i < z.re →
        ‖B.value i z‖ ≤ Real.exp (K + growth.constant * (B.scale i p z).re +
          max (H * sSup (leftProxyHeights B i (L.column i))) height - H * B.x i z) := by
  obtain ⟨C₀, hC₀, hCauchy⟩ := exists_areaCauchyTransform_bound
  let N := (G.sourceCount : ℝ) * G.commonBound
  let bound := C₀ * (1 + 4 * A.commonBound) * N
  have hN : 0 ≤ N := mul_nonneg (Nat.cast_nonneg _) G.commonBound_positive.le
  have bound0 : 0 ≤ bound := mul_nonneg (mul_nonneg hC₀.le (by linarith [A.commonBound_positive])) hN
  let K := Real.log (1 + 2 * bound)
  have K0 : 0 ≤ K := Real.log_nonneg (by linarith)
  refine ⟨K, K0, ?_⟩
  intro i H height hH height0 payment
  let U := B.domain i ∩ {w : ℂ | L.column i < w.re}
  let defect := coupledWeightedSource B i (L.column i) H growth.constant
  let M := N * Real.exp height
  have hM : 0 ≤ M := mul_nonneg hN (Real.exp_pos _).le
  have hU : IsOpen U := (B.domain_open i).inter (isOpen_lt continuous_const Complex.continuous_re)
  have hbarrier := L.barrier_regular i
  have hdefect (z : ℂ) : ‖defect z‖ ≤ U.indicator (fun _ : ℂ => M) z := by
    classical
    by_cases hz : z ∈ U
    · have hscale := proxy_scale_re_nonneg_on_cut_closure B growth L i (subset_closure hz)
      obtain ⟨sign, hsign⟩ := hz.1
      have hterm (q : Fin (G.packet i sign).sourceCount) :
          ‖coupledGauge B i H growth.constant z * ((G.packet i sign).source q).value z‖ ≤
            G.commonBound * Real.exp height := by
        let w (a : ℂ) := (H : ℂ) * B.barrier i a -
          (growth.constant : ℂ) * B.scale i p a - (height : ℂ)
        have hpayment (active : ((G.packet i sign).source q).value z ≠ 0) :
            (w z).re ≤ ((G.packet i sign).source q).precision / 2 * ((G.packet i sign).source q).cost z := by
          have h := payment sign q z hsign hz.2 active
          have hd := mul_nonneg growth.constant_positive.le hscale
          simp only [w, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, CoupledProxyFamily.x] at h ⊢
          linarith only [h, hd]
        have hlocal := norm_exp_weight_mul_proxy_source_le_of_local_payment (weight := w) B hsign hpayment
        have eq : coupledGauge B i H growth.constant z = Complex.exp (w z) * Complex.exp (height : ℂ) := by
          rw [← Complex.exp_add]
          unfold coupledGauge w
          rw [sub_add_cancel]
        rw [eq, mul_right_comm, norm_mul, Complex.norm_exp, Complex.ofReal_re]
        exact mul_le_mul_of_nonneg_right hlocal (Real.exp_pos _).le
      rw [indicator_of_mem hz]
      change ‖(B.domain i ∩ {w | L.column i < w.re}).indicator
        (pathDefect (coupledWeightedValue B i H growth.constant)) z‖ ≤ M
      have hzCut : z ∈ B.domain i ∩ {w | L.column i < w.re} := hz
      rw [indicator_of_mem hzCut]
      rw [pathDefect_coupledWeightedValue_at B H growth.constant hz.1 (lt_of_le_of_lt (L.backstep i) hz.2)
          (hbarrier.1.differentiableAt (hU.mem_nhds hz)), pathDefect_proxyValue Q B hz.1,
        show pathDefect (fullCoupledValue G i) z = ∑ q, ((G.packet i sign).source q).value z from
          fullCoupledValue_exact_defect Q ((B.narrowing i).coupled_subset sign hsign)
            ⟨(L.backstep i).trans hz.2.le, B.far.packet_ready i z.re (B.ready i z hz.1)⟩,
        Finset.mul_sum]
      calc
        _ ≤ ∑ q, ‖coupledGauge B i H growth.constant z * ((G.packet i sign).source q).value z‖ := norm_sum_le _ _
        _ ≤ ∑ _q : Fin (G.packet i sign).sourceCount, G.commonBound * Real.exp height :=
          Finset.sum_le_sum fun q _ => hterm q
        _ ≤ M := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, M, N]
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast G.source_count i sign)
            (mul_nonneg G.commonBound_positive.le (Real.exp_pos _).le)
    · rw [indicator_of_notMem hz]
      change ‖(B.domain i ∩ {w | L.column i < w.re}).indicator
        (pathDefect (coupledWeightedValue B i H growth.constant)) z‖ ≤ 0
      have hzCut : z ∉ B.domain i ∩ {w | L.column i < w.re} := hz
      rw [indicator_of_notMem hzCut, norm_zero]
  have hmajor : Integrable (U.indicator (fun _ : ℂ => M)) :=
    (integrableOn_const (C := M) (volume_proxy_cut_lt_top B i (L.column i)).ne).integrable_indicator hU.measurableSet
  have hint : Integrable defect := hmajor.mono'
    (aestronglyMeasurable_coupledWeightedSource_on_cut B i _ H growth.constant hbarrier.1 (L.backstep i))
    (Eventually.of_forall hdefect)
  have hbounded : ∀ᵐ z : ℂ, ‖defect z‖ ≤ M := Eventually.of_forall fun z =>
    (hdefect z).trans (indicator_le_self' (fun _ _ => hM) z)
  have harea : (volume U).toReal ≤ 4 * A.commonBound := by
    have hvolume : volume U ≤ ENNReal.ofReal (4 * A.commonBound) :=
      (measure_mono inter_subset_left).trans (volume_proxy_domain_le B i)
    simpa only [ENNReal.toReal_ofReal (show 0 ≤ 4 * A.commonBound from mul_nonneg (by norm_num) A.commonBound_positive.le)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hvolume
  have hL1 : ∫ z : ℂ, ‖defect z‖ ≤ M * (4 * A.commonBound) := by
    calc
      _ ≤ ∫ z : ℂ, U.indicator (fun _ : ℂ => M) z :=
        integral_mono_ae hint.norm hmajor (Eventually.of_forall hdefect)
      _ = M * (volume U).toReal := by
        rw [integral_indicator hU.measurableSet, setIntegral_const, smul_eq_mul, measureReal_def, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left harea hM
  let correction (z : ℂ) := (Complex.I / 2) * areaCauchyTransform defect z
  have correctionBound (z : ℂ) : ‖correction z‖ ≤ bound * Real.exp height := by
    calc
      _ ≤ ‖areaCauchyTransform defect z‖ := by
        rw [norm_mul]
        apply mul_le_of_le_one_left (norm_nonneg _)
        norm_num [norm_div]
      _ ≤ C₀ * (M + ∫ w : ℂ, ‖defect w‖) := (hCauchy defect M hM hint hbounded z).2
      _ ≤ C₀ * (M + M * (4 * A.commonBound)) := mul_le_mul_of_nonneg_left (add_le_add le_rfl hL1) hC₀.le
      _ = _ := by dsimp only [M, bound]; ring
  let g (z : ℂ) := coupledWeightedValue B i H growth.constant z - correction z
  have hhol : DifferentiableOn ℂ g U := by
    apply Hilbert16.Blueprint.Packages.holomorphic_cauchy_correction_proof U hU
      (coupledWeightedValue B i H growth.constant) defect
      (contDiffOn_coupledWeightedValue_on_cut B i (L.column i) H growth.constant hbarrier.1 (L.backstep i))
      hint M hM hbounded
    intro z hz
    exact (indicator_of_mem hz (pathDefect (coupledWeightedValue B i H growth.constant))).symm
  have hscale : ContinuousOn (B.scale i p) (closure U) :=
    (B.scale_holomorphic i p le_rfl).continuousOn.mono (closure_mono inter_subset_left)
  have hweighted : ContinuousOn (coupledWeightedValue B i H growth.constant) (closure U) :=
    ((B.value_continuous i).mono (B.cut_closure_window i (L.backstep i)
      fun u hu => growth.proxy_ready i u (L.ready_forward i u hu))).mul
      (Complex.continuous_exp.comp_continuousOn
        ((hbarrier.2.const_mul (H : ℂ)).sub (hscale.const_mul (growth.constant : ℂ))))
  have hg : DiffContOnCl ℂ g U :=
    ⟨hhol, hweighted.sub (continuous_const.mul (continuous_areaCauchyTransform hint hM hbounded)).continuousOn⟩
  intro z hz hleft
  have hmax := norm_coupledWeightedValue_le_boundary_add_correction B growth L preliminary
    i H hH hg (mul_nonneg bound0 (Real.exp_pos _).le)
    (fun w _ => by simpa only [g, sub_sub_cancel] using correctionBound w) ⟨hz, hleft⟩
  have habsorbed := hmax.trans (exp_add_twice_mul_exp_le bound
    (H * sSup (leftProxyHeights B i (L.column i))) height bound0)
  change ‖B.value i z * coupledGauge B i H growth.constant z‖ ≤ _ at habsorbed
  rw [norm_mul, norm_coupledGauge] at habsorbed
  apply (mul_le_mul_iff_left₀ (Real.exp_pos (H * B.x i z - growth.constant * (B.scale i p z).re))).mp
  rw [mul_comm (Real.exp _), mul_comm (Real.exp _), ← Real.exp_add]
  convert habsorbed using 1
  dsimp only [K]
  congr 1
  ring

#print axioms exists_measured_weighted_maximum

/-- A measured cost comparison on sources at least as high as the left
column gives the same gain as the weighted maximum. -/
theorem exists_measured_value_bound_of_source_ratio
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    (growth : CoupledProxyGrowth G B) (L : CoupledLeftColumns G B growth)
    (preliminary : PreliminaryCoupledDecay G B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (i : ι) (H ρ : ℝ) (a : ℂ), 0 ≤ H → 0 ≤ ρ →
      a ∈ B.domain i → L.column i < a.re →
      sSup (leftProxyHeights B i (L.column i)) ≤ ρ * B.x i a →
      (∀ sign (q : Fin (G.packet i sign).sourceCount) z,
        z ∈ coupledDomain (B.narrowing i).geometry sign p → L.column i < z.re →
        ((G.packet i sign).source q).value z ≠ 0 → ρ * B.x i a ≤ B.x i z →
        H * B.x i z ≤ ((G.packet i sign).source q).precision / 2 *
          ((G.packet i sign).source q).cost z) →
      ‖B.value i a‖ ≤ Real.exp (K + growth.constant * (B.scale i p a).re -
        (1 - ρ) * H * B.x i a) := by
  obtain ⟨K, hK, bound⟩ := exists_measured_weighted_maximum Q B growth L preliminary
  refine ⟨K, hK, ?_⟩
  intro i H ρ a hH hρ ha hleft hleftHeight pay
  let height := H * (ρ * B.x i a)
  have height0 : 0 ≤ height := mul_nonneg hH (mul_nonneg hρ (B.positive i a ha).le)
  have hheight : H * sSup (leftProxyHeights B i (L.column i)) ≤ height :=
    mul_le_mul_of_nonneg_left hleftHeight hH
  have payment sign (q : Fin (G.packet i sign).sourceCount) z
      (hz : z ∈ coupledDomain (B.narrowing i).geometry sign p) (hcolumn : L.column i < z.re)
      (active : ((G.packet i sign).source q).value z ≠ 0) :
      H * B.x i z - ((G.packet i sign).source q).precision / 2 *
        ((G.packet i sign).source q).cost z ≤ height := by
    rcases le_total (ρ * B.x i a) (B.x i z) with higher | lower
    · exact (sub_nonpos.mpr (pay sign q z hz hcolumn active higher)).trans height0
    · have hcost := proxy_source_cost_positive B hz active
      have spare : 0 ≤ ((G.packet i sign).source q).precision / 2 *
          ((G.packet i sign).source q).cost z :=
        mul_nonneg (div_nonneg ((G.packet i sign).source q).precision_positive.le two_pos.le) hcost.le
      exact (sub_le_self _ spare).trans (mul_le_mul_of_nonneg_left lower hH)
  apply (bound i H height hH height0 payment a ha hleft).trans_eq
  rw [max_eq_right hheight]
  congr 1
  dsimp only [height]
  ring

#print axioms exists_measured_value_bound_of_source_ratio

end Hilbert16.CleanRoom
