import Mathlib.Analysis.Complex.AbsMax
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.ComplexCorrectionPackage
import Hilbert16.Separation.Continuity
import Hilbert16.Separation.DefectCorrection
import Hilbert16.Separation.DomainArea
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.RateDefects
import Hilbert16.Separation.StripWeight
import Hilbert16.Separation.WeightedDefects
/-!
Finite-area Cauchy correction followed by the bounded maximum principle.
Holomorphic exponential weights give propagation estimates on admitted
bounded domains, including pullbacks of rectangles by noninjective maps.
Source: §3, lines 1009–1058.
-/

open Set Filter MeasureTheory Hilbert16.Blueprint
open scoped Topology BigOperators

namespace Hilbert16.Separation

/-- A bounded defect on a finite-area domain has a uniformly bounded
continuous Cauchy correction. The constant precedes the domain and source. -/
theorem exists_finite_area_defect_correction :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set ℂ) (f : ℂ → ℂ) (area M : ℝ),
      IsOpen U → ContDiffOn ℝ 1 f U → 0 ≤ area → 0 ≤ M →
      volume U ≤ ENNReal.ofReal area →
      (∀ z ∈ U, ‖pathDefect f z‖ ≤ M) →
      ∃ correction : ℂ → ℂ,
        Continuous correction ∧ DifferentiableOn ℂ (fun z => f z - correction z) U ∧
        ∀ z, ‖correction z‖ ≤ C * (1 + area) * M := by
  obtain ⟨C, hC, hCauchy⟩ := exists_areaCauchyTransform_bound
  refine ⟨C, hC, ?_⟩
  intro U f area M hU hf harea hM hvolume hdefect
  classical
  let a := zeroExtendedPathDefect U f
  have hfinite : volume U < ⊤ := hvolume.trans_lt ENNReal.ofReal_lt_top
  have hmajor : Integrable (U.indicator (fun _ : ℂ => M)) :=
    (integrableOn_const (C := M) hfinite.ne).integrable_indicator hU.measurableSet
  have hbound : ∀ z : ℂ, ‖a z‖ ≤ U.indicator (fun _ : ℂ => M) z := by
    intro z
    by_cases hz : z ∈ U
    · simpa only [a, zeroExtendedPathDefect, indicator_of_mem hz] using hdefect z hz
    · simp only [a, zeroExtendedPathDefect, indicator_of_notMem hz, norm_zero, le_refl]
  have hint : Integrable a := hmajor.mono'
    (aestronglyMeasurable_zeroExtendedPathDefect hU hf) (Eventually.of_forall hbound)
  have hglobal : ∀ᵐ z : ℂ, ‖a z‖ ≤ M := Eventually.of_forall fun z =>
    (hbound z).trans (indicator_le_self' (fun _ _ => hM) z)
  have harea' : (volume U).toReal ≤ area := by
    simpa only [ENNReal.toReal_ofReal harea] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hvolume
  have hL1 : (∫ z : ℂ, ‖a z‖) ≤ area * M := by
    calc
      _ ≤ ∫ z : ℂ, U.indicator (fun _ : ℂ => M) z :=
        integral_mono_ae hint.norm hmajor (Eventually.of_forall hbound)
      _ = (volume U).toReal * M := by
        rw [integral_indicator hU.measurableSet, setIntegral_const, smul_eq_mul, measureReal_def]
      _ ≤ area * M := mul_le_mul_of_nonneg_right harea' hM
  refine ⟨fun z => (Complex.I / 2) * areaCauchyTransform a z,
    continuous_const.mul (continuous_areaCauchyTransform hint hM hglobal), ?_, ?_⟩
  · apply Hilbert16.Blueprint.Packages.holomorphic_cauchy_correction_proof
      U hU f a hf hint M hM hglobal
    intro z hz
    exact (indicator_of_mem hz (pathDefect f)).symm
  · intro z
    calc
      _ ≤ ‖areaCauchyTransform a z‖ := by
        rw [norm_mul]
        apply mul_le_of_le_one_left (norm_nonneg _)
        norm_num [norm_div]
      _ ≤ C * (M + ∫ w : ℂ, ‖a w‖) := (hCauchy a M hM hint hglobal z).2
      _ ≤ C * (M + area * M) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hL1) hC.le
      _ = C * (1 + area) * M := by ring

/-- A bounded-domain maximum estimate for a C1 function with bounded
defect. The factor two accounts for the correction on the frontier and
again at the evaluation point. -/
theorem exists_bounded_domain_defect_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set ℂ) (f : ℂ → ℂ) (area M boundary : ℝ),
      IsOpen U → Bornology.IsBounded U → ContDiffOn ℝ 1 f U →
      ContinuousOn f (closure U) → 0 ≤ area → 0 ≤ M →
      volume U ≤ ENNReal.ofReal area →
      (∀ z ∈ U, ‖pathDefect f z‖ ≤ M) →
      (∀ z ∈ frontier U, ‖f z‖ ≤ boundary) →
      ∀ z ∈ closure U, ‖f z‖ ≤ boundary + 2 * (C * (1 + area) * M) := by
  obtain ⟨C, hC, hcorrection⟩ := exists_finite_area_defect_correction
  refine ⟨C, hC, ?_⟩
  intro U f area M boundary hU hbounded hf hcont harea hM hvolume hdefect hboundary
  obtain ⟨correction, hc, hhol, hnorm⟩ := hcorrection U f area M
    hU hf harea hM hvolume hdefect
  let E := C * (1 + area) * M
  have hg : DiffContOnCl ℂ (fun z => f z - correction z) U :=
    ⟨hhol, hcont.sub hc.continuousOn⟩
  have hfrontier : ∀ z ∈ frontier U, ‖f z - correction z‖ ≤ boundary + E := by
    intro z hz
    exact (norm_sub_le _ _).trans (add_le_add (hboundary z hz) (hnorm z))
  intro z hz
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le hbounded hg hfrontier hz
  calc
    _ = ‖(f z - correction z) + correction z‖ := by rw [sub_add_cancel]
    _ ≤ ‖f z - correction z‖ + ‖correction z‖ := norm_add_le _ _
    _ ≤ (boundary + E) + E := add_le_add hmax (hnorm z)
    _ = _ := by dsimp only [E]; ring

/-- A holomorphic exponential weight pays the source defect before the
bounded maximum principle is applied. No coordinate inverse is used. -/
theorem exists_weighted_bounded_domain_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set ℂ) (f weight : ℂ → ℂ) (area M boundary : ℝ),
      IsOpen U → Bornology.IsBounded U → ContDiffOn ℝ 1 f U →
      ContinuousOn f (closure U) → DiffContOnCl ℂ weight U →
      0 ≤ area → 0 ≤ M → volume U ≤ ENNReal.ofReal area →
      (∀ z ∈ U, ‖Complex.exp (weight z) * pathDefect f z‖ ≤ M) →
      (∀ z ∈ frontier U, ‖f z‖ * Real.exp (weight z).re ≤ boundary) →
      ∀ z ∈ closure U, ‖f z‖ ≤
        (boundary + 2 * (C * (1 + area) * M)) * Real.exp (-(weight z).re) := by
  obtain ⟨C, hC, hbound⟩ := exists_bounded_domain_defect_bound
  refine ⟨C, hC, ?_⟩
  intro U f weight area M boundary hU hbounded hf hcont hw harea hM hvolume hdefect hboundary
  let g := fun z => f z * Complex.exp (weight z)
  have hexp : DifferentiableOn ℂ (fun z => Complex.exp (weight z)) U := hw.1.cexp
  have hg : ContDiffOn ℝ 1 g U :=
    hf.mul ((show ContDiffOn ℂ 1 (fun z => Complex.exp (weight z)) U from
      hexp.contDiffOn hU).restrict_scalars ℝ)
  have hgcont : ContinuousOn g (closure U) :=
    hcont.mul (Complex.continuous_exp.comp_continuousOn hw.2)
  have hgdefect : ∀ z ∈ U, ‖pathDefect g z‖ ≤ M := by
    intro z hz
    have hf' := hf.differentiableOn_one.differentiableAt (hU.mem_nhds hz)
    have hexp' := hexp.differentiableAt (hU.mem_nhds hz)
    dsimp only [g]
    rw [pathDefect_mul hf' (hexp'.hasFDerivAt.restrictScalars ℝ).differentiableAt,
      pathDefect_eq_zero_of_differentiableAt hexp', mul_zero, zero_add]
    exact hdefect z hz
  have hgboundary : ∀ z ∈ frontier U, ‖g z‖ ≤ boundary := by
    intro z hz
    simpa only [g, norm_mul, Complex.norm_exp] using hboundary z hz
  intro z hz
  have h := hbound U g area M boundary hU hbounded hg hgcont harea hM hvolume hgdefect hgboundary z hz
  simp only [g, norm_mul, Complex.norm_exp] at h
  have hcancel := mul_le_mul_of_nonneg_right h (Real.exp_pos (-(weight z).re)).le
  simpa only [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] using hcancel

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The actual source sum obeys the paid defect bound on any admitted
subdomain. Individual source representatives need no measurability field. -/
theorem norm_weighted_proxy_defect_le_source_count (Q : CoupledQuantitativeControl G)
    (B : CoupledProxyFamily G) {i : ι} {U : Set ℂ} {weight : ℂ → ℂ} {M : ℝ}
    (hM : 0 ≤ M)
    (hadmit : U ⊆ B.domain i ∩ {w : ℂ | (A.test i).workingAnchor - R.backstep < w.re})
    (hsource : ∀ sign z, z ∈ U →
      z ∈ coupledDomain (B.narrowing i).geometry sign p →
      ∀ q : Fin (G.packet i sign).sourceCount,
        ‖Complex.exp (weight z) * ((G.packet i sign).source q).value z‖ ≤ M)
    {z : ℂ} (hz : z ∈ U) :
    ‖Complex.exp (weight z) * pathDefect (B.value i) z‖ ≤ (G.sourceCount : ℝ) * M := by
  classical
  obtain ⟨sign, hsign⟩ := (hadmit hz).1
  rw [pathDefect_proxyValue Q B (hadmit hz).1,
    show pathDefect (fullCoupledValue G i) z =
      ∑ q, ((G.packet i sign).source q).value z from
        fullCoupledValue_exact_defect Q ((B.narrowing i).coupled_subset sign hsign)
          ⟨(hadmit hz).2.le, B.far.packet_ready i z.re (B.ready i z (hadmit hz).1)⟩,
    Finset.mul_sum]
  calc
    _ ≤ ∑ q, ‖Complex.exp (weight z) * ((G.packet i sign).source q).value z‖ := norm_sum_le _ _
    _ ≤ ∑ _q : Fin (G.packet i sign).sourceCount, M :=
      Finset.sum_le_sum fun q _ => hsource sign z hz hsign q
    _ = ((G.packet i sign).sourceCount : ℝ) * M := by simp
    _ ≤ (G.sourceCount : ℝ) * M := mul_le_mul_of_nonneg_right
      (by exact_mod_cast G.source_count i sign) hM

/-- Common finite angular area makes the transfer constant independent
of every admitted bounded subdomain, weight and member. Admission, paid
source bounds and weighted frontier bounds remain explicit hypotheses. -/
theorem exists_bounded_proxy_weighted_transfer (Q : CoupledQuantitativeControl G)
    (B : CoupledProxyFamily G) :
    ∃ K : ℝ, 0 < K ∧ ∀ (i : ι) (U : Set ℂ) (weight : ℂ → ℂ) (M boundary : ℝ),
      IsOpen U → Bornology.IsBounded U →
      U ⊆ B.domain i ∩ {w : ℂ | (A.test i).workingAnchor - R.backstep < w.re} →
      (∀ z ∈ closure U, B.far.threshold.Ready (A.test i).path z.re) →
      DiffContOnCl ℂ weight U → 0 ≤ M →
      (∀ sign z, z ∈ U → z ∈ coupledDomain (B.narrowing i).geometry sign p →
        ∀ q : Fin (G.packet i sign).sourceCount,
          ‖Complex.exp (weight z) * ((G.packet i sign).source q).value z‖ ≤ M) →
      (∀ z ∈ frontier U, ‖B.value i z‖ * Real.exp (weight z).re ≤ boundary) →
      ∀ z ∈ closure U, ‖B.value i z‖ ≤
        (boundary + K * M) * Real.exp (-(weight z).re) := by
  obtain ⟨C₀, hC₀, htransfer⟩ := exists_weighted_bounded_domain_bound
  let K := 2 * (C₀ * (1 + 4 * A.commonBound) * (G.sourceCount : ℝ)) + 1
  have hK : 0 < K := by
    have hnonneg : 0 ≤ C₀ * (1 + 4 * A.commonBound) * (G.sourceCount : ℝ) :=
      mul_nonneg (mul_nonneg hC₀.le (by linarith [A.commonBound_positive])) (Nat.cast_nonneg _)
    dsimp only [K]
    linarith
  refine ⟨K, hK, ?_⟩
  intro i U weight M boundary hU hbounded hadmit hcready hw hM hsource hboundary z hz
  have harea : volume U ≤ ENNReal.ofReal (4 * A.commonBound) :=
    (measure_mono (hadmit.trans inter_subset_left)).trans (volume_proxy_domain_le B i)
  have hcwin : closure U ⊆ {w : ℂ | (A.test i).workingAnchor - R.backstep ≤ w.re} :=
    closure_minimal (fun w hw => show (A.test i).workingAnchor - R.backstep ≤ w.re from
      le_of_lt (hadmit hw).2) (isClosed_le continuous_const Complex.continuous_re)
  have h := htransfer U (B.value i) weight (4 * A.commonBound)
    ((G.sourceCount : ℝ) * M) boundary hU hbounded ((B.value_smooth i).mono hadmit)
    ((B.value_continuous i).mono fun w hw =>
      ⟨closure_mono (hadmit.trans inter_subset_left) hw, hcwin hw, hcready w hw⟩) hw
    (mul_nonneg (by norm_num) A.commonBound_positive.le)
    (mul_nonneg (Nat.cast_nonneg _) hM) harea
    (fun _ hz => norm_weighted_proxy_defect_le_source_count Q B hM hadmit hsource hz)
    hboundary z hz
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  refine add_le_add le_rfl ?_
  dsimp only [K]
  nlinarith only [hM]

/-- A pulled-back hyperbolic-sine rectangle weight gives a positive
fraction of its amplitude one unit past its left edge. The coordinate
may be noninjective; all source and frontier conditions concern its
actual pullback domain. -/
theorem exists_bounded_proxy_rectangle_transfer (Q : CoupledQuantitativeControl G)
    (B : CoupledProxyFamily G) :
    ∃ K : ℝ, 0 < K ∧ ∀ (i : ι) (U : Set ℂ) (φ : ℂ → ℂ)
      (κ left amplitude θ M boundary : ℝ),
      IsOpen U → Bornology.IsBounded U →
      U ⊆ B.domain i ∩ {w : ℂ | (A.test i).workingAnchor - R.backstep < w.re} →
      (∀ z ∈ closure U, B.far.threshold.Ready (A.test i).path z.re) →
      DiffContOnCl ℂ φ U → 0 < κ → 0 ≤ amplitude → θ < Real.pi / 2 →
      0 ≤ M → 0 ≤ boundary →
      (∀ sign z, z ∈ U → z ∈ coupledDomain (B.narrowing i).geometry sign p →
        ∀ q : Fin (G.packet i sign).sourceCount,
          ‖Complex.exp (stripWeight κ left amplitude (φ z)) *
            ((G.packet i sign).source q).value z‖ ≤ M) →
      (∀ z ∈ frontier U, ‖B.value i z‖ *
        Real.exp (stripWeight κ left amplitude (φ z)).re ≤ boundary) →
      ∀ z ∈ closure U, (φ z).re = left + 1 → |κ * (φ z).im| ≤ θ →
        ‖B.value i z‖ ≤ (boundary + K * M) *
          Real.exp (-(amplitude * Real.sinh κ * Real.cos θ)) := by
  obtain ⟨K, hK, htransfer⟩ := exists_bounded_proxy_weighted_transfer Q B
  refine ⟨K, hK, ?_⟩
  intro i U φ κ left amplitude θ M boundary hU hbounded hadmit hcready hφ
    hκ hA hθ hM hboundary hsource hfrontier z hz hx hy
  have hstrip : Differentiable ℂ (stripWeight κ left amplitude) :=
    fun w => (analyticAt_stripWeight κ left amplitude w).differentiableAt
  have hw : DiffContOnCl ℂ (fun w => stripWeight κ left amplitude (φ w)) U :=
    ⟨fun w hw => DifferentiableAt.comp_differentiableWithinAt
      (f := φ) (g := stripWeight κ left amplitude) w (hstrip (φ w)) (hφ.1 w hw),
      hstrip.continuous.comp_continuousOn hφ.2⟩
  have hweight := (stripWeight_re_target_lower hκ hA hθ hx hy).1
  exact (htransfer i U (fun w => stripWeight κ left amplitude (φ w)) M boundary
    hU hbounded hadmit hcready hw hM hsource hfrontier z hz).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hweight))
        (add_nonneg hboundary (mul_nonneg hK.le hM)))

end Hilbert16.Separation

#print axioms Hilbert16.Separation.exists_finite_area_defect_correction
#print axioms Hilbert16.Separation.exists_bounded_domain_defect_bound
#print axioms Hilbert16.Separation.exists_weighted_bounded_domain_bound
#print axioms Hilbert16.Separation.norm_weighted_proxy_defect_le_source_count
#print axioms Hilbert16.Separation.exists_bounded_proxy_weighted_transfer
#print axioms Hilbert16.Separation.exists_bounded_proxy_rectangle_transfer
