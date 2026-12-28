import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.RootTargets.RootGeometry
import Hilbert16.Separation.AngularClosure
import Hilbert16.Separation.BarrierDerivative
import Hilbert16.Separation.BiasCorrections
import Hilbert16.Separation.CutoffFringe
import Hilbert16.Separation.FinalDerivative
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.InwardBias
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.OuterDerivativeThreshold
import Hilbert16.Separation.OuterPhase
import Hilbert16.Separation.Pending.FirstBandBarrierFormula
import Hilbert16.Separation.Pending.FirstBandDerivativeAlgebra
import Hilbert16.Separation.Pending.FirstBandLogAnalytic
import Hilbert16.Separation.Pending.HolomorphicSpeed
import Hilbert16.Separation.Pending.LaterScaleSpeeds
import Hilbert16.Separation.RateDefects
import Hilbert16.Separation.RootNarrowing
import Hilbert16.Separation.TerminalBarrier
/-!
At the first band the actual rates are holomorphic: the first-band
backgrounds are actual holomorphic roots, so the determination logarithms and
scales are holomorphic, the rate defects vanish and the Cauchy correction is
zero. The corrected barrier is then the biased determination barrier, and its
vertical derivative across the outer zero collar follows from the angular
speeds of the determinations.
Source: 03-separation.tex:117–120, 321–433; 02-flags.tex:355–360, 389–404,
510–553, 636–697.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- At a first-band point of an outer vertical slice, at or above the good
contour and below the side, the actual inward barrier has a signed vertical
derivative of definite sign and of size at most twice the leading scale times
its speed. -/
theorem firstBand_inwardBarrier_slice_derivative {G : CoupledFamily A E p ell}
    (Q : CoupledQuantitativeControl G) (hp : p.val = 0) {i : ι} {sign : Bool}
    {ub u t cutFloor : ℝ} {bias : ℂ → ℂ} (hfloor : 0 ≤ cutFloor)
    (hbiasAnalytic : AnalyticOnNhd ℂ bias {z : ℂ | -1 < z.re})
    (hbiasSmall : ∀ z : ℂ, cutFloor ≤ z.re → ‖bias z‖ ≤ 1)
    (hcommon : (A.test i).geometry.commonStart < u) (hlate : cutFloor + 1 ≤ u)
    (herror : (A.test i).geometry.error.value u ≤ 1 / 16)
    (hrate : 2 * (A.test i).geometry.epsilon p ≤ (A.test i).path.rate p u)
    (hspeed : 64 ≤ (A.test i).path.rate p u)
    (hlog : 18 ≤ (A.test i).path.referenceLog p u)
    (hgap : ∀ r, p < r → 64 * (|Q.sideWeight| + 1) * (m + 1) ≤
      (A.test i).path.referenceLog p u - (A.test i).path.referenceLog r u)
    (ht : ((A.test i).geometry.room sign p).good u ≤ t)
    (hts : t < ((A.test i).geometry.room sign p).side u) :
    ∃ X : ℂ, HasDerivAt
        (fun s : ℝ => (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
          (A.test i).geometry.sidePower (atHeight sign u s)).re)
        (-lateralSign sign * X.im) t ∧
      0 < lateralSign sign * X.im ∧
      ‖X‖ ≤ 2 * Real.exp ((A.test i).path.referenceLog p u + 1) * (A.test i).path.rate p u := by
  classical
  have hu : ((A.test i).geometry.room sign p).start < u := by rwa [(A.test i).geometry.common_start]
  have horder := ((A.test i).geometry.room sign p).ordered u hu
  have hcollar := ((A.test i).geometry.room sign p).collar_positive u hu
  have hgoodPos := (((A.test i).geometry.room sign p).collar_small u hu).1
  have hside := ((A.test i).geometry.room sign p).side_positive u hu
  have hzre : (atHeight sign u t).re = u := atHeight_re sign u t
  have hz : (atHeight sign u t) ∈ ((A.test i).geometry.room sign p).domain :=
    (atHeight_mem_band_iff _ _ _).mpr ⟨hu, by linarith, by linarith⟩
  -- the bias and its derivative
  have hzhalf : (atHeight sign u t) ∈ {w : ℂ | -1 < w.re} := by
    simp only [mem_ofPred_eq, hzre]
    linarith
  have hbias := (hbiasAnalytic (atHeight sign u t) hzhalf).differentiableAt.hasDerivAt
  have hbiasNorm : ‖bias (atHeight sign u t)‖ ≤ 1 := hbiasSmall (atHeight sign u t) (by rw [hzre]; linarith)
  have hbiasDeriv : ‖deriv bias (atHeight sign u t)‖ ≤ 2 :=
    norm_deriv_bias_le_two hfloor hbiasAnalytic hbiasSmall (by rw [hzre]; exact hlate)
  -- the leading logarithm
  have hreal := (abs_le.mp ((A.test i).geometry.angular_real sign p p (atHeight sign u t) le_rfl hz)).1
  rw [hzre] at hreal
  have herr1 : (A.test i).geometry.error.value u < 1 := lt_of_le_of_lt herror (by norm_num)
  have hLre : 17 ≤ (((A.test i).geometry.determination sign p).logarithm p (atHeight sign u t)).re := by linarith
  have hLreUpper : (((A.test i).geometry.determination sign p).logarithm p (atHeight sign u t)).re ≤ (A.test i).path.referenceLog p u + 1 := by
    have h := (abs_le.mp ((A.test i).geometry.angular_real sign p p (atHeight sign u t) le_rfl hz)).2
    rw [hzre] at h
    linarith
  -- the actual barrier agrees with the terminal model near the slice point
  have hpiece : ∀ w ∈ ((A.test i).geometry.room sign p).domain, w ∈ coupledInterior (A.test i).geometry sign p p :=
    fun w hw => ⟨hw, fun h => absurd h (by omega), fun h => absurd h (lt_irrefl p)⟩
  have hclip : (atHeight sign u t) ∈ coupledDomain (rootClippedGeometry (A.test i).geometry) sign p := by
    apply mem_rootClipped_coupledDomain_of_nonneg_below_outer_side (A.test i).geometry sign p
      (by rw [hzre]; exact hcommon)
    · rw [signedHeight_atHeight]; linarith
    · rw [signedHeight_atHeight, hzre]; exact hts
  have hopen : IsOpen (((A.test i).geometry.room sign p).domain ∩
      coupledDomain (rootClippedGeometry (A.test i).geometry) sign p) :=
    (bandRoom_domain_isOpen _).inter
      (Hilbert16.RootTargets.isOpen_coupledDomain_root (rootClippedGeometry (A.test i).geometry) sign hp)
  have heq : inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight (A.test i).geometry.sidePower =ᶠ[𝓝 (atHeight sign u t)]
      terminalInwardBarrier G i sign ub (A.test i).geometry.sideWeight (A.test i).geometry.sidePower bias := by
    filter_upwards [hopen.mem_nhds ⟨hz, hclip⟩] with w hw
    exact (terminalInwardBarrier_eq_on_outer_piece Q (hpiece w hw.1) hw.2).symm
  have hd := (hasDerivAt_terminalInwardBarrier_firstBand (ub := ub) (W := (A.test i).geometry.sideWeight) (K := (A.test i).geometry.sidePower) Q hp hz
    hbias (by linarith) hbiasNorm).congr_of_eventuallyEq heq
  refine ⟨_, hasDerivAt_re_atHeight sign u t hd, ?_⟩
  -- the derivative estimate
  have hspeedAt (r : Fin m) (hr : p ≤ r) :
      ‖deriv (((A.test i).geometry.determination sign p).logarithm r) (atHeight sign u t) - ((A.test i).path.rate r u : ℂ)‖ ≤
        2 * (A.test i).geometry.error.value u * (A.test i).path.rate r u := by
    have h := norm_deriv_logarithm_sub_rate_le (A.test i).geometry hr hz
      (firstBand_logarithm_analyticAt (E i) sign hp hz r).differentiableAt
    rwa [hzre] at h
  have hrateNonneg (r : Fin m) : 0 ≤ (A.test i).path.rate r u :=
    ((A.test i).geometry.rates_positive sign r u (by rwa [(A.test i).geometry.common_start])).le
  have hD : ‖deriv (((A.test i).geometry.determination sign p).logarithm p) (atHeight sign u t) - ((A.test i).path.rate p u : ℂ)‖ ≤
      (A.test i).path.rate p u / 8 := by
    have h := hspeedAt p le_rfl
    nlinarith [hrateNonneg p, (A.test i).geometry.error.nonnegative u]
  have hlift : 16 ≤ (subtractiveLogLift (((A.test i).geometry.determination sign p).logarithm p (atHeight sign u t)) (bias (atHeight sign u t))).re := by
    have hrelative : ‖bias (atHeight sign u t)‖ / Real.exp (((A.test i).geometry.determination sign p).logarithm p (atHeight sign u t)).re ≤ (1 : ℝ) / 2 := by
      rw [div_le_iff₀ (Real.exp_pos _)]
      linarith [Real.add_one_le_exp (((A.test i).geometry.determination sign p).logarithm p (atHeight sign u t)).re]
    have hclose : ‖subtractiveLogLift (((A.test i).geometry.determination sign p).logarithm p (atHeight sign u t)) (bias (atHeight sign u t)) - ((A.test i).geometry.determination sign p).logarithm p (atHeight sign u t)‖ ≤ 1 := by
      apply (subtractiveLogLift_properties hrelative).2.trans
      rw [div_le_one (Real.exp_pos _)]
      linarith [Real.add_one_le_exp (((A.test i).geometry.determination sign p).logarithm p (atHeight sign u t)).re]
    have h := (abs_le.mp ((Complex.abs_re_le_norm _).trans hclose)).1
    simp only [Complex.sub_re] at h
    linarith
  have hΦ := norm_powerBarrierDerivativeFactor_sub_one_le
    (by linarith [(A.test i).geometry.sidePower_lower] : 1 ≤ (A.test i).geometry.sidePower) (A.test i).geometry.sidePower_upper hlift
  have hW0 : 0 ≤ (A.test i).geometry.sideWeight := (A.test i).geometry.sideWeight_positive.le
  have hWle : (A.test i).geometry.sideWeight ≤ |Q.sideWeight| := (Q.side_weight_bound i).trans (le_abs_self _)
  have hS := later_scale_speed_sum_le (A.test i).geometry hz (by rwa [hzre]) hW0
    (G0 := 64 * (|Q.sideWeight| + 1) * (m + 1))
    (by gcongr)
    (fun r hr => by rw [hzre]; exact hgap r hr)
    (fun r => deriv (((A.test i).geometry.determination sign p).logarithm r) (atHeight sign u t))
    (fun r hr => by
      have h := hspeedAt r hr.le
      have hnorm := norm_sub_norm_le (deriv (((A.test i).geometry.determination sign p).logarithm r) (atHeight sign u t)) ((A.test i).path.rate r u : ℂ)
      rw [Complex.norm_real, Real.norm_of_nonneg (hrateNonneg r)] at hnorm
      rw [hzre]
      nlinarith [hrateNonneg r, (A.test i).geometry.error.nonnegative u])
  rw [hzre] at hS
  have hZnorm : ‖((A.test i).geometry.determination sign p).scale p (atHeight sign u t)‖ = Real.exp (((A.test i).geometry.determination sign p).logarithm p (atHeight sign u t)).re := by
    simp only [BandDetermination.scale, Complex.norm_exp]
  have hZone : 1 ≤ ‖((A.test i).geometry.determination sign p).scale p (atHeight sign u t)‖ := by
    rw [hZnorm]; exact Real.one_le_exp (by linarith)
  have hZ := signed_scale_im_ge_half_norm_of_ge_good (A.test i).geometry hu ⟨ht, by linarith⟩ herr1 hrate
  have halg := signed_im_dominated_barrier_derivative sign (hrateNonneg p) hZ hD hΦ hbiasDeriv
    hW0 hS (by
      calc (64 : ℝ) = 64 * 1 := by ring
        _ ≤ _ := mul_le_mul hspeed hZone zero_le_one (hrateNonneg p))
  refine ⟨halg.1, halg.2.trans ?_⟩
  rw [hZnorm]
  have hexp := Real.exp_le_exp.mpr hLreUpper
  calc 2 * (A.test i).path.rate p u *
        Real.exp (((A.test i).geometry.determination sign p).logarithm p (atHeight sign u t)).re
      ≤ 2 * (A.test i).path.rate p u * Real.exp ((A.test i).path.referenceLog p u + 1) :=
        mul_le_mul_of_nonneg_left hexp (by linarith [hrateNonneg p])
    _ = 2 * Real.exp ((A.test i).path.referenceLog p u + 1) * (A.test i).path.rate p u := by ring

/-- Vertical-slice derivative control of `inwardBiasedCoupledBarrier` across
`Ioo ((room sign p).good u) ((room sign p).side u)` at the first band, when it
is not the final retained index: negative vertical derivative at zeros
(transversality) and vertical derivative magnitude bounded by
`M * exp (referenceLog p u + 1) * rate p u`.
Source: 03-separation.tex:117–120, 413–433; 02-flags.tex:355–360, 389–404,
510–553, 636–697. -/
theorem exists_firstBand_inwardBiasedCoupledBarrier_vertical_deriv_control
    (G : CoupledFamily A E p ell) (Q : CoupledQuantitativeControl G)
    (hp : p.val = 0) (_hnonfinal : p.val + 1 < m)
    (base : CoupledFarThreshold G) (bias : ℂ → ℂ) (cutFloor : ℝ)
    (hfloor : 0 ≤ cutFloor)
    (hbiasAnalytic : AnalyticOnNhd ℂ bias {z : ℂ | -1 < z.re})
    (_hbiasLimit : Tendsto bias (comap Complex.re atTop) (𝓝 0))
    (hbiasSmall : ∀ z : ℂ, cutFloor ≤ z.re → ‖bias z‖ ≤ 1) :
    ∃ (derivativeFar : CoupledFarThreshold G) (M : ℝ), 0 < M ∧
      (∀ i u, derivativeFar.threshold.Ready (A.test i).path u →
        base.threshold.Ready (A.test i).path u) ∧
      ∀ i (ub : ℝ), cutFloor ≤ ub →
        (∀ u, ub ≤ u → derivativeFar.threshold.Ready (A.test i).path u) →
        ∀ sign u, (A.test i).geometry.commonStart < u → ub < u →
        ∀ v ∈ Ioo (((A.test i).geometry.room sign p).good u)
          (((A.test i).geometry.room sign p).side u),
        (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
          (A.test i).geometry.sidePower (atHeight sign u v)).re = 0 →
        (∃ d : ℝ, d < 0 ∧ HasDerivAt
          (fun t : ℝ => (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower (atHeight sign u t)).re) d v) ∧
        ∀ t ∈ Icc (((A.test i).geometry.room sign p).good u) v,
          HasDerivAt
            (fun s => (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
              (A.test i).geometry.sidePower (atHeight sign u s)).re)
            (deriv (fun s => (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
              (A.test i).geometry.sidePower (atHeight sign u s)).re) t) t ∧
          ‖deriv (fun s => (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower (atHeight sign u s)).re) t‖ ≤
            M * Real.exp ((A.test i).path.referenceLog p u + 1) * (A.test i).path.rate p u := by
  classical
  obtain ⟨errFar, herrBase, herrFar⟩ :=
    exists_coupled_threshold_error_and_height base (by norm_num : (0 : ℝ) < 1 / 16)
  obtain ⟨derFar, hderBase, hderFar⟩ :=
    exists_coupled_outer_derivative_threshold errFar Q (cutFloor + 1)
  set G0 : ℝ := 64 * (|Q.sideWeight| + 1) * (m + 1) with hG0
  have hG0large : 64 ≤ G0 := by
    have h1 : (1 : ℝ) ≤ (|Q.sideWeight| + 1) * (m + 1) := by
      nlinarith [abs_nonneg Q.sideWeight, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    rw [hG0]; nlinarith
  refine ⟨enlargeCoupledFarThreshold derFar G0, 2, by norm_num,
    fun i u h => herrBase i u (hderBase i u (raiseComparisonThreshold_ready_base h)), ?_⟩
  intro i ub hub hready sign u hcommon hubu
  have hreadyU := hready u hubu.le
  have hderReady := raiseComparisonThreshold_ready_base hreadyU
  obtain ⟨hlate, -, hlog, hrate⟩ := hderFar i u hcommon hderReady
  have herror := (herrFar i u (hderBase i u hderReady) hcommon).1
  have hspeed : 64 ≤ (A.test i).path.rate p u := by
    obtain ⟨e, he, hexpr⟩ := A.speed_comparisons p
    have h := raiseComparisonThreshold_level hreadyU he
    rw [hexpr] at h
    exact hG0large.trans h
  have hgap : ∀ r, p < r → G0 ≤
      (A.test i).path.referenceLog p u - (A.test i).path.referenceLog r u := by
    intro r hr
    obtain ⟨e, he, hexpr⟩ := A.gap_comparisons p r hr
    have h := raiseComparisonThreshold_level hreadyU he
    rw [hexpr] at h
    change G0 ≤ (A.test i).path.referenceLog p u + -1 * (A.test i).path.referenceLog r u at h
    linarith
  have hslice (t : ℝ) (ht : ((A.test i).geometry.room sign p).good u ≤ t)
      (hts : t < ((A.test i).geometry.room sign p).side u) :=
    firstBand_inwardBarrier_slice_derivative (ub := ub) Q hp hfloor hbiasAnalytic hbiasSmall
      hcommon hlate herror hrate hspeed hlog hgap ht hts
  intro v hv _
  refine ⟨?_, ?_⟩
  · obtain ⟨X, hX, hpos, -⟩ := hslice v hv.1.le hv.2
    exact ⟨_, by nlinarith, hX⟩
  · intro t ht
    obtain ⟨X, hX, -, hnorm⟩ := hslice t ht.1 (lt_of_le_of_lt ht.2 hv.2)
    refine ⟨by rw [hX.deriv]; exact hX, ?_⟩
    rw [hX.deriv, Real.norm_eq_abs]
    have habs : |-lateralSign sign * X.im| ≤ ‖X‖ := by
      rw [abs_mul, abs_neg]
      have hs : |lateralSign sign| = 1 := by
        cases sign <;> simp [lateralSign]
      rw [hs, one_mul]
      exact Complex.abs_im_le_norm X
    linarith

end Hilbert16.Separation

#print axioms Hilbert16.Separation.exists_firstBand_inwardBiasedCoupledBarrier_vertical_deriv_control
