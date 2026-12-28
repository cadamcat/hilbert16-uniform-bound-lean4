import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.HolomorphicProxies.Top.DerivativeAlgebra
import Hilbert16.PackageProofs.HolomorphicProxies.Top.DerivativeBounds
import Hilbert16.PackageProofs.HolomorphicProxies.Top.DerivativeFormula
import Hilbert16.PackageProofs.HolomorphicProxies.Top.FirstBandAnalytic
import Hilbert16.PackageProofs.HolomorphicProxies.Top.FirstBandBias
import Hilbert16.PackageProofs.HolomorphicProxies.Top.HolomorphicSpeed
import Hilbert16.PackageProofs.HolomorphicProxies.Top.LaterScaleSpeeds
import Hilbert16.PackageProofs.HolomorphicProxies.Top.OuterPhase
import Hilbert16.PackageProofs.HolomorphicProxies.Top.SignedPhase
import Hilbert16.PackageProofs.HolomorphicProxies.Top.SubtractiveBarrier
/-!
# Vertical derivatives of the full corrected first-band barrier

The actual leading angular speed dominates the complete later derivative
sum and the analytic bias derivative throughout the good-to-side interval.
Source: 03-separation.tex:117–120,413–433; 02-flags.tex:355–360,389–404,636–697.
-/

noncomputable section

namespace Hilbert16.PackageProofs.HolomorphicProxies

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- At a first-band point of an outer vertical slice, at or above the good
contour and below the side, the actual inward barrier has a signed vertical
derivative of definite sign and of size at most twice the leading scale times
its speed. -/
theorem firstBandBiasedBarrier_slice_derivative {G : CoupledFamily A E p ell}
    (Q : CoupledQuantitativeControl G) (hp : p.val = 0) {i : ι} {sign : Bool}
    {u t cutFloor : ℝ} {bias : ℂ → ℂ} (hfloor : 0 ≤ cutFloor)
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
        (fun s : ℝ => (firstBandBiasedBarrier (A.test i) p bias (A.test i).geometry.sideWeight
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
  have hd := hasDerivAt_firstBandBiasedBarrier (E i) hp hz hbias
    (W := (A.test i).geometry.sideWeight) (K := (A.test i).geometry.sidePower)
    (by linarith) hbiasNorm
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


end Hilbert16.PackageProofs.HolomorphicProxies
