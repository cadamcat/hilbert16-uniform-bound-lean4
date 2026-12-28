import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.BiasCorrections
import Hilbert16.Separation.BiasDomination
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.CutoffFringe
import Hilbert16.Separation.ForwardDomains
import Hilbert16.Separation.InwardBias
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.OuterBandBarrier
import Hilbert16.Separation.OuterBandComparison
import Hilbert16.Separation.Pending.DominatedInnerPositivity
import Hilbert16.Separation.Pending.NonfinalProxyAssembly
import Hilbert16.Separation.RawLogGluing
import Hilbert16.Separation.RootNarrowing
import Hilbert16.Separation.TerminalBarrier
/-!
Outer-band control for a dominating bias, keeping its sector bound.
Source: 03-separation.tex:321–433; 02-flags.tex:389–406.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/- Proof sketch (critical, mechanical). The proof of
exists_inward_coupled_corrections_with_outer_band_control (NonfinalProxyAssembly.lean:34–187)
verbatim, calling exists_inward_coupled_corrections_with_inner_positivity_dominated. Keep the
sector bound that the old proof drops at line 87 (`_`), and return the extra component through
BiasDominates.mono along the threshold step of that proof. -/
/-- Outer-band control for a dominating bias, keeping its sector bound. -/
theorem exists_inward_coupled_corrections_with_outer_band_control_dominated
    (G : CoupledFamily A E p ell) (Q : CoupledQuantitativeControl G) :
    ∃ (far : CoupledFarThreshold G) (error rawError : VanishingModulus)
      (bias : ℂ → ℂ) (cutFloor D : ℝ), 0 ≤ cutFloor ∧ 0 < D ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      (∀ i u, (A.test i).geometry.commonStart < u → far.threshold.Ready (A.test i).path u →
        (A.test i).geometry.error.value u ≤ 1 ∧ 18 ≤ (A.test i).path.referenceLog p u) ∧
      AnalyticOnNhd ℂ bias {z : ℂ | -1 < z.re} ∧
      Tendsto bias (comap Complex.re atTop) (𝓝 0) ∧
      (∀ z : ℂ, cutFloor ≤ z.re → ‖bias z‖ ≤ 1) ∧
      (∀ z : ℂ, 0 ≤ z.re → |z.im| ≤ 1 → ‖bias z‖ ≤ 2 * (bias z).re) ∧
      BiasDominates Q far cutFloor bias ∧
      ∀ i (ub : ℝ), cutFloor ≤ ub → (A.test i).workingAnchor - R.backstep ≤ ub →
        (∀ u, ub ≤ u → far.threshold.Ready (A.test i).path u) →
        let U := fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩
          {z : ℂ | ub < z.re}
        (∀ z ∈ U, far.threshold.Ready (A.test i).path z.re) ∧
        (∀ r : Fin m, p ≤ r → AnalyticOnNhd ℂ (inwardBiasedCoupledRate G i ub bias r) U) ∧
        (∀ r : Fin m, p ≤ r ∨ r.val + 1 = p.val →
          AnalyticOnNhd ℂ (inwardBiasedCoupledLogarithm G i ub bias r) U) ∧
        (∀ r z, p ≤ r → z ∈ U →
          Complex.exp (inwardBiasedCoupledLogarithm G i ub bias r z) =
            inwardBiasedCoupledRate G i ub bias r z) ∧
        (∀ r z, p ≤ r → z ∈ U →
          ‖inwardBiasedCoupledRate G i ub bias r z - fullCoupledRate G i r z‖ ≤
            error.value z.re) ∧
        (∀ r z, p ≤ r ∨ r.val + 1 = p.val → z ∈ U →
          ‖inwardBiasedCoupledLogarithm G i ub bias r z - fullRawLog G i r z‖ ≤
            error.value z.re) ∧
        (∀ z ∈ U, 16 ≤ (inwardBiasedCoupledLogarithm G i ub bias p z).re) ∧
        (∀ z ∈ U,
          (∀ r, p ≤ r → ‖inwardBiasedCoupledRate G i ub bias r z‖ ≤
            D * (A.test i).path.scale p z.re) ∧
          ‖inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower z‖ ≤ D * (A.test i).path.scale p z.re) ∧
        (∀ sign z,
          z ∈ coupledDomain (rootClippedGeometry (A.test i).geometry) sign p →
          ub < z.re → 0 ≤ signedHeight sign z →
          signedHeight sign z ≤ ((A.test i).geometry.room sign p).good z.re →
          0 < (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower z).re) ∧
        (∀ u, (A.test i).geometry.commonStart < u → ub < u →
          ∀ sign,
          let goodZ := atHeight sign u (((A.test i).geometry.room sign p).good u)
          (((A.test i).geometry.determination sign p).scale p goodZ).re / 2 ≤
            (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
              (A.test i).geometry.sidePower goodZ).re ∧
          ∃ v ∈ Ioo (((A.test i).geometry.room sign p).good u)
              (((A.test i).geometry.room sign p).side u),
            (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
              (A.test i).geometry.sidePower (atHeight sign u v)).re = 0) ∧
        ∀ sign z, z ∈ ((A.test i).geometry.room sign p).domain →
          z ∈ coupledDomain (rootClippedGeometry (A.test i).geometry) sign p → ub < z.re →
          ‖inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
              (A.test i).geometry.sidePower z -
            ((A.test i).geometry.determination sign p).barrier p
              (A.test i).geometry.sideWeight (A.test i).geometry.sidePower z‖ ≤
            rawError.value z.re := by
  obtain ⟨base, error, bias, cutFloor, D, hfloor, hD, hQ,
      hbiasAnalytic, hbiasLimit, hbiasSector, hbiasSmall, hdom, hcorrection⟩ :=
    exists_inward_coupled_corrections_with_inner_positivity_dominated G Q
  obtain ⟨raw, K, hK, _, hraw⟩ := exists_fullCoupled_outer_band_comparison_threshold G Q
  let delta : VanishingModulus :=
    { value := fun u => error.value u + K * Real.exp (-u)
      nonnegative := fun u => add_nonneg (error.nonnegative u)
        (mul_nonneg hK.le (Real.exp_pos _).le)
      tends_zero := by simpa only [mul_zero, add_zero] using
        error.tends_zero.add (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul K) }
  let coefficient : ℝ := 2 + |Q.sideWeight| * m
  have hcoefficient : 0 ≤ coefficient := by dsimp only [coefficient]; positivity
  let rawError : VanishingModulus :=
    { value := fun u => coefficient * delta.value u
      nonnegative := fun u => mul_nonneg hcoefficient (delta.nonnegative u)
      tends_zero := by simpa only [mul_zero] using delta.tends_zero.const_mul coefficient }
  obtain ⟨T, hsmall⟩ := eventually_atTop.mp
    (delta.tends_zero.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨geometryFar, hgeometryBase, hgeometry⟩ :=
    exists_coupled_threshold_error_and_height (combineCoupledFarThreshold base raw) zero_lt_one
  obtain ⟨far, hclock, hrealFloor⟩ :=
    exists_coupled_threshold_real_floor (enlargeCoupledFarThreshold geometryFar 18) T
  have hreadyBase (i : ι) (u : ℝ) (h : far.threshold.Ready (A.test i).path u) :
      base.threshold.Ready (A.test i).path u ∧ raw.threshold.Ready (A.test i).path u :=
    combineCoupledFarThreshold_ready
      (hgeometryBase i u (raiseComparisonThreshold_ready_base (hclock i u h)))
  have hnumeric (i : ι) (u : ℝ) (hpath : (A.test i).geometry.commonStart < u)
      (hready : far.threshold.Ready (A.test i).path u) :
      (A.test i).geometry.error.value u ≤ 1 ∧ 18 ≤ (A.test i).path.referenceLog p u := by
    have hgeom := (hgeometry i u
      (raiseComparisonThreshold_ready_base (hclock i u hready)) hpath).1
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons p
    have href := raiseComparisonThreshold_level (hclock i u hready) he
    rw [hexpr] at href
    exact ⟨hgeom, href⟩
  have hdomFar : BiasDominates Q far cutFloor bias :=
    BiasDominates.mono hdom (fun i u h => (hreadyBase i u h).1) le_rfl
  refine ⟨far, error, rawError, bias, cutFloor, D, hfloor, hD,
    fun i u h => hQ i u (hreadyBase i u h).1, hnumeric,
    hbiasAnalytic, hbiasLimit, hbiasSmall, hbiasSector, hdomFar, ?_⟩
  intro i ub hub hanchor hcutReady
  obtain ⟨_, hscaleAnalytic, hlogAnalytic, hidentity, hscaleError, hlogError,
      hlogLower, hbounds, hinner, hpoint⟩ :=
    hcorrection i ub hub hanchor (fun u hu => (hreadyBase i u (hcutReady u hu)).1)
  refine ⟨fun z hz => hcutReady z.re hz.2.le, hscaleAnalytic, hlogAnalytic,
    hidentity, hscaleError, hlogError, hlogLower, hbounds, hinner, ?_, ?_⟩
  · intro u hcommon hcut sign
    obtain ⟨_, hgoodLower, _, _, _, v, hv, hzero, _, _⟩ := (hpoint u hcommon hcut).2 sign
    exact ⟨hgoodLower, v, hv, hzero⟩
  · intro sign z hband hd hcut
    have hready := hcutReady z.re hcut.le
    have hpath := path_start_lt_of_band_mem (A.test i).geometry hband
    have hsmallDelta : delta.value z.re ≤ 1 :=
      (hsmall z.re (hrealFloor i z.re hpath.le hready).le).le
    have hgeom := (hnumeric i z.re ((A.test i).geometry.commonStart_lt_of_mem_room hband) hready).1
    have href := (hnumeric i z.re ((A.test i).geometry.commonStart_lt_of_mem_room hband) hready).2
    have hL : 17 ≤ (((A.test i).geometry.determination sign p).logarithm p z).re := by
      have h := (abs_le.mp ((A.test i).geometry.angular_real sign p p z le_rfl hband)).1
      linarith
    have hz : z ∈ fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩
        {w : ℂ | ub < w.re} := ⟨⟨sign, hd⟩, hcut⟩
    have hrawBounds (r : Fin m) (hr : p ≤ r) :=
      hraw i sign r z hr hband hd (hreadyBase i z.re hready).2
    have hscale (r : Fin m) (hr : p ≤ r) :
        ‖inwardBiasedCoupledRate G i ub bias r z -
          ((A.test i).geometry.determination sign p).scale r z‖ ≤ delta.value z.re :=
      (norm_sub_le_norm_sub_add_norm_sub _ (fullCoupledRate G i r z) _).trans
        (add_le_add (hscaleError r z hr hz) (hrawBounds r hr).2)
    have hlog : ‖inwardBiasedCoupledLogarithm G i ub bias p z -
        ((A.test i).geometry.determination sign p).logarithm p z‖ ≤ 1 := by
      apply le_trans _ hsmallDelta
      exact (norm_sub_le_norm_sub_add_norm_sub _ (fullRawLog G i p z) _).trans
        (add_le_add (hlogError p z (Or.inl le_rfl) hz) (hrawBounds p le_rfl).1)
    have hbound := norm_band_barrier_sub_le_of_compatible_lifts
      ((A.test i).geometry.determination sign p) p
      (fun r => inwardBiasedCoupledRate G i ub bias r z)
      (inwardBiasedCoupledLogarithm G i ub bias p z)
      (A.test i).geometry.sideWeight_positive.le (A.test i).geometry.sidePower_lower
      (A.test i).geometry.sidePower_upper (delta.nonnegative z.re) hsmallDelta hL
      (hidentity p z le_rfl hz) hlog hscale
    have hform : inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
        (A.test i).geometry.sidePower z =
        scalePowerBarrier (inwardBiasedCoupledRate G i ub bias p z)
          (inwardBiasedCoupledLogarithm G i ub bias p z) (A.test i).geometry.sidePower -
            ((A.test i).geometry.sideWeight : ℂ) *
              ∑ r ∈ Finset.univ.filter (p < ·), inwardBiasedCoupledRate G i ub bias r z := by
      unfold inwardBiasedCoupledBarrier scalePowerBarrier
      ring
    rw [hform]
    apply hbound.trans
    change (2 + (A.test i).geometry.sideWeight * m) * delta.value z.re ≤
      (2 + |Q.sideWeight| * m) * delta.value z.re
    have hW := (Q.side_weight_bound i).trans (le_abs_self Q.sideWeight)
    exact mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hW (Nat.cast_nonneg m)))
      (delta.nonnegative z.re)

end Hilbert16.Separation
