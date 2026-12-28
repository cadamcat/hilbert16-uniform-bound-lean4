import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.ForwardEligibility
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.AngularClosure
import Hilbert16.Separation.BiasCorrections
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.CutoffFringe
import Hilbert16.Separation.FinalMargins
import Hilbert16.Separation.FinalProxyFamily
import Hilbert16.Separation.ForwardDomains
import Hilbert16.Separation.InwardBias
import Hilbert16.Separation.InwardDefining
import Hilbert16.Separation.InwardSideInstantiation
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.NarrowedDomains
import Hilbert16.Separation.OuterBandBarrier
import Hilbert16.Separation.OuterBandComparison
import Hilbert16.Separation.Pending.ReadyCutsMargin
import Hilbert16.Separation.PositiveCorrections
import Hilbert16.Separation.RawLogGluing
import Hilbert16.Separation.RootNarrowing
import Hilbert16.Separation.TerminalBarrier
import Hilbert16.Separation.TransverseZeroGraphs
import Hilbert16.Separation.VerticalZeros
/-!
Generic nonfinal proxy assembly: reduces `exists_nonfinal_coupled_proxy_family`
at an arbitrary retained index `p : Fin m` to the vertical-slice derivative
control of `inwardBiasedCoupledBarrier` across the outer zero collar
`Icc ((room sign p).good u) ((room sign p).side u)`.

All other parts of Step 3 (holomorphic corrections, compatible logarithm lifts,
outer-band raw barrier approximation, inner positivity, outer vertical zeros,
continuous zero-graph extraction, angular narrowing instantiation, and full
`CoupledProxyFamily` packaging) are proved here without any `p.val + 1 = m`
assumption.
Source: §3, lines 321–433 and 1376–1379.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Combines `exists_inward_coupled_corrections_with_inner_positivity` and
`exists_inward_coupled_outer_band_barrier_control` for a single common `bias`,
producing both inner positivity / strictly outer vertical zeros and the
compatible-lift raw barrier approximation on the original outer band. -/
theorem exists_inward_coupled_corrections_with_outer_band_control
    (G : CoupledFamily A E p ell) (Q : CoupledQuantitativeControl G) :
    ∃ (far : CoupledFarThreshold G) (error rawError : VanishingModulus)
      (bias : ℂ → ℂ) (cutFloor D : ℝ), 0 ≤ cutFloor ∧ 0 < D ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      (∀ i u, (A.test i).geometry.commonStart < u → far.threshold.Ready (A.test i).path u →
        (A.test i).geometry.error.value u ≤ 1 ∧ 18 ≤ (A.test i).path.referenceLog p u) ∧
      AnalyticOnNhd ℂ bias {z : ℂ | -1 < z.re} ∧
      Tendsto bias (comap Complex.re atTop) (𝓝 0) ∧
      (∀ z : ℂ, cutFloor ≤ z.re → ‖bias z‖ ≤ 1) ∧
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
      hbiasAnalytic, hbiasLimit, _, hbiasSmall, hcorrection⟩ :=
    exists_inward_coupled_corrections_with_inner_positivity G Q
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
  refine ⟨far, error, rawError, bias, cutFloor, D, hfloor, hD,
    fun i u h => hQ i u (hreadyBase i u h).1, hnumeric,
    hbiasAnalytic, hbiasLimit, hbiasSmall, ?_⟩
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

/-- At an arbitrary retained index `p : Fin m`, a vertical-slice derivative
bound of order `M * exp (referenceLog p u + 1) * rate p u` across `[good u, v]`
forces every outer zero `v` to stay at distance at least
`epsilon p / (2 * M * exp 2 * rate p u ^ 2)` above `good u`. -/
theorem inwardBiasedCoupledBarrier_zero_gap_lower_of_vertical_deriv_le
    {i : ι} {sign : Bool} {ub W K u v M : ℝ} {bias : ℂ → ℂ}
    (hM : 0 < M)
    (hu : ((A.test i).geometry.room sign p).start < u)
    (herror : (A.test i).geometry.error.value u ≤ 1)
    (hv : v ∈ Ioo (((A.test i).geometry.room sign p).good u)
      (((A.test i).geometry.room sign p).side u))
    (hgood : (((A.test i).geometry.determination sign p).scale p
        (atHeight sign u (((A.test i).geometry.room sign p).good u))).re / 2 ≤
      (inwardBiasedCoupledBarrier G i ub bias W K
        (atHeight sign u (((A.test i).geometry.room sign p).good u))).re)
    (hzero : (inwardBiasedCoupledBarrier G i ub bias W K (atHeight sign u v)).re = 0)
    (hderiv : ∀ t ∈ Icc (((A.test i).geometry.room sign p).good u) v,
      HasDerivAt
        (fun s => (inwardBiasedCoupledBarrier G i ub bias W K (atHeight sign u s)).re)
        (deriv (fun s => (inwardBiasedCoupledBarrier G i ub bias W K (atHeight sign u s)).re) t) t ∧
      ‖deriv (fun s => (inwardBiasedCoupledBarrier G i ub bias W K (atHeight sign u s)).re) t‖ ≤
        M * Real.exp ((A.test i).path.referenceLog p u + 1) * (A.test i).path.rate p u) :
    (A.test i).geometry.epsilon p /
        (2 * M * Real.exp 2 * ((A.test i).path.rate p u) ^ 2) ≤
      v - ((A.test i).geometry.room sign p).good u := by
  let geometry := (A.test i).geometry
  let f : ℝ → ℝ := fun s => (inwardBiasedCoupledBarrier G i ub bias W K (atHeight sign u s)).re
  have hdisplacement : |f v - f ((geometry.room sign p).good u)| ≤
      (M * Real.exp ((A.test i).path.referenceLog p u + 1) * (A.test i).path.rate p u) *
        (v - (geometry.room sign p).good u) := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun t ht => (hderiv t ht).1.hasDerivWithinAt)
      (fun t ht => (hderiv t ⟨ht.1, ht.2.le⟩).2) v ⟨hv.1.le, le_rfl⟩
    simpa only [Real.norm_eq_abs, f] using h
  change |f v - f ((geometry.room sign p).good u)| ≤ _ at hdisplacement
  rw [show f v = 0 from hzero, zero_sub, abs_neg] at hdisplacement
  have hraw := good_scale_re_lower geometry hu herror
  have hvalue : Real.exp ((A.test i).path.referenceLog p u - 1) * geometry.epsilon p /
      (A.test i).path.rate p u / 2 ≤
      (M * Real.exp ((A.test i).path.referenceLog p u + 1) * (A.test i).path.rate p u) *
        (v - (geometry.room sign p).good u) :=
    (show _ ≤ f ((geometry.room sign p).good u) by linarith [hraw, hgood]).trans
      ((le_abs_self _).trans hdisplacement)
  have hrate := geometry.rates_positive sign p u hu
  have hmul : Real.exp ((A.test i).path.referenceLog p u - 1) * geometry.epsilon p ≤
      2 * M * Real.exp ((A.test i).path.referenceLog p u + 1) * ((A.test i).path.rate p u) ^ 2 *
        (v - (geometry.room sign p).good u) := by
    have h : Real.exp ((A.test i).path.referenceLog p u - 1) * geometry.epsilon p /
        (A.test i).path.rate p u ≤
        2 * M * Real.exp ((A.test i).path.referenceLog p u + 1) * (A.test i).path.rate p u *
          (v - (geometry.room sign p).good u) := by linarith
    have h' := (div_le_iff₀ hrate).mp h
    nlinarith
  have hexp : Real.exp ((A.test i).path.referenceLog p u + 1) =
      Real.exp ((A.test i).path.referenceLog p u - 1) * Real.exp 2 := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hratio : geometry.epsilon p ≤ 2 * M * Real.exp 2 * ((A.test i).path.rate p u) ^ 2 *
      (v - (geometry.room sign p).good u) := by
    apply (mul_le_mul_iff_right₀ (Real.exp_pos ((A.test i).path.referenceLog p u - 1))).mp
    calc
      _ ≤ _ := hmul
      _ = _ := by rw [hexp]; ring
  exact (div_le_iff₀ (by positivity)).mpr (by nlinarith [hratio])

/-- Complete assembly of `Nonempty (CoupledProxyFamily G)` at an arbitrary
retained index `p : Fin m` from the vertical-slice derivative hypotheses on
`inwardBiasedCoupledBarrier` across `Ioo ((room sign p).good u) ((room sign p).side u)`:
negative vertical derivative at zeros (`htransverse`) and vertical derivative
magnitude bound (`hderiv`). -/
theorem exists_coupled_proxy_family_of_vertical_barrier_deriv
    (G : CoupledFamily A E p ell) (Q : CoupledQuantitativeControl G)
    (base : CoupledFarThreshold G) (error rawError : VanishingModulus)
    (bias : ℂ → ℂ) (cutFloor D M : ℝ) (_hfloor : 0 ≤ cutFloor) (hD : 0 < D) (hM : 0 < M)
    (_hQ : ∀ i u, base.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u)
    (hnumeric : ∀ i u, (A.test i).geometry.commonStart < u → base.threshold.Ready (A.test i).path u →
      (A.test i).geometry.error.value u ≤ 1 ∧ 18 ≤ (A.test i).path.referenceLog p u)
    (hcorrection : ∀ i (ub : ℝ), cutFloor ≤ ub → (A.test i).workingAnchor - R.backstep ≤ ub →
      (∀ u, ub ≤ u → base.threshold.Ready (A.test i).path u) →
      let U := fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩
        {z : ℂ | ub < z.re}
      (∀ z ∈ U, base.threshold.Ready (A.test i).path z.re) ∧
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
          rawError.value z.re)
    (derivativeFar : CoupledFarThreshold G)
    (hbase : ∀ i u, derivativeFar.threshold.Ready (A.test i).path u →
      base.threshold.Ready (A.test i).path u)
    (hvertical : ∀ i (ub : ℝ), cutFloor ≤ ub →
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
          M * Real.exp ((A.test i).path.referenceLog p u + 1) * (A.test i).path.rate p u) :
    Nonempty (CoupledProxyFamily G) := by
  classical
  obtain ⟨far, hderivativeFar, hcuts⟩ := exists_coupled_ready_cuts_margin_window derivativeFar cutFloor
  have hreadyBase (i : ι) (u : ℝ) (h : far.threshold.Ready (A.test i).path u) :
      base.threshold.Ready (A.test i).path u :=
    hbase i u (hderivativeFar i u h)
  have hfamily (i : ι) :
      ∃ (cut start : ℝ) (side : Bool → ℝ → ℝ) (N : AngularNarrowing (A.test i).geometry p),
        let V := {z : ℂ | start < z.re ∧ ∀ sign, signedHeight sign z < side sign z.re}
        (A.test i).geometry.commonStart < start ∧ cut < start ∧
        ((A.test i).BackstepEligible far.threshold →
          cut = (A.test i).workingAnchor - R.backstep ∧
          start < (A.test i).workingAnchor - R.backstep + 1) ∧
        (∀ sign u, start ≤ u →
          side sign u ∈ Ioo (((A.test i).geometry.room sign p).good u)
            (((A.test i).geometry.room sign p).side u)) ∧
        N.geometry.commonStart = start ∧
        (∀ sign j, ((N.geometry.room sign j).domain ⊆
          (rootClippedRoom (A.test i).geometry sign j).domain ∩ {z : ℂ | start < z.re})) ∧
        (∀ sign, (N.geometry.room sign p).side = side sign) ∧
        N.geometry.sideWeight = (A.test i).geometry.sideWeight ∧
        N.geometry.sidePower = (A.test i).geometry.sidePower ∧
        fullCoupledDomain N.geometry p = V ∧
        IsOpen (fullCoupledDomain N.geometry p) ∧
        (∀ sign, EqOn (N.geometry.sideDefining sign p)
          (inwardBiasedCoupledBarrier G i cut bias (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower)
          (closure (fullCoupledDomain N.geometry p))) ∧
        (∀ a : ℝ, (A.test i).geometry.commonStart ≤ a →
          (∀ v, a - 1 ≤ v → far.threshold.Ready (A.test i).path v) →
          ∀ u : ℝ, a + 1 ≤ u → (u : ℂ) ∈ V) ∧
        (∀ z ∈ V, 0 < (inwardBiasedCoupledBarrier G i cut bias (A.test i).geometry.sideWeight
          (A.test i).geometry.sidePower z).re) ∧
        (∀ z : ℂ, start ≤ z.re → (∀ sign, signedHeight sign z < side sign z.re) →
          0 < (inwardBiasedCoupledBarrier G i cut bias (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower z).re) ∧
        (∀ sign, Continuous (side sign)) ∧
        closure V ⊆ fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩
          {z : ℂ | cut < z.re} ∧
        (∀ z ∈ closure V, far.threshold.Ready (A.test i).path z.re) ∧
        (∀ r : Fin m, p ≤ r →
          AnalyticOnNhd ℂ (inwardBiasedCoupledRate G i cut bias r) (closure V)) ∧
        (∀ r : Fin m, p ≤ r ∨ r.val + 1 = p.val →
          AnalyticOnNhd ℂ (inwardBiasedCoupledLogarithm G i cut bias r) (closure V)) ∧
        (∀ r z, p ≤ r → z ∈ closure V →
          Complex.exp (inwardBiasedCoupledLogarithm G i cut bias r z) =
            inwardBiasedCoupledRate G i cut bias r z) ∧
        (∀ r z, p ≤ r → z ∈ closure V →
          ‖inwardBiasedCoupledRate G i cut bias r z - fullCoupledRate G i r z‖ ≤
            error.value z.re) ∧
        (∀ r z, p ≤ r ∨ r.val + 1 = p.val → z ∈ closure V →
          ‖inwardBiasedCoupledLogarithm G i cut bias r z - fullRawLog G i r z‖ ≤
            error.value z.re) ∧
        (∀ z ∈ closure V,
          (∀ r, p ≤ r → ‖inwardBiasedCoupledRate G i cut bias r z‖ ≤
            D * (A.test i).path.scale p z.re) ∧
          ‖inwardBiasedCoupledBarrier G i cut bias (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower z‖ ≤ D * (A.test i).path.scale p z.re) := by
    obtain ⟨cut₀, start, hcutFloor₀, hgapCut₀, hready₀, hforward₀, hwindow⟩ := hcuts i
    let cut := max cut₀ ((A.test i).workingAnchor - R.backstep)
    have hcutFloor : cutFloor ≤ cut := hcutFloor₀.trans (le_max_left _ _)
    have hcutAnchor : (A.test i).workingAnchor - R.backstep ≤ cut := le_max_right _ _
    have hgapCut : max (A.test i).geometry.commonStart cut + 1 / 2 ≤ start := by
      dsimp only [cut]
      rw [← (A.test i).geometry_backstep, max_comm cut₀, ← max_assoc, max_self]
      exact hgapCut₀
    have hready : ∀ u, cut ≤ u → far.threshold.Ready (A.test i).path u :=
      fun u hu => hready₀ u ((le_max_left _ _).trans hu)
    have hforward : (A.test i).BackstepEligible far.threshold →
        cut = (A.test i).workingAnchor - R.backstep ∧
        start < (A.test i).workingAnchor - R.backstep + 1 := by
      intro hel
      obtain ⟨hc, hs⟩ := hforward₀ hel
      exact ⟨max_eq_right (by linarith), hs⟩
    have hstart : (A.test i).geometry.commonStart < start := by
      linarith [le_max_left (A.test i).geometry.commonStart cut]
    have hcutStart : cut < start := by
      linarith [le_max_right (A.test i).geometry.commonStart cut]
    obtain ⟨_, hscale, hlog, hidentity, hscaleError, hlogError, hlogLower,
        hbounds, hinner, hpoint, hrawBand⟩ := hcorrection i cut hcutFloor hcutAnchor
      (fun u hu => hreadyBase i u (hready u hu))
    have hcontinuous := continuousOn_inwardBiasedCoupledBarrier
      (W := (A.test i).geometry.sideWeight) (K := (A.test i).geometry.sidePower) G hscale
      (hlog p (Or.inl le_rfl)) (fun z hz => lt_of_lt_of_le (by norm_num) (hlogLower z hz))
    have hzero (sign : Bool) (u : ℝ) (hu : start ≤ u) :
        ∃ v ∈ Ioo (((A.test i).geometry.room sign p).good u)
            (((A.test i).geometry.room sign p).side u),
          (inwardBiasedCoupledBarrier G i cut bias (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower (atHeight sign u v)).re = 0 :=
      (hpoint u (hstart.trans_le hu) (hcutStart.trans_le hu) sign).2
    have htransverse (sign : Bool) (u : ℝ) (hu : start ≤ u) (v : ℝ)
        (hv : v ∈ Ioo (((A.test i).geometry.room sign p).good u)
          (((A.test i).geometry.room sign p).side u))
        (hroot : (inwardBiasedCoupledBarrier G i cut bias (A.test i).geometry.sideWeight
          (A.test i).geometry.sidePower (atHeight sign u v)).re = 0) :
        ∃ d : ℝ, d < 0 ∧ HasDerivAt
          (fun t : ℝ => (inwardBiasedCoupledBarrier G i cut bias (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower (atHeight sign u t)).re) d v :=
      (hvertical i cut hcutFloor (fun w hw => hderivativeFar i w (hready w hw))
        sign u (hstart.trans_le hu) (hcutStart.trans_le hu) v hv hroot).1
    obtain ⟨side, hsideContinuous, hside, hclosure, hpositive⟩ :=
      exists_coupled_outer_graphs_of_transverse_zeros G Q hstart hcutStart
        hcontinuous hinner hzero htransverse
    have hgap (sign : Bool) (u : ℝ) (hu : start < u) :
        (A.test i).geometry.epsilon p /
            ((2 * M * Real.exp 2) * ((A.test i).path.rate p u) ^ 2) ≤
          side sign u - ((A.test i).geometry.room sign p).good u := by
      have hcommon : (A.test i).geometry.commonStart < u := hstart.trans hu
      have hroom : ((A.test i).geometry.room sign p).start < u := by
        rwa [(A.test i).geometry.common_start]
      have hpath := (A.test i).geometry.path_start.trans_lt hcommon
      have hcutU : cut < u := hcutStart.trans hu
      have herror := (hnumeric i u hcommon (hreadyBase i u (hready u hcutU.le))).1
      have hsideSpec := hside sign u hu.le
      have hderiv := (hvertical i cut hcutFloor (fun w hw => hderivativeFar i w (hready w hw))
        sign u hcommon hcutU (side sign u) hsideSpec.1 hsideSpec.2.1).2
      exact inwardBiasedCoupledBarrier_zero_gap_lower_of_vertical_deriv_le hM hroom herror
        hsideSpec.1 (hpoint u hcommon hcutU sign).1 hsideSpec.2.1 hderiv
    obtain ⟨N, hNstart, hNdomains, hNside, _, hNweight, hNpower, _, _,
        hNdomainEq, hNopen, hNdefining⟩ :=
      exists_inward_side_narrowing (A.test i).geometry start hstart.le side hsideContinuous
        (fun sign u hu => (hside sign u hu).1)
        (inwardBiasedCoupledBarrier G i cut bias (A.test i).geometry.sideWeight
          (A.test i).geometry.sidePower)
        rawError (2 * M * Real.exp 2) (by positivity)
        (fun sign u hu => (hside sign u hu.le).2.1) hgap (fun z hz => hpositive z hz.1.le hz.2)
        (fun sign z hz hlate hd => hrawBand sign z
          (rootClippedRoom_domain_subset (A.test i).geometry sign p hz) hd (hcutStart.trans hlate))
    let V := {z : ℂ | start < z.re ∧ ∀ sign, signedHeight sign z < side sign z.re}
    have hreal (u : ℝ) (hu : start < u) : (u : ℂ) ∈ V := by
      refine ⟨hu, ?_⟩
      intro sign
      simp only [signedHeight, Complex.ofReal_im, Complex.ofReal_re, mul_zero]
      have hroom : ((A.test i).geometry.room sign p).start < u := by
        rw [(A.test i).geometry.common_start]
        exact hstart.trans hu
      exact (((A.test i).geometry.room sign p).collar_small u hroom).1.trans
        (hside sign u hu.le).1.1
    refine ⟨cut, start, side, N, hstart, hcutStart, hforward,
      fun sign u hu => (hside sign u hu).1, hNstart, hNdomains, hNside,
      hNweight, hNpower, hNdomainEq, hNopen, hNdefining,
      fun a ha hr u hu => hreal u ((hwindow a ha hr).trans_le hu),
      fun z hz => hpositive z hz.1.le hz.2, hpositive, hsideContinuous, hclosure,
      fun z hz => hready z.re (hclosure hz).2.le,
      fun r hr => (hscale r hr).mono hclosure,
      fun r hr => (hlog r hr).mono hclosure,
      fun r z hr hz => hidentity r z hr (hclosure hz),
      fun r z hr hz => hscaleError r z hr (hclosure hz),
      fun r z hr hz => hlogError r z hr (hclosure hz),
      fun z hz => hbounds z (hclosure hz)⟩
  choose cut start side N hstart hcutStart hforward hside hNstart hNdomains hNside
    hNweight hNpower hdomain hopen hNdefining heligible hpositive hpositiveStart hcontinuous hclosure
    hgraphReady hscale hlog hidentity hscaleError hlogError hbounds using hfamily
  have hdomains (i : ι) (sign : Bool) (j : Fin m) :
      ((N i).geometry.room sign j).domain ⊆ (rootClippedRoom (A.test i).geometry sign j).domain :=
    fun z hz => (hNdomains i sign j hz).1
  have hclipped (i : ι) (sign : Bool) :
      coupledDomain (N i).geometry sign p ⊆
        coupledDomain (rootClippedGeometry (A.test i).geometry) sign p :=
    angularNarrowing_coupled_subset_rootClipped (N i) (hdomains i) sign
  have hclosureOriginal (i : ι) : closure (fullCoupledDomain (N i).geometry p) ⊆
      fullCoupledDomain (A.test i).geometry p := by
    intro z hz
    rw [hdomain i] at hz
    obtain ⟨sign, hsign⟩ := (hclosure i hz).1
    exact ⟨sign, (rootClippedNarrowing (A.test i).geometry p).coupled_subset sign hsign⟩
  have hNready (i : ι) (z : ℂ) (hz : z ∈ fullCoupledDomain (N i).geometry p) :
      far.threshold.Ready (A.test i).path z.re := by
    rw [hdomain i] at hz
    exact hgraphReady i z (subset_closure hz)
  refine ⟨{
    far := far
    narrowing := N
    domain_open := hopen
    ready := hNready
    full_forward := fun i a ha hr u hu => by
      rw [hdomain i]
      exact heligible i a ha hr u hu
    sideWeight := Q.sideWeight
    side_weight_bound := fun i => by
      rw [hNweight i]
      exact Q.side_weight_bound i
    value := fullCoupledValue G
    value_continuous := fun i z hz =>
      (contDiffOn_fullCoupledValue Q i z (hclosureOriginal i hz.1)
        ⟨hz.2.1, far.packet_ready i z.re hz.2.2⟩).continuousAt.continuousWithinAt
    value_smooth := fun i z hz =>
      (contDiffOn_fullCoupledValue Q i z (hclosureOriginal i (subset_closure hz.1))
        ⟨hz.2.le, far.packet_ready i z.re (hNready i z hz.1)⟩).contDiffWithinAt
    value_on := fun i sign z hz => fullCoupledValue_eqOn Q i sign ((N i).coupled_subset sign hz)
    rawRate := fullCoupledRate G
    rate_on := fun i sign l hl z hz =>
      fullCoupledRate_eqOn Q i sign l hl ((N i).coupled_subset sign hz)
    rawLog := fullRawLog G
    raw_log_piece := fun i sign j l z hj hz hmem =>
      fullRawLog_on_piece G hj hz (hclipped i sign hmem) l
    raw_log_join := fun i sign j hj l z hz hmem =>
      fullRawLog_on_collar G hj hz (hclipped i sign hmem) l
    scale := fun i => inwardBiasedCoupledRate G i (cut i) bias
    logarithm := fun i => inwardBiasedCoupledLogarithm G i (cut i) bias
    scale_holomorphic := fun i l hl => by
      simpa only [hdomain i] using hscale i l hl
    logarithm_holomorphic := fun i l hl => by
      simpa only [hdomain i] using hlog i l hl
    lifted_identity := fun i l z hl hz => by
      rw [hdomain i] at hz
      exact hidentity i l z hl (subset_closure hz)
    error := error
    scale_approximation := fun i l z hl hz => by
      rw [hdomain i] at hz
      exact hscaleError i l z hl (subset_closure hz)
    logarithm_approximation := fun i l z hl hz => by
      rw [hdomain i] at hz
      exact hlogError i l z hl (subset_closure hz)
    comparison := D
    comparison_positive := hD
    scale_real_bound := fun i z hz => by
      rw [hdomain i] at hz
      exact (Complex.re_le_norm _).trans ((hbounds i z hz).1 p le_rfl)
    barrier_bound := fun i z hz => by
      change (inwardBiasedCoupledBarrier G i (cut i) bias (N i).geometry.sideWeight
        (N i).geometry.sidePower z).re ≤ D * (A.test i).path.scale p z.re
      rw [hNweight i, hNpower i]
      rw [hdomain i] at hz
      exact (Complex.re_le_norm _).trans (hbounds i z hz).2
    side_defining := fun i sign z hz => by
      change (N i).geometry.sideDefining sign p z =
        inwardBiasedCoupledBarrier G i (cut i) bias (N i).geometry.sideWeight
          (N i).geometry.sidePower z
      rw [hNweight i, hNpower i]
      have hsubset : coupledDomain (N i).geometry sign p ⊆
          fullCoupledDomain (N i).geometry p := fun w hw => ⟨sign, hw⟩
      exact hNdefining i sign (closure_mono hsubset hz)
    positive := fun i z hz => by
      change 0 < (inwardBiasedCoupledBarrier G i (cut i) bias (N i).geometry.sideWeight
        (N i).geometry.sidePower z).re
      rw [hNweight i, hNpower i]
      rw [hdomain i] at hz
      exact hpositive i z hz
    side_fringe := fun i z hz hzero => by
      change (inwardBiasedCoupledBarrier G i (cut i) bias (N i).geometry.sideWeight
        (N i).geometry.sidePower z).re = 0 at hzero
      rw [hNweight i, hNpower i] at hzero
      rw [(hopen i).frontier_eq, hdomain i] at hz
      obtain ⟨hzc, hzV⟩ := hz
      have hclosed : IsClosed {w : ℂ | start i ≤ w.re ∧
          ∀ sign, signedHeight sign w ≤ side i sign w.re} := by
        have heq : {w : ℂ | start i ≤ w.re ∧ ∀ sign, signedHeight sign w ≤ side i sign w.re} =
            {w : ℂ | start i ≤ w.re} ∩ ⋂ sign, {w : ℂ | signedHeight sign w ≤ side i sign w.re} := by
          ext w
          simp only [mem_inter_iff, mem_iInter, mem_setOf_eq]
        rw [heq]
        exact (isClosed_le continuous_const Complex.continuous_re).inter
          (isClosed_iInter fun sign => isClosed_le
            (continuous_const.mul Complex.continuous_im)
            ((hcontinuous i sign).comp Complex.continuous_re))
      obtain ⟨hre, hle⟩ := closure_minimal
        (fun w (hw : w ∈ {w : ℂ | start i < w.re ∧ ∀ sign, signedHeight sign w < side i sign w.re}) =>
          (⟨hw.1.le, fun sign => (hw.2 sign).le⟩ : start i ≤ w.re ∧
            ∀ sign, signedHeight sign w ≤ side i sign w.re))
        hclosed hzc
      by_cases hall : ∀ sign, signedHeight sign z < side i sign z.re
      · exact absurd hzero (hpositiveStart i z hre hall).ne'
      simp only [not_forall, not_lt] at hall
      obtain ⟨sign, hge⟩ := hall
      have hs := hside i sign z.re hre
      have hcommon : (A.test i).geometry.commonStart < z.re := (hstart i).trans_le hre
      have hroomStart : ((A.test i).geometry.room sign p).start < z.re := by
        rw [(A.test i).geometry.common_start]
        exact hcommon
      have hordered := ((A.test i).geometry.room sign p).ordered z.re hroomStart
      have hcollar := ((A.test i).geometry.room sign p).collar_positive z.re hroomStart
      have hwidth := ((A.test i).geometry.room sign p).side_positive z.re hroomStart
      have hgood := (((A.test i).geometry.room sign p).collar_small z.re hroomStart).1
      have hlow := hle sign
      refine ⟨sign, mem_coupledDomain_of_nonneg_below_outer_side _ sign p hcommon
        (by linarith [hs.1]) (by linarith [hs.2]), ⟨hroomStart, ?_, ?_⟩, ?_, ?_⟩
      · linarith [hs.1, hordered.1]
      · linarith [hs.2, hordered.2.2]
      · linarith [hs.1]
      · linarith [hs.2] }⟩

end Hilbert16.Separation

#print axioms Hilbert16.Separation.exists_inward_coupled_corrections_with_outer_band_control
#print axioms Hilbert16.Separation.inwardBiasedCoupledBarrier_zero_gap_lower_of_vertical_deriv_le
#print axioms Hilbert16.Separation.exists_coupled_proxy_family_of_vertical_barrier_deriv
