import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.BiasCorrections
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.CutoffFringe
import Hilbert16.Separation.ForwardDomains
import Hilbert16.Separation.InwardBias
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.OuterBandComparison
import Hilbert16.Separation.PositiveCorrections
import Hilbert16.Separation.RawLogGluing
import Hilbert16.Separation.RootNarrowing
import Hilbert16.Separation.TerminalBarrier
/-!
Compatible lifts turn absolute scale errors into absolute power-barrier
errors. This controls the actual corrected outer barrier across its
entering collar without amplifying a logarithm error by the owning scale.
Source: §3, lines 413–433.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators

namespace Hilbert16.Separation

/-- Two exponential lifts in the same principal difference strip select
the exact subtractive lift, without an injectivity assumption on a domain. -/
theorem eq_subtractiveLogLift_of_exp_eq {L M S : ℂ}
    (hidentity : Complex.exp M = S) (hbranch : |(M - L).im| < Real.pi) :
    M = subtractiveLogLift L (Complex.exp L - S) := by
  have hquotient : 1 - (Complex.exp L - S) / Complex.exp L = Complex.exp (M - L) := by
    rw [Complex.exp_sub, hidentity]
    field_simp
    ring
  rw [subtractiveLogLift, hquotient,
    Complex.log_exp (abs_lt.mp hbranch).1 (abs_lt.mp hbranch).2.le]
  ring

/-- Nearby compatible logarithms convert an absolute scale error into
an absolute power-barrier error with a constant independent of the scale. -/
theorem norm_scalePowerBarrier_sub_le_of_compatible_lifts {L M S : ℂ} {K : ℝ}
    (hidentity : Complex.exp M = S) (hbranch : |(M - L).im| < Real.pi)
    (hL : 17 ≤ L.re) (hK : 2 ≤ K) (hKupper : K ≤ 4)
    (hsmall : ‖S - Complex.exp L‖ ≤ 1) :
    ‖scalePowerBarrier S M K - scalePowerBarrier (Complex.exp L) L K‖ ≤
      2 * ‖S - Complex.exp L‖ := by
  have hlift := eq_subtractiveLogLift_of_exp_eq hidentity hbranch
  have hbound := norm_scalePowerBarrier_subtractive_sub_le (bias := Complex.exp L - S) hL hK hKupper
    (by simpa only [norm_sub_rev] using hsmall)
  rw [hlift]
  simpa only [sub_sub_cancel, norm_sub_rev] using hbound

/-- Absolute retained scale errors and a nearby compatible current lift
control the entire barrier, including every later-rate summand. -/
theorem norm_band_barrier_sub_le_of_compatible_lifts {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (B : BandDetermination P) (p : Fin m)
    (scale : Fin m → ℂ) (M : ℂ) {W K δ : ℝ} {z : ℂ}
    (hW : 0 ≤ W) (hK : 2 ≤ K) (hKupper : K ≤ 4)
    (hδ : 0 ≤ δ) (hδsmall : δ ≤ 1) (hL : 17 ≤ (B.logarithm p z).re)
    (hidentity : Complex.exp M = scale p)
    (hlog : ‖M - B.logarithm p z‖ ≤ 1)
    (hscale : ∀ r, p ≤ r → ‖scale r - B.scale r z‖ ≤ δ) :
    ‖scalePowerBarrier (scale p) M K -
        (W : ℂ) * ∑ r ∈ Finset.univ.filter (p < ·), scale r - B.barrier p W K z‖ ≤
      (2 + W * m) * δ := by
  have hbranch : |(M - B.logarithm p z).im| < Real.pi :=
    ((Complex.abs_im_le_norm _).trans hlog).trans_lt (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) Real.two_le_pi)
  have hcurrent := norm_scalePowerBarrier_sub_le_of_compatible_lifts hidentity hbranch
    hL hK hKupper ((hscale p le_rfl).trans hδsmall)
  change ‖scalePowerBarrier (scale p) M K -
    scalePowerBarrier (B.scale p z) (B.logarithm p z) K‖ ≤ 2 * ‖scale p - B.scale p z‖ at hcurrent
  have hsum : ‖∑ r ∈ Finset.univ.filter (p < ·), (scale r - B.scale r z)‖ ≤ (m : ℝ) * δ := by
    calc
      _ ≤ ∑ r ∈ Finset.univ.filter (p < ·), ‖scale r - B.scale r z‖ := norm_sum_le _ _
      _ ≤ ∑ _r ∈ Finset.univ.filter (p < ·), δ :=
        Finset.sum_le_sum fun r hr => hscale r (Finset.mem_filter.mp hr).2.le
      _ ≤ ∑ _r : Fin m, δ := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun _ _ _ => hδ)
      _ = _ := by simp
  have heq : scalePowerBarrier (scale p) M K -
      (W : ℂ) * ∑ r ∈ Finset.univ.filter (p < ·), scale r - B.barrier p W K z =
      (scalePowerBarrier (scale p) M K - scalePowerBarrier (B.scale p z) (B.logarithm p z) K) -
        (W : ℂ) * ∑ r ∈ Finset.univ.filter (p < ·), (scale r - B.scale r z) := by
    rw [Finset.sum_sub_distrib]
    unfold BandDetermination.barrier scalePowerBarrier
    ring
  rw [heq]
  calc
    _ ≤ ‖scalePowerBarrier (scale p) M K - scalePowerBarrier (B.scale p z) (B.logarithm p z) K‖ +
        ‖(W : ℂ) * ∑ r ∈ Finset.univ.filter (p < ·), (scale r - B.scale r z)‖ := norm_sub_le _ _
    _ ≤ 2 * δ + W * ((m : ℝ) * δ) := add_le_add
      (hcurrent.trans (mul_le_mul_of_nonneg_left (hscale p le_rfl) (by norm_num)))
      (by rw [norm_mul, Complex.norm_of_nonneg hW]; exact mul_le_mul_of_nonneg_left hsum hW)
    _ = _ := by ring


variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The actual inward corrected family has a common vanishing absolute
barrier error on its current original band, including the entering collar
and its upper endpoint. The compatible branch condition is derived internally. -/
theorem exists_inward_coupled_outer_band_barrier_control
    (G : CoupledFamily A E p ell) (Q : CoupledQuantitativeControl G) :
    ∃ (far : CoupledFarThreshold G) (error : VanishingModulus)
      (bias : ℂ → ℂ) (cutFloor : ℝ), 0 ≤ cutFloor ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      AnalyticOnNhd ℂ bias {z : ℂ | -1 < z.re} ∧
      Tendsto bias (comap Complex.re atTop) (𝓝 0) ∧
      ∀ i (ub : ℝ), cutFloor ≤ ub → (A.test i).workingAnchor - R.backstep ≤ ub →
        (∀ u, ub ≤ u → far.threshold.Ready (A.test i).path u) →
        let U := fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩
          {z : ℂ | ub < z.re}
        (∀ r : Fin m, p ≤ r → AnalyticOnNhd ℂ (inwardBiasedCoupledRate G i ub bias r) U) ∧
        (∀ r : Fin m, p ≤ r ∨ r.val + 1 = p.val →
          AnalyticOnNhd ℂ (inwardBiasedCoupledLogarithm G i ub bias r) U) ∧
        (∀ r z, p ≤ r → z ∈ U →
          Complex.exp (inwardBiasedCoupledLogarithm G i ub bias r z) =
            inwardBiasedCoupledRate G i ub bias r z) ∧
        ∀ sign z, z ∈ ((A.test i).geometry.room sign p).domain →
          z ∈ coupledDomain (rootClippedGeometry (A.test i).geometry) sign p → ub < z.re →
          ‖inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
              (A.test i).geometry.sidePower z -
            ((A.test i).geometry.determination sign p).barrier p
              (A.test i).geometry.sideWeight (A.test i).geometry.sidePower z‖ ≤ error.value z.re := by
  obtain ⟨base, oldError, bias, cutFloor, D, hfloor, _, hQ,
      hbiasAnalytic, hbiasLimit, _, _, hcorrection⟩ :=
    exists_inward_coupled_corrections_with_inner_positivity G Q
  obtain ⟨raw, K, hK, _, hraw⟩ := exists_fullCoupled_outer_band_comparison_threshold G Q
  let delta : VanishingModulus :=
    { value := fun u => oldError.value u + K * Real.exp (-u)
      nonnegative := fun u => add_nonneg (oldError.nonnegative u)
        (mul_nonneg hK.le (Real.exp_pos _).le)
      tends_zero := by simpa only [mul_zero, add_zero] using
        oldError.tends_zero.add (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul K) }
  let coefficient : ℝ := 2 + |Q.sideWeight| * m
  have hcoefficient : 0 ≤ coefficient := by dsimp only [coefficient]; positivity
  let error : VanishingModulus :=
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
  refine ⟨far, error, bias, cutFloor, hfloor,
    fun i u h => hQ i u (hreadyBase i u h).1, hbiasAnalytic, hbiasLimit, ?_⟩
  intro i ub hub hanchor hcutReady
  obtain ⟨_, hscaleAnalytic, hlogAnalytic, hidentity, hscaleError, hlogError, _⟩ :=
    hcorrection i ub hub hanchor (fun u hu => (hreadyBase i u (hcutReady u hu)).1)
  refine ⟨hscaleAnalytic, hlogAnalytic, hidentity, ?_⟩
  intro sign z hband hd hcut
  have hready := hcutReady z.re hcut.le
  have hpath := path_start_lt_of_band_mem (A.test i).geometry hband
  have hsmallDelta : delta.value z.re ≤ 1 :=
    (hsmall z.re (hrealFloor i z.re hpath.le hready).le).le
  have hgeom := (hgeometry i z.re
    (raiseComparisonThreshold_ready_base (hclock i z.re hready))
      ((A.test i).geometry.commonStart_lt_of_mem_room hband)).1
  obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons p
  have href := raiseComparisonThreshold_level (hclock i z.re hready) he
  rw [hexpr] at href
  change 18 ≤ (A.test i).path.referenceLog p z.re at href
  have hL : 17 ≤ (((A.test i).geometry.determination sign p).logarithm p z).re := by
    have h := (abs_le.mp ((A.test i).geometry.angular_real sign p p z le_rfl hband)).1
    linarith
  have hz : z ∈ fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩
      {w : ℂ | ub < w.re} := ⟨⟨sign, hd⟩, hcut⟩
  have hrawBounds (r : Fin m) (hr : p ≤ r) :=
    hraw i sign r z hr hband hd (hreadyBase i z.re hready).2
  have hscale (r : Fin m) (hr : p ≤ r) :
      ‖inwardBiasedCoupledRate G i ub bias r z -
        ((A.test i).geometry.determination sign p).scale r z‖ ≤ delta.value z.re := by
    exact (norm_sub_le_norm_sub_add_norm_sub _ (fullCoupledRate G i r z) _).trans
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

#print axioms Hilbert16.Separation.eq_subtractiveLogLift_of_exp_eq
#print axioms Hilbert16.Separation.norm_scalePowerBarrier_sub_le_of_compatible_lifts
#print axioms Hilbert16.Separation.norm_band_barrier_sub_le_of_compatible_lifts

#print axioms Hilbert16.Separation.exists_inward_coupled_outer_band_barrier_control
