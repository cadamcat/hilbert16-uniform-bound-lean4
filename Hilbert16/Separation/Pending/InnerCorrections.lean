import Hilbert16.Blueprint.CoupledCover
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.HolomorphicProxies.Top.LaterScaleSpeeds
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.CutoffFringe
import Hilbert16.Separation.DefectCorrection
import Hilbert16.Separation.Envelope
import Hilbert16.Separation.ExponentialInterpolation
import Hilbert16.Separation.ForwardDomains
import Hilbert16.Separation.InnerCollarDefects
import Hilbert16.Separation.InnerProxyData
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.LogLift
import Hilbert16.Separation.Pending.InnerDefects
import Hilbert16.Separation.Pending.InnerFullGlue
import Hilbert16.Separation.Pending.InnerLateralGlue
import Hilbert16.Separation.RateDefects
import Hilbert16.Separation.RootNarrowing
import Hilbert16.Separation.UniformDecay
/-!
# Holomorphic corrections of the level-`q` gluing

On every ready cut of the root-clipped level-`q` domain, the area Cauchy
correction makes each glued scale of index `l ≥ q` holomorphic with a common
vanishing error, and the corrected scale of index `q` has a holomorphic
logarithm near the glued logarithm, again with a common vanishing error.
Source: 03-separation.tex:379–433.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- On the root-clipped level-`q` domain the real part of each glued
logarithm of an index `l ≥ q` stays above its reference logarithm up to the
angular error, including the collars, where it is a convex combination. -/
theorem innerFullLog_re_lower (G : CoupledFamily A E p ell) {i : ι} {l q : Fin m}
    (hq : q ≤ p) (hql : q ≤ l) {z : ℂ}
    (hz : z ∈ fullCoupledDomain (rootClippedGeometry (A.test i).geometry) q) :
    (A.test i).path.referenceLog l z.re - (A.test i).geometry.error.value z.re ≤
      (innerFullLog G i l q hq z).re := by
  obtain ⟨sign, hsign⟩ := hz
  have hd := (rootClippedNarrowing (A.test i).geometry q).coupled_subset sign hsign
  have hband (j : Fin m) (hjq : j ≤ q)
      (hmem : z ∈ ((A.test i).geometry.room sign j).domain) :
      (A.test i).path.referenceLog l z.re - (A.test i).geometry.error.value z.re ≤
        (((A.test i).geometry.determination sign j).logarithm l z).re := by
    have h := (abs_le.mp ((A.test i).geometry.angular_real sign j l z (hjq.trans hql) hmem)).1
    linarith
  rw [(innerFullGlue_local G i q hq l).2.1 sign hsign]
  rcases coupled_domain_closed_cover (A.test i).geometry sign q z hd with
    ⟨j, hjq, hpiece⟩ | ⟨j, hj, hcollar⟩
  · rw [((innerLateralGlue_local G i sign q hq
      (fun j => ((A.test i).geometry.determination sign j).logarithm l)).1 j hjq z
        hpiece).eq_of_nhds]
    exact hband j hjq hpiece.1
  · have hjnext : j.val + 1 < m := by have := q.isLt; change j.val < q.val at hj; omega
    let next : Fin m := ⟨j.val + 1, hjnext⟩
    have hnext := (collar_inward_next (A.test i).geometry hjnext hcollar).1
    have hnextq : next ≤ q := by change j.val + 1 ≤ q.val; exact Nat.succ_le_of_lt hj
    have ha := hband j hj.le hcollar.1
    have hb := hband next hnextq hnext
    obtain ⟨θ, hθ, heq⟩ :=
      ((G.packet i sign).joinRule j (lt_of_lt_of_le hj hq)).real_range z hcollar
    rw [((innerLateralGlue_local G i sign q hq
      (fun j => ((A.test i).geometry.determination sign j).logarithm l)).2.1 j hj z
        hcollar).eq_of_nhds]
    beta_reduce
    rw [← heq]
    simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.ofReal_re, Complex.one_im, Complex.ofReal_im, sub_self, zero_mul, sub_zero]
    have hfirst := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hθ.2)
    have hsecond := mul_le_mul_of_nonneg_left hb hθ.1
    nlinarith

/-- The glued level-`q` scale of index `q` divided by the exponential of the
glued logarithm tends uniformly to one on a common threshold: it is one on
the pure pieces, and on a collar the logarithm gap decays exponentially. -/
theorem exists_inner_ratio_decay (G : CoupledFamily A E p ell) (I : InnerProxyInputs G) :
    ∃ (far : CoupledFarThreshold G) (K : ℝ), 0 < K ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → I.far.threshold.Ready (A.test i).path u) ∧
      ∀ i (q : Fin m) (hq : q ≤ p) z,
        z ∈ fullCoupledDomain (rootClippedGeometry (A.test i).geometry) q →
        far.threshold.Ready (A.test i).path z.re →
        ‖innerFullScale G i q q hq z / Complex.exp (innerFullLog G i q q hq z) - 1‖ ≤
          K * Real.exp (-z.re) := by
  choose gap Kg hKg hgapBase hgap using fun q : Fin m => exists_adjacent_logarithm_decay_at G I q
  let K := ∑ q, 2 * Kg q
  have hle (q : Fin m) : 2 * Kg q ≤ K :=
    Finset.single_le_sum (fun a _ => (mul_pos two_pos (hKg a)).le) (Finset.mem_univ q)
  refine ⟨combineCoupledFarThresholds (gap p) gap, K, (mul_pos two_pos (hKg p)).trans_le (hle p),
    fun i u h => hgapBase p i u (combineCoupledFarThresholds_ready h).1, ?_⟩
  rintro i q hq z ⟨sign, hz⟩ hready
  have hgapReady := (combineCoupledFarThresholds_ready hready).2 q
  have hd := (rootClippedNarrowing (A.test i).geometry q).coupled_subset sign hz
  obtain ⟨hscaleEq, hlogEq, -⟩ := innerFullGlue_local G i q hq q
  rw [hscaleEq sign hz, hlogEq sign hz]
  rcases coupled_domain_closed_cover (A.test i).geometry sign q z hd with
    ⟨j, hjq, hpiece⟩ | ⟨j, hj, hcollar⟩
  · rw [((innerLateralGlue_local G i sign q hq
        (fun j => ((A.test i).geometry.determination sign j).scale q)).1 j hjq z
          hpiece).eq_of_nhds,
      ((innerLateralGlue_local G i sign q hq
        (fun j => ((A.test i).geometry.determination sign j).logarithm q)).1 j hjq z
          hpiece).eq_of_nhds]
    beta_reduce
    rw [BandDetermination.scale, div_self (Complex.exp_ne_zero _), sub_self, norm_zero]
    exact mul_nonneg ((mul_pos two_pos (hKg p)).le.trans (hle p)) (Real.exp_pos _).le
  · obtain ⟨hbound, hsmall⟩ := hgap q i sign j hj q z hcollar (by omega) hgapReady
    have hsmall' : ‖((A.test i).geometry.determination sign ⟨j.val + 1, by omega⟩).logarithm q z -
        ((A.test i).geometry.determination sign j).logarithm q z‖ ≤ 1 := by
      rw [norm_sub_rev]
      exact hsmall
    obtain ⟨θ, hθ, heq⟩ :=
      ((G.packet i sign).joinRule j (lt_of_lt_of_le hj hq)).real_range z hcollar
    rw [((innerLateralGlue_local G i sign q hq
        (fun j => ((A.test i).geometry.determination sign j).scale q)).2.1 j hj z
          hcollar).eq_of_nhds,
      ((innerLateralGlue_local G i sign q hq
        (fun j => ((A.test i).geometry.determination sign j).logarithm q)).2.1 j hj z
          hcollar).eq_of_nhds]
    beta_reduce
    rw [← heq]
    apply (norm_exp_interpolation_ratio_sub_one_le
      (((A.test i).geometry.determination sign j).logarithm q z)
      (((A.test i).geometry.determination sign ⟨j.val + 1, by omega⟩).logarithm q z)
      hθ hsmall').trans
    rw [norm_sub_rev]
    exact ((mul_le_mul_of_nonneg_left hbound (by norm_num)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right (hle q) (Real.exp_pos _).le)

/-- On every ready cut of the root-clipped level-`q` domain, the area Cauchy
correction makes each glued scale of index `l ≥ q` holomorphic with a common
vanishing error, and the corrected scale of index `q` has a holomorphic
logarithm near the glued logarithm. Both errors hold at every ready point of
the clipped domain: the corrections have one global decay modulus. -/
theorem exists_inner_corrections (G : CoupledFamily A E p ell) (I : InnerProxyInputs G) :
    ∃ (far : CoupledFarThreshold G) (scaleError logError : VanishingModulus) (cutFloor : ℝ),
      (∀ i u, far.threshold.Ready (A.test i).path u → I.far.threshold.Ready (A.test i).path u) ∧
      ∀ i (ub : ℝ), cutFloor ≤ ub → (A.test i).workingAnchor - R.backstep ≤ ub →
        (∀ u, ub ≤ u → far.threshold.Ready (A.test i).path u) →
        ∀ (q : Fin m) (hq : q ≤ p),
          (∀ l, q ≤ l →
            AnalyticOnNhd ℂ (innerProxyScale G i l q hq ub)
              (fullCoupledDomain (rootClippedGeometry (A.test i).geometry) q ∩
                {z : ℂ | ub < z.re}) ∧
            ∀ z ∈ fullCoupledDomain (rootClippedGeometry (A.test i).geometry) q,
              far.threshold.Ready (A.test i).path z.re →
              ‖innerProxyScale G i l q hq ub z - innerFullScale G i l q hq z‖ ≤
                scaleError.value z.re) ∧
          AnalyticOnNhd ℂ (innerProxyLog G i q hq ub)
            (fullCoupledDomain (rootClippedGeometry (A.test i).geometry) q ∩
              {z : ℂ | ub < z.re}) ∧
          (∀ z ∈ fullCoupledDomain (rootClippedGeometry (A.test i).geometry) q ∩
              {z : ℂ | ub < z.re},
            Complex.exp (innerProxyLog G i q hq ub z) = innerProxyScale G i q q hq ub z) ∧
          ∀ z ∈ fullCoupledDomain (rootClippedGeometry (A.test i).geometry) q,
            far.threshold.Ready (A.test i).path z.re →
            ‖innerProxyLog G i q hq ub z - innerFullLog G i q q hq z‖ ≤ logError.value z.re := by
  obtain ⟨defectFar, M, hM, hdefectBase, hdefect⟩ := exists_inner_defect_decay G I
  obtain ⟨ratioFar, D, hD, _, hratio⟩ := exists_inner_ratio_decay G I
  obtain ⟨control, hcontrolBase, hcontrol⟩ := exists_coupled_threshold_error_and_height
    (combineCoupledFarThreshold defectFar ratioFar) zero_lt_one
  obtain ⟨C₀, _, hcorrection⟩ := exists_zeroExtendedPathDefect_correction_bound
  obtain ⟨δ, hδ, hδlim, hcommon⟩ :=
    exists_areaCauchyTransform_common_decay_modulus (-1) 1 0 M (by norm_num) hM.le
  let ρ : ℝ → ℝ := fun u => D * Real.exp (-u) + δ u
  have hρ : ∀ u, 0 ≤ ρ u := fun u => add_nonneg (mul_nonneg hD.le (Real.exp_pos _).le) (hδ u)
  have hρlim : Tendsto ρ atTop (𝓝 0) := by
    simpa only [ρ, mul_zero, zero_add] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul D).add hδlim
  obtain ⟨smallStart, hsmallStart⟩ := eventually_atTop.mp
    (hρlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))
  obtain ⟨far, hfarBase, hfloor⟩ := exists_coupled_threshold_real_floor control smallStart
  let logError : VanishingModulus := ⟨fun u => 2 * ρ u,
    fun u => mul_nonneg (by norm_num) (hρ u), by simpa only [mul_zero] using hρlim.const_mul 2⟩
  refine ⟨far, ⟨δ, hδ, hδlim⟩, logError, 0, fun i u h => hdefectBase i u
    (combineCoupledFarThreshold_ready (hcontrolBase i u (hfarBase i u h))).1, ?_⟩
  intro i ub hub hwin hcutReady q hq
  let U := fullCoupledDomain (rootClippedGeometry (A.test i).geometry) q ∩ {z : ℂ | ub < z.re}
  have hU : IsOpen U := (innerFullGlue_local G i q hq q).2.2.1.inter
    (isOpen_lt continuous_const Complex.continuous_re)
  have hpath {z : ℂ} (hz : z ∈ fullCoupledDomain (rootClippedGeometry (A.test i).geometry) q) :
      ∃ sign j, z ∈ ((A.test i).geometry.room sign j).domain := by
    obtain ⟨sign, hsign⟩ := hz
    obtain ⟨j, _, hband, _⟩ := (rootClippedNarrowing (A.test i).geometry q).coupled_subset sign hsign
    exact ⟨sign, j, hband⟩
  have hparts {z : ℂ} (hz : z ∈ fullCoupledDomain (rootClippedGeometry (A.test i).geometry) q)
      (hready : far.threshold.Ready (A.test i).path z.re) :
      defectFar.threshold.Ready (A.test i).path z.re ∧
        ratioFar.threshold.Ready (A.test i).path z.re ∧
        (A.test i).geometry.error.value z.re ≤ 1 ∧ ρ z.re < 1 / 2 ∧
        (∀ sign j, z ∈ ((A.test i).geometry.room sign j).domain → |z.im| ≤ 1) := by
    obtain ⟨sign, j, hband⟩ := hpath hz
    have hstart := path_start_lt_of_band_mem (A.test i).geometry hband
    obtain ⟨hdefectReady, hratioReady⟩ :=
      combineCoupledFarThreshold_ready (hcontrolBase i z.re (hfarBase i z.re hready))
    obtain ⟨herror, hheight⟩ := hcontrol i z.re (hfarBase i z.re hready)
      ((A.test i).geometry.commonStart_lt_of_mem_room hband)
    exact ⟨hdefectReady, hratioReady, herror,
      hsmallStart z.re (hfloor i z.re hstart.le hready).le,
      fun sign' j' h => hheight sign' j' z rfl h⟩
  have hstrip : ∀ z ∈ U, ub < z.re ∧ z.im ∈ Icc (-1 : ℝ) 1 := by
    intro z hz
    obtain ⟨sign, j, hband⟩ := hpath hz.1
    exact ⟨hz.2, abs_le.mp ((hparts hz.1 (hcutReady z.re hz.2.le)).2.2.2.2 sign j hband)⟩
  have hstrip0 : ∀ z ∈ U, (0 : ℝ) < z.re ∧ z.im ∈ Icc (-1 : ℝ) 1 :=
    fun z hz => ⟨hub.trans_lt (hstrip z hz).1, (hstrip z hz).2⟩
  have hscale (l : Fin m) (hql : q ≤ l) :
      DifferentiableOn ℂ (innerProxyScale G i l q hq ub) U ∧
        ∀ z, ‖innerProxyScale G i l q hq ub z - innerFullScale G i l q hq z‖ ≤ δ z.re := by
    have hbound : ∀ z ∈ U, ‖pathDefect (innerFullScale G i l q hq) z‖ ≤ M * Real.exp (-z.re) :=
      fun z hz => (hdefect i l q hq z hql hz.1 (hwin.trans hz.2.le) (hparts hz.1 (hcutReady z.re hz.2.le)).1).1
    obtain ⟨hint, hhol, _, _, _⟩ := hcorrection U (innerFullScale G i l q hq) (-1) 1 ub M hU
      ((innerFullGlue_local G i q hq l).2.2.2.1.mono inter_subset_left) (by norm_num) hM.le
      hstrip hbound
    refine ⟨hhol, fun z => ?_⟩
    have hdifference : innerProxyScale G i l q hq ub z - innerFullScale G i l q hq z =
        -((Complex.I / 2) * areaCauchyTransform
          (zeroExtendedPathDefect U (innerFullScale G i l q hq)) z) := by
      simp only [innerProxyScale, innerScaleCorrection, U]
      ring
    rw [hdifference, norm_neg, norm_mul]
    calc
      _ ≤ ‖areaCauchyTransform (zeroExtendedPathDefect U (innerFullScale G i l q hq)) z‖ :=
        mul_le_of_le_one_left (norm_nonneg _) (by norm_num [norm_div])
      _ ≤ δ z.re := hcommon _ hint.aestronglyMeasurable
        (Eventually.of_forall (norm_zeroExtendedPathDefect_le hM.le hstrip0 hbound)) z
  obtain ⟨hscaleHol, hscaleErr⟩ := hscale q le_rfl
  have hrelative {z : ℂ} (hz : z ∈ fullCoupledDomain (rootClippedGeometry (A.test i).geometry) q)
      (hready : far.threshold.Ready (A.test i).path z.re) :
      ‖innerProxyScale G i q q hq ub z / Complex.exp (innerFullLog G i q q hq z) - 1‖ ≤
        ρ z.re := by
    obtain ⟨_, hratioReady, herror, _, _⟩ := hparts hz hready
    obtain ⟨sign, j, hband⟩ := hpath hz
    have hreference := (A.test i).geometry.reference_positive sign j q z.re hband.1
    have hden : 1 ≤ ‖Complex.exp (innerFullLog G i q q hq z)‖ := by
      rw [Complex.norm_exp]
      calc
        1 = Real.exp 0 := by simp
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith [innerFullLog_re_lower G hq le_rfl hz])
    have heq : innerProxyScale G i q q hq ub z / Complex.exp (innerFullLog G i q q hq z) - 1 =
        (innerFullScale G i q q hq z / Complex.exp (innerFullLog G i q q hq z) - 1) +
          (innerProxyScale G i q q hq ub z - innerFullScale G i q q hq z) /
            Complex.exp (innerFullLog G i q q hq z) := by ring
    rw [heq]
    calc
      _ ≤ ‖innerFullScale G i q q hq z / Complex.exp (innerFullLog G i q q hq z) - 1‖ +
          ‖(innerProxyScale G i q q hq ub z - innerFullScale G i q q hq z) /
            Complex.exp (innerFullLog G i q q hq z)‖ := norm_add_le _ _
      _ ≤ D * Real.exp (-z.re) + δ z.re := add_le_add (hratio i q hq z hz hratioReady)
        (by rw [norm_div]; exact (div_le_self (norm_nonneg _) hden).trans (hscaleErr z))
  have hsmall {z : ℂ} (hz : z ∈ fullCoupledDomain (rootClippedGeometry (A.test i).geometry) q)
      (hready : far.threshold.Ready (A.test i).path z.re) :
      ‖innerProxyScale G i q q hq ub z / Complex.exp (innerFullLog G i q q hq z) - 1‖ ≤
        (1 : ℝ) / 2 :=
    (hrelative hz hready).trans (hparts hz hready).2.2.2.1.le
  obtain ⟨_, hlog, hidentity, _⟩ := perturbedLogarithm_properties hU
    (((innerFullGlue_local G i q hq q).2.2.2.2.continuousOn).mono inter_subset_left) hscaleHol
    (fun z hz => hsmall hz.1 (hcutReady z.re hz.2.le))
  refine ⟨fun l hql => ⟨(hscale l hql).1.analyticOnNhd hU,
    fun z _ _ => (hscale l hql).2 z⟩, hlog, hidentity, ?_⟩
  intro z hz hready
  have hlift : ‖innerProxyLog G i q hq ub z - innerFullLog G i q q hq z‖ ≤
      2 * ‖innerProxyScale G i q q hq ub z / Complex.exp (innerFullLog G i q q hq z) - 1‖ := by
    simpa only [innerProxyLog, perturbedLogarithm, add_sub_cancel_left] using
      norm_log_le_two_mul_norm_sub_one (hsmall hz hready)
  exact hlift.trans (mul_le_mul_of_nonneg_left (hrelative hz hready) (by norm_num))

end Hilbert16.Separation

#print axioms Hilbert16.Separation.innerFullLog_re_lower
#print axioms Hilbert16.Separation.exists_inner_ratio_decay
#print axioms Hilbert16.Separation.exists_inner_corrections
