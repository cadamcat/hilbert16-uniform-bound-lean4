import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.CompatibleRates
import Hilbert16.Separation.CutoffFringe
import Hilbert16.Separation.DefectPropagation
import Hilbert16.Separation.ForwardCuts
import Hilbert16.Separation.ForwardDomains
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.ProxyCorrections
import Hilbert16.Separation.RawLogGluing
import Hilbert16.Separation.RootNarrowing
import Hilbert16.Separation.SecondaryCosine
import Hilbert16.Separation.TailNarrowing
/-!
Uniform comparisons for the corrected coupled scales and their barrier.
Convex interpolation preserves the original angular norm bounds, and a
positive real part of the corrected logarithm controls the power denominator.
These are the comparison estimates used in §3, lines 413–433.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators

namespace Hilbert16.Separation

/-- A nonnegative real power of a logarithm of norm at least one has
an exponential denominator of norm at least one. -/
theorem one_le_norm_exp_real_mul_log {L : ℂ} {K : ℝ}
    (hL : 1 ≤ L.re) (hK : 0 ≤ K) :
    1 ≤ ‖Complex.exp ((K : ℂ) * Complex.log L)‖ := by
  have hnorm : 1 ≤ ‖L‖ := hL.trans (Complex.re_le_norm L)
  rw [Complex.norm_exp]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.log_re]
  simpa only [Real.exp_zero] using
    Real.exp_le_exp.mpr (mul_nonneg hK (Real.log_nonneg hnorm))

/-- The full corrected barrier has one norm bound whenever every retained
scale has that bound and its logarithm lies in the positive half-plane. -/
theorem norm_barrier_le_of_norm_bounds {m : ℕ} (p : Fin m)
    (scale : Fin m → ℂ) (L : ℂ) {W K M : ℝ}
    (hW : 0 ≤ W) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hscale : ∀ r, p ≤ r → ‖scale r‖ ≤ M) (hL : 1 ≤ L.re) :
    ‖scale p - (W : ℂ) * ∑ r ∈ Finset.univ.filter (p < ·), scale r -
      scale p / Complex.exp ((K : ℂ) * Complex.log L)‖ ≤ (2 + W * m) * M := by
  have hsum : ‖∑ r ∈ Finset.univ.filter (p < ·), scale r‖ ≤ (m : ℝ) * M := by
    calc
      _ ≤ ∑ r ∈ Finset.univ.filter (p < ·), ‖scale r‖ := norm_sum_le _ _
      _ ≤ ∑ _r ∈ Finset.univ.filter (p < ·), M :=
        Finset.sum_le_sum fun r hr => hscale r (Finset.mem_filter.mp hr).2.le
      _ ≤ ∑ _r : Fin m, M := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun _ _ _ => hM)
      _ = _ := by simp
  have hweighted : ‖(W : ℂ) * ∑ r ∈ Finset.univ.filter (p < ·), scale r‖ ≤
      W * ((m : ℝ) * M) := by
    rw [norm_mul, Complex.norm_of_nonneg hW]
    exact mul_le_mul_of_nonneg_left hsum hW
  have hquotient : ‖scale p / Complex.exp ((K : ℂ) * Complex.log L)‖ ≤ M := by
    rw [norm_div]
    exact (div_le_self (norm_nonneg _) (one_le_norm_exp_real_mul_log hL hK)).trans
      (hscale p le_rfl)
  calc
    _ ≤ ‖scale p - (W : ℂ) * ∑ r ∈ Finset.univ.filter (p < ·), scale r‖ +
        ‖scale p / Complex.exp ((K : ℂ) * Complex.log L)‖ := norm_sub_le _ _
    _ ≤ (‖scale p‖ + ‖(W : ℂ) * ∑ r ∈ Finset.univ.filter (p < ·), scale r‖) + M :=
      add_le_add (norm_sub_le _ _) hquotient
    _ ≤ (M + W * ((m : ℝ) * M)) + M :=
      add_le_add (add_le_add (hscale p le_rfl) hweighted) le_rfl
    _ = _ := by ring

private theorem norm_interpolation_le {a b : ℂ} {θ M : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) :
    ‖(1 - (θ : ℂ)) * a + (θ : ℂ) * b‖ ≤ M := by
  have hleft : ‖1 - (θ : ℂ)‖ = 1 - θ := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_of_nonneg (sub_nonneg.mpr hθ.2)]
  calc
    _ ≤ ‖(1 - (θ : ℂ)) * a‖ + ‖(θ : ℂ) * b‖ := norm_add_le _ _
    _ = (1 - θ) * ‖a‖ + θ * ‖b‖ := by
      rw [norm_mul, norm_mul, hleft, Complex.norm_of_nonneg hθ.1]
    _ ≤ (1 - θ) * M + θ * M := add_le_add
      (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hθ.2))
      (mul_le_mul_of_nonneg_left hb hθ.1)
    _ = M := by ring

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Actual selected interpolation, including the pure-piece collar
endpoints, preserves the uniform original-band exponential norm bound. -/
theorem fullCoupledRate_norm_le_reference (Q : CoupledQuantitativeControl G)
    {i : ι} {r : Fin m} {z : ℂ} (hpr : p ≤ r)
    (hz : z ∈ fullCoupledDomain (A.test i).geometry p)
    (horder : Antitone (fun l => (A.test i).path.referenceLog l z.re))
    (herr : (A.test i).geometry.error.value z.re ≤ 1) :
    ‖fullCoupledRate G i r z‖ ≤ Real.exp ((A.test i).path.referenceLog p z.re + 1) := by
  obtain ⟨sign, hsign⟩ := hz
  rw [fullCoupledRate_eqOn Q i sign r hpr hsign]
  rcases (G.packet i sign).cover z hsign with ⟨j, hjp, hpiece⟩ | ⟨j, hj, hcollar⟩
  · rw [((G.packet i sign).closed_rate_local j hjp r z hpr hpiece hsign).eq_of_nhds]
    exact band_scale_norm_le_exp (A.test i).geometry hpiece.1 hjp hpr horder herr
  · have hjnext : j.val + 1 < m := by have := p.isLt; change j.val < p.val at hj; omega
    have hnext := (collar_inward_next (A.test i).geometry hjnext hcollar).1
    have hnextp : (⟨j.val + 1, hjnext⟩ : Fin m) ≤ p := Nat.succ_le_of_lt hj
    obtain ⟨θ, hθ, heq⟩ := ((G.packet i sign).joinRule j hj).real_range z hcollar
    rw [(G.packet i sign).rate_interpolation j hj r z hpr hcollar hsign, ← heq]
    exact norm_interpolation_le hθ
      (band_scale_norm_le_exp (A.test i).geometry hcollar.1 hj.le hpr horder herr)
      (band_scale_norm_le_exp (A.test i).geometry hnext hnextp hpr horder herr)

/-- The actual compatible corrected rates define the analytic barrier
before its positive component and outer sides are selected. -/
noncomputable def correctedCoupledBarrier (G : CoupledFamily A E p ell)
    (i : ι) (ub W K : ℝ) (z : ℂ) : ℂ :=
  correctedFullCoupledRate G i ub p z - (W : ℂ) *
    ∑ r ∈ Finset.univ.filter (p < ·), correctedFullCoupledRate G i ub r z -
      correctedFullCoupledRate G i ub p z /
        Complex.exp ((K : ℂ) * Complex.log (correctedCoupledLogarithm G i ub p z))

/-- Absolute correction errors at most one give a positive-real lifted
logarithm and uniform scale and barrier comparisons for arbitrary approximants
on the clipped domain. -/
theorem fullCoupled_proxy_comparisons (Q : CoupledQuantitativeControl G)
    {i : ι} {W K : ℝ} {z : ℂ} (scale : Fin m → ℂ) (L : ℂ)
    (hz : z ∈ fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p)
    (horder : Antitone (fun l => (A.test i).path.referenceLog l z.re))
    (herr : (A.test i).geometry.error.value z.re ≤ 1)
    (href : 3 ≤ (A.test i).path.referenceLog p z.re)
    (hW : 0 ≤ W) (hK : 0 ≤ K)
    (hscale : ∀ r, p ≤ r →
      ‖scale r - fullCoupledRate G i r z‖ ≤ 1)
    (hlog : ‖L - fullRawLog G i p z‖ ≤ 1) :
    1 ≤ L.re ∧
      (∀ r, p ≤ r → ‖scale r‖ ≤
        (Real.exp 1 + 1) * (A.test i).path.scale p z.re) ∧
      ‖scale p - (W : ℂ) * ∑ r ∈ Finset.univ.filter (p < ·), scale r -
        scale p / Complex.exp ((K : ℂ) * Complex.log L)‖ ≤
        ((2 + W * m) * (Real.exp 1 + 1)) * (A.test i).path.scale p z.re := by
  have hraw := fullRawLog_re_lower G le_rfl hz
  have hlogRe := (abs_le.mp ((Complex.abs_re_le_norm _).trans hlog)).1
  simp only [Complex.sub_re] at hlogRe
  have hpositive : 1 ≤ L.re := by linarith
  have horiginal : z ∈ fullCoupledDomain (A.test i).geometry p := by
    obtain ⟨sign, hsign⟩ := hz
    exact ⟨sign, (rootClippedNarrowing (A.test i).geometry p).coupled_subset sign hsign⟩
  have hrefScale : 1 ≤ (A.test i).path.scale p z.re := by
    unfold FreePath.scale
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (show 0 ≤ _ by linarith)
  have hbound (r : Fin m) (hpr : p ≤ r) :
      ‖scale r‖ ≤
        (Real.exp 1 + 1) * (A.test i).path.scale p z.re := by
    calc
      _ ≤ ‖scale r - fullCoupledRate G i r z‖ +
          ‖fullCoupledRate G i r z‖ := by
        simpa only [sub_add_cancel] using norm_add_le
          (scale r - fullCoupledRate G i r z)
          (fullCoupledRate G i r z)
      _ ≤ 1 + Real.exp ((A.test i).path.referenceLog p z.re + 1) :=
        add_le_add (hscale r hpr) (fullCoupledRate_norm_le_reference Q hpr horiginal horder herr)
      _ ≤ _ := by
        rw [Real.exp_add]
        change 1 + (A.test i).path.scale p z.re * Real.exp 1 ≤ _
        nlinarith
  refine ⟨hpositive, hbound, ?_⟩
  have hM : 0 ≤ (Real.exp 1 + 1) * (A.test i).path.scale p z.re := by
    exact mul_nonneg (by positivity) (Real.exp_pos _).le
  simpa only [mul_assoc] using
    norm_barrier_le_of_norm_bounds p (fun r => scale r)
      L hW hK hM hbound hpositive

/-- Absolute correction errors at most one give a positive-real lifted
logarithm and uniform scale and barrier comparisons on the clipped domain. -/
theorem correctedCoupled_proxy_comparisons (Q : CoupledQuantitativeControl G)
    {i : ι} {ub W K : ℝ} {z : ℂ}
    (hz : z ∈ fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p)
    (horder : Antitone (fun l => (A.test i).path.referenceLog l z.re))
    (herr : (A.test i).geometry.error.value z.re ≤ 1)
    (href : 3 ≤ (A.test i).path.referenceLog p z.re)
    (hW : 0 ≤ W) (hK : 0 ≤ K)
    (hscale : ∀ r, p ≤ r →
      ‖correctedFullCoupledRate G i ub r z - fullCoupledRate G i r z‖ ≤ 1)
    (hlog : ‖correctedCoupledLogarithm G i ub p z - fullRawLog G i p z‖ ≤ 1) :
    1 ≤ (correctedCoupledLogarithm G i ub p z).re ∧
      (∀ r, p ≤ r → ‖correctedFullCoupledRate G i ub r z‖ ≤
        (Real.exp 1 + 1) * (A.test i).path.scale p z.re) ∧
      ‖correctedCoupledBarrier G i ub W K z‖ ≤
        ((2 + W * m) * (Real.exp 1 + 1)) * (A.test i).path.scale p z.re := by
  exact fullCoupled_proxy_comparisons Q (fun r => correctedFullCoupledRate G i ub r z)
    (correctedCoupledLogarithm G i ub p z) hz horder herr href hW hK hscale hlog

/-- One permitted threshold gives the scale and barrier comparisons for
every approximant with a prescribed common vanishing absolute correction error.
The comparison constant precedes all members, cuts and side powers. -/
theorem exists_fullCoupled_comparison_threshold (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (error : VanishingModulus) (weightBound : ℝ) :
    ∃ (far : CoupledFarThreshold G) (D : ℝ), 0 < D ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i (W K : ℝ) (z : ℂ) (scale : Fin m → ℂ) (L : ℂ),
        z ∈ fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p →
        far.threshold.Ready (A.test i).path z.re →
        0 ≤ W → W ≤ weightBound → 0 ≤ K →
        (∀ r, p ≤ r →
          ‖scale r - fullCoupledRate G i r z‖ ≤ error.value z.re) →
        ‖L - fullRawLog G i p z‖ ≤ error.value z.re →
        1 ≤ L.re ∧
          (∀ r, p ≤ r → ‖scale r‖ ≤ D * (A.test i).path.scale p z.re) ∧
          ‖scale p - (W : ℂ) * ∑ r ∈ Finset.univ.filter (p < ·), scale r -
        scale p / Complex.exp ((K : ℂ) * Complex.log L)‖ ≤ D * (A.test i).path.scale p z.re := by
  obtain ⟨base, hbase, hgeometry⟩ := exists_coupled_threshold_error_and_height Q.far zero_lt_one
  obtain ⟨U, hU⟩ := eventually_atTop.mp
    (error.tends_zero.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨clock, hclockBase, hfloor⟩ := exists_coupled_threshold_real_floor base U
  let far := enlargeCoupledFarThreshold clock 3
  let D := (2 + |weightBound| * (m : ℝ)) * (Real.exp 1 + 1)
  have hfactor : 0 ≤ |weightBound| * (m : ℝ) := mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
  have hD : 0 < D := mul_pos (by linarith) (by positivity)
  refine ⟨far, D, hD,
    fun i u h => hbase i u (hclockBase i u (raiseComparisonThreshold_ready_base h)), ?_⟩
  intro i W K z scale L hz hready hW hWupper hK hscale hlog
  obtain ⟨sign, hsign⟩ := hz
  have horiginal := (rootClippedNarrowing (A.test i).geometry p).coupled_subset sign hsign
  have hpath := path_start_lt_of_coupledDomain_mem (A.test i).geometry horiginal
  have hclockReady := raiseComparisonThreshold_ready_base hready
  have hbaseReady := hclockBase i z.re hclockReady
  have herr := (hgeometry i z.re hbaseReady
    ((A.test i).geometry.commonStart_lt_of_mem_coupledDomain horiginal)).1
  have hsmall := (hU z.re (hfloor i z.re hpath.le hclockReady).le).le
  obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons p
  have href := raiseComparisonThreshold_level hready he
  rw [hexpr] at href
  change 3 ≤ (A.test i).path.referenceLog p z.re at href
  obtain ⟨hpositive, hscales, hbarrier⟩ := fullCoupled_proxy_comparisons Q scale L
    ⟨sign, hsign⟩ (referenceLog_antitone_of_enlarged_ready clock (by norm_num) hready)
    herr href hW hK (fun r hr => (hscale r hr).trans hsmall) (hlog.trans hsmall)
  have hrefNonneg : 0 ≤ (A.test i).path.scale p z.re := (Real.exp_pos _).le
  have hcoefficient : 2 + W * (m : ℝ) ≤ 2 + |weightBound| * (m : ℝ) :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (hWupper.trans (le_abs_self _)) (Nat.cast_nonneg _))
  have hcommon : (Real.exp 1 + 1) ≤ D := by
    dsimp only [D]
    nlinarith [Real.exp_pos (1 : ℝ)]
  refine ⟨hpositive, fun r hr => (hscales r hr).trans
    (mul_le_mul_of_nonneg_right hcommon hrefNonneg), ?_⟩
  exact hbarrier.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcoefficient (by positivity)) hrefNonneg)

/-- One permitted threshold gives the scale and barrier comparisons for
every cut with a prescribed common vanishing absolute correction error.
The comparison constant precedes all members, cuts and side powers. -/
theorem exists_correctedCoupled_comparison_threshold (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (error : VanishingModulus) (weightBound : ℝ) :
    ∃ (far : CoupledFarThreshold G) (D : ℝ), 0 < D ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i ub W K z,
        z ∈ fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p →
        far.threshold.Ready (A.test i).path z.re →
        0 ≤ W → W ≤ weightBound → 0 ≤ K →
        (∀ r, p ≤ r →
          ‖correctedFullCoupledRate G i ub r z - fullCoupledRate G i r z‖ ≤ error.value z.re) →
        ‖correctedCoupledLogarithm G i ub p z - fullRawLog G i p z‖ ≤ error.value z.re →
        1 ≤ (correctedCoupledLogarithm G i ub p z).re ∧
          (∀ r, p ≤ r → ‖correctedFullCoupledRate G i ub r z‖ ≤ D * (A.test i).path.scale p z.re) ∧
          ‖correctedCoupledBarrier G i ub W K z‖ ≤ D * (A.test i).path.scale p z.re := by
  obtain ⟨far, D, hD, hbase, hcomparison⟩ :=
    exists_fullCoupled_comparison_threshold G Q error weightBound
  refine ⟨far, D, hD, hbase, ?_⟩
  intro i ub W K z hz hready hW hWupper hK hscale hlog
  exact hcomparison i W K z (fun r => correctedFullCoupledRate G i ub r z)
    (correctedCoupledLogarithm G i ub p z) hz hready hW hWupper hK hscale hlog

/-- Continuity on an admitted full closure extends the logarithm floor
and both comparison bounds to that closure. Positive-real logarithms keep
the barrier's principal logarithm continuous there. -/
theorem correctedCoupled_comparisons_on_closure (G : CoupledFamily A E p ell)
    (i : ι) (ub W K D : ℝ) {V : Set ℂ}
    (hscaleContinuous : ∀ r, p ≤ r →
      ContinuousOn (correctedFullCoupledRate G i ub r) (closure V))
    (hlogContinuous : ContinuousOn (correctedCoupledLogarithm G i ub p) (closure V))
    (hpositive : ∀ z ∈ V, 1 ≤ (correctedCoupledLogarithm G i ub p z).re)
    (hscale : ∀ r, p ≤ r → ∀ z ∈ V,
      ‖correctedFullCoupledRate G i ub r z‖ ≤ D * (A.test i).path.scale p z.re)
    (hbarrier : ∀ z ∈ V,
      ‖correctedCoupledBarrier G i ub W K z‖ ≤ D * (A.test i).path.scale p z.re) :
    ∀ z ∈ closure V, 1 ≤ (correctedCoupledLogarithm G i ub p z).re ∧
      (∀ r, p ≤ r → ‖correctedFullCoupledRate G i ub r z‖ ≤ D * (A.test i).path.scale p z.re) ∧
      ‖correctedCoupledBarrier G i ub W K z‖ ≤ D * (A.test i).path.scale p z.re := by
  have hpositiveClosure : ∀ z ∈ closure V,
      1 ≤ (correctedCoupledLogarithm G i ub p z).re :=
    le_on_closure hpositive continuousOn_const
      (Complex.continuous_re.comp_continuousOn hlogContinuous)
  have hreference : Continuous (fun z : ℂ => D * (A.test i).path.scale p z.re) :=
    continuous_const.mul (Real.continuous_exp.comp
      (((A.test i).path.referenceLog_smooth p).continuous.comp Complex.continuous_re))
  have hlog := hlogContinuous.clog (fun z hz => Complex.mem_slitPlane_iff.mpr
    (Or.inl (zero_lt_one.trans_le (hpositiveClosure z hz))))
  have hden : ContinuousOn (fun z => Complex.exp
      ((K : ℂ) * Complex.log (correctedCoupledLogarithm G i ub p z))) (closure V) :=
    Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hlog)
  have hsum : ContinuousOn
      (fun z => ∑ r ∈ Finset.univ.filter (p < ·), correctedFullCoupledRate G i ub r z)
      (closure V) := continuousOn_finsetSum _
    (fun r hr => hscaleContinuous r (Finset.mem_filter.mp hr).2.le)
  have hbarrierContinuous : ContinuousOn (correctedCoupledBarrier G i ub W K) (closure V) :=
    ((hscaleContinuous p le_rfl).sub (continuousOn_const.mul hsum)).sub
      ((hscaleContinuous p le_rfl).div hden (fun z _ => Complex.exp_ne_zero _))
  intro z hz
  exact ⟨hpositiveClosure z hz, fun r hr => le_on_closure (hscale r hr)
    (hscaleContinuous r hr).norm hreference.continuousOn hz,
    le_on_closure hbarrier hbarrierContinuous.norm hreference.continuousOn hz⟩

end Hilbert16.Separation

#print axioms Hilbert16.Separation.one_le_norm_exp_real_mul_log
#print axioms Hilbert16.Separation.norm_barrier_le_of_norm_bounds
#print axioms Hilbert16.Separation.fullCoupledRate_norm_le_reference
#print axioms Hilbert16.Separation.fullCoupled_proxy_comparisons
#print axioms Hilbert16.Separation.correctedCoupled_proxy_comparisons
#print axioms Hilbert16.Separation.exists_fullCoupled_comparison_threshold
#print axioms Hilbert16.Separation.exists_correctedCoupled_comparison_threshold
#print axioms Hilbert16.Separation.correctedCoupled_comparisons_on_closure
