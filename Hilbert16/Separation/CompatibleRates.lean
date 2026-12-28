import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.CutoffFringe
import Hilbert16.Separation.DefectCorrection
import Hilbert16.Separation.ExponentialInterpolation
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.LogLift
import Hilbert16.Separation.RateCorrection
import Hilbert16.Separation.RawLogGluing
import Hilbert16.Separation.RawLogarithms
import Hilbert16.Separation.RootNarrowing
/-!
The actual corrected retained rates have compatible analytic logarithms
near their prescribed full raw logarithms. Common absolute and relative
error moduli work on all sufficiently far clipped cuts, as in §3,
lines 413–422.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Convex interpolation preserves the reference real-part lower bound
at every retained index, including closed pure-piece collar endpoints. -/
theorem fullRawLog_re_lower (G : CoupledFamily A E p ell)
    {i : ι} {r : Fin m} {z : ℂ} (hpr : p ≤ r)
    (hz : z ∈ fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p) :
    (A.test i).path.referenceLog r z.re - (A.test i).geometry.error.value z.re ≤
      (fullRawLog G i r z).re := by
  obtain ⟨sign, hsign⟩ := hz
  have horiginal := (rootClippedNarrowing (A.test i).geometry p).coupled_subset sign hsign
  have hband (j : Fin m) (hjp : j ≤ p)
      (hmem : z ∈ ((A.test i).geometry.room sign j).domain) :
      (A.test i).path.referenceLog r z.re - (A.test i).geometry.error.value z.re ≤
        (((A.test i).geometry.determination sign j).logarithm r z).re := by
    have h := (abs_le.mp ((A.test i).geometry.angular_real sign j r z
      (hjp.trans hpr) hmem)).1
    linarith
  rcases (G.packet i sign).cover z horiginal with ⟨j, hjp, hpiece⟩ | ⟨j, hj, hcollar⟩
  · have hlog : fullRawLog G i r z =
        ((A.test i).geometry.determination sign j).logarithm r z :=
      (fullRawLog_eqOn G i sign r hsign).trans
        (rawLateralLog_eventuallyEq_on_closed_piece G hjp hpiece r).eq_of_nhds
    rw [hlog]
    exact hband j hjp hpiece.1
  · have hjnext : j.val + 1 < m := by have := p.isLt; change j.val < p.val at hj; omega
    let next : Fin m := ⟨j.val + 1, hjnext⟩
    have hnext := (collar_inward_next (A.test i).geometry hjnext hcollar).1
    have hnextp : next ≤ p := by change j.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hj
    have ha := hband j hj.le hcollar.1
    have hb := hband next hnextp hnext
    obtain ⟨θ, hθ, heq⟩ := ((G.packet i sign).joinRule j hj).real_range z hcollar
    rw [fullRawLog_on_collar G hj hcollar hsign r, ← heq]
    simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.ofReal_re, Complex.one_im, Complex.ofReal_im, sub_self, zero_mul, sub_zero]
    have hfirst := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hθ.2)
    have hsecond := mul_le_mul_of_nonneg_left hb hθ.1
    nlinarith

/-- Once the angular real-part error is at most one, a retained raw
exponential has norm at least one on the whole clipped union. -/
theorem one_le_norm_exp_fullRawLog (G : CoupledFamily A E p ell)
    {i : ι} {r : Fin m} {z : ℂ} (hpr : p ≤ r)
    (hz : z ∈ fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p)
    (herror : (A.test i).geometry.error.value z.re ≤ 1) :
    1 ≤ ‖Complex.exp (fullRawLog G i r z)‖ := by
  have hraw := fullRawLog_re_lower G hpr hz
  obtain ⟨sign, hsign⟩ := hz
  obtain ⟨j, _, hband, _⟩ :=
    (rootClippedNarrowing (A.test i).geometry p).coupled_subset sign hsign
  have hpositive := (A.test i).geometry.reference_positive sign j r z.re hband.1
  rw [Complex.norm_exp]
  calc
    1 = Real.exp 0 := by simp
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

/-- Subtract the actual area Cauchy correction formed on the original
full coupled cut, before restricting to the clipped cut. -/
noncomputable def correctedFullCoupledRate (G : CoupledFamily A E p ell)
    (i : ι) (ub : ℝ) (r : Fin m) (z : ℂ) : ℂ :=
  fullCoupledRate G i r z - (Complex.I / 2) * areaCauchyTransform
    (zeroExtendedPathDefect
      (fullCoupledDomain (A.test i).geometry p ∩ {w : ℂ | ub < w.re})
      (fullCoupledRate G i r)) z

/-- The compatible lift of the actual corrected retained rate. -/
noncomputable def liftedFullCoupledLogarithm (G : CoupledFamily A E p ell)
    (i : ι) (ub : ℝ) (r : Fin m) : ℂ → ℂ :=
  perturbedLogarithm (fullRawLog G i r) (correctedFullCoupledRate G i ub r)

/-- The actual corrected retained rates and their compatible logarithms
are analytic on every ready clipped cut beyond one common floor in the
forward window. The
exact exponential identity and both absolute approximations have moduli
common to all members, retained indices and cuts. -/
theorem exists_compatible_retained_corrections_on_ready_cuts (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) :
    ∃ (far : CoupledFarThreshold G) (K : ℝ) (scaleError logError : VanishingModulus)
      (cutFloor : ℝ), 0 < K ∧ 0 ≤ cutFloor ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i (ub : ℝ), cutFloor ≤ ub → (A.test i).workingAnchor - R.backstep ≤ ub →
        (∀ u, ub ≤ u → far.threshold.Ready (A.test i).path u) →
        ∀ r : Fin m, p ≤ r →
        let U := fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩
          {z : ℂ | ub < z.re}
        (∀ z ∈ U, far.threshold.Ready (A.test i).path z.re) ∧
        AnalyticOnNhd ℂ (correctedFullCoupledRate G i ub r) U ∧
        AnalyticOnNhd ℂ (liftedFullCoupledLogarithm G i ub r) U ∧
        (∀ z ∈ U, Complex.exp (liftedFullCoupledLogarithm G i ub r z) =
          correctedFullCoupledRate G i ub r z) ∧
        (∀ z ∈ U, ‖correctedFullCoupledRate G i ub r z - fullCoupledRate G i r z‖ ≤
          scaleError.value z.re) ∧
        (∀ z ∈ U, ‖liftedFullCoupledLogarithm G i ub r z - fullRawLog G i r z‖ ≤
          logError.value z.re) ∧
        (∀ z, ‖correctedFullCoupledRate G i ub r z - fullCoupledRate G i r z‖ ≤
          K * Real.exp (-ub)) := by
  obtain ⟨rateFar, K, δ, hK, hRateQ, hcorrection⟩ :=
    exists_fullCoupledRate_correction_common_error_on_ready_cuts G Q
  obtain ⟨ratioFar, D, hD, _, hratio⟩ := exists_fullCoupledRate_exp_rawLog_ratio_decay G Q
  let base := combineCoupledFarThreshold rateFar ratioFar
  obtain ⟨far, hbase, hcontrol⟩ := exists_coupled_threshold_error_and_height base zero_lt_one
  let ρ : ℝ → ℝ := fun u => D * Real.exp (-u) + δ.value u
  have hρ : ∀ u, 0 ≤ ρ u := fun u =>
    add_nonneg (mul_nonneg hD.le (Real.exp_pos _).le) (δ.nonnegative u)
  have hρlim : Tendsto ρ atTop (𝓝 0) := by
    simpa only [ρ, mul_zero, zero_add] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul D).add δ.tends_zero
  let logError : VanishingModulus := ⟨fun u => 2 * ρ u,
    fun u => mul_nonneg (by norm_num) (hρ u), by
      simpa only [mul_zero] using hρlim.const_mul 2⟩
  obtain ⟨smallStart, hsmallStart⟩ := eventually_atTop.mp
    (hρlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))
  refine ⟨far, K, δ, logError, max smallStart 0, hK, le_max_right _ _,
    fun i u h => hRateQ i u (combineCoupledFarThreshold_ready (hbase i u h)).1, ?_⟩
  intro i ub hub hanchor hcutReady r hpr
  let U := fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩
    {z : ℂ | ub < z.re}
  let V := fullCoupledDomain (A.test i).geometry p ∩ {z : ℂ | ub < z.re}
  let a := zeroExtendedPathDefect V (fullCoupledRate G i r)
  have hU : IsOpen U := (rootClipped_fullCoupledDomain_isOpen Q i).inter
    (isOpen_lt continuous_const Complex.continuous_re)
  have hUV : U ⊆ V := by
    rintro z ⟨⟨sign, hz⟩, hcut⟩
    exact ⟨⟨sign, (rootClippedNarrowing (A.test i).geometry p).coupled_subset sign hz⟩, hcut⟩
  have hready {z : ℂ} (hz : z ∈ U) : far.threshold.Ready (A.test i).path z.re :=
    hcutReady z.re hz.2.le
  have hρsmall {z : ℂ} (hz : z ∈ U) : ρ z.re ≤ 1 / 2 :=
    (hsmallStart z.re ((le_max_left _ _).trans (hub.trans hz.2.le))).le
  obtain ⟨_, hhol, _, hcutBound, herrorBound⟩ :=
    hcorrection i ub ((le_max_right _ _).trans hub) hanchor
      (fun u hu => (combineCoupledFarThreshold_ready (hbase i u (hcutReady u hu))).1) r hpr
  have hdifference (z : ℂ) :
      correctedFullCoupledRate G i ub r z - fullCoupledRate G i r z =
        -((Complex.I / 2) * areaCauchyTransform a z) := by
    dsimp only [correctedFullCoupledRate, a, V]
    ring
  have herror (z : ℂ) :
      ‖correctedFullCoupledRate G i ub r z - fullCoupledRate G i r z‖ ≤ δ.value z.re := by
    rw [hdifference z, norm_neg]
    exact herrorBound z
  have hscale : DifferentiableOn ℂ (correctedFullCoupledRate G i ub r) U := hhol.mono hUV
  have hrelative (z : ℂ) (hz : z ∈ U) :
      ‖correctedFullCoupledRate G i ub r z / Complex.exp (fullRawLog G i r z) - 1‖ ≤
        ρ z.re := by
    obtain ⟨sign, hsign⟩ := hz.1
    have hpath := (A.test i).geometry.commonStart_lt_of_mem_coupledDomain
      ((rootClippedNarrowing (A.test i).geometry p).coupled_subset sign hsign)
    have hden := one_le_norm_exp_fullRawLog G hpr hz.1
      (hcontrol i z.re (hready hz) hpath).1
    have heq : correctedFullCoupledRate G i ub r z / Complex.exp (fullRawLog G i r z) - 1 =
        (fullCoupledRate G i r z / Complex.exp (fullRawLog G i r z) - 1) +
          (correctedFullCoupledRate G i ub r z - fullCoupledRate G i r z) /
            Complex.exp (fullRawLog G i r z) := by ring
    rw [heq]
    calc
      _ ≤ ‖fullCoupledRate G i r z / Complex.exp (fullRawLog G i r z) - 1‖ +
          ‖(correctedFullCoupledRate G i ub r z - fullCoupledRate G i r z) /
            Complex.exp (fullRawLog G i r z)‖ := norm_add_le _ _
      _ ≤ D * Real.exp (-z.re) + δ.value z.re := add_le_add
        (hratio i r z hpr hz.1 (combineCoupledFarThreshold_ready (hbase i z.re (hready hz))).2)
        (by rw [norm_div]; exact (div_le_self (norm_nonneg _) hden).trans (herror z))
      _ = _ := rfl
  obtain ⟨_, hlog, hidentity, hlogBound⟩ := perturbedLogarithm_properties hU
    (((contDiffOn_fullRawLog Q i r).continuousOn).mono inter_subset_left) hscale
    (fun z hz => (hrelative z hz).trans (hρsmall hz))
  refine ⟨fun z hz => hready hz, hscale.analyticOnNhd hU, hlog, hidentity,
    fun z _ => herror z, ?_, ?_⟩
  · intro z hz
    exact (hlogBound z hz).trans (mul_le_mul_of_nonneg_left (hrelative z hz) (by norm_num))
  · intro z
    rw [hdifference z, norm_neg]
    exact hcutBound z

/-- Compatible corrections on all sufficiently late cuts, obtained from
one common cut floor and eventual readiness. -/
theorem exists_compatible_retained_corrections (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) :
    ∃ (far : CoupledFarThreshold G) (K : ℝ) (scaleError logError : VanishingModulus), 0 < K ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i, ∃ start : ℝ, 0 ≤ start ∧ ∀ ub : ℝ, start ≤ ub → ∀ r : Fin m, p ≤ r →
        let U := fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩
          {z : ℂ | ub < z.re}
        (∀ z ∈ U, far.threshold.Ready (A.test i).path z.re) ∧
        AnalyticOnNhd ℂ (correctedFullCoupledRate G i ub r) U ∧
        AnalyticOnNhd ℂ (liftedFullCoupledLogarithm G i ub r) U ∧
        (∀ z ∈ U, Complex.exp (liftedFullCoupledLogarithm G i ub r z) =
          correctedFullCoupledRate G i ub r z) ∧
        (∀ z ∈ U, ‖correctedFullCoupledRate G i ub r z - fullCoupledRate G i r z‖ ≤
          scaleError.value z.re) ∧
        (∀ z ∈ U, ‖liftedFullCoupledLogarithm G i ub r z - fullRawLog G i r z‖ ≤
          logError.value z.re) ∧
        (∀ z, ‖correctedFullCoupledRate G i ub r z - fullCoupledRate G i r z‖ ≤
          K * Real.exp (-ub)) := by
  obtain ⟨far, K, scaleError, logError, cutFloor, hK, hcutFloor, hQ, hcorrection⟩ :=
    exists_compatible_retained_corrections_on_ready_cuts G Q
  refine ⟨far, K, scaleError, logError, hK, hQ, ?_⟩
  intro i
  obtain ⟨readyStart, hreadyStart⟩ :=
    eventually_atTop.mp (eventually_ready_coupledFarThreshold far i)
  refine ⟨max (max cutFloor readyStart) ((A.test i).workingAnchor - R.backstep),
    (hcutFloor.trans (le_max_left _ _)).trans (le_max_left _ _), ?_⟩
  intro ub hub
  exact hcorrection i ub (((le_max_left _ _).trans (le_max_left _ _)).trans hub)
    ((le_max_right _ _).trans hub)
    (fun u hu => hreadyStart u (((le_max_right _ _).trans (le_max_left _ _)).trans (hub.trans hu)))

end Hilbert16.Separation

#print axioms Hilbert16.Separation.fullRawLog_re_lower
#print axioms Hilbert16.Separation.one_le_norm_exp_fullRawLog
#print axioms Hilbert16.Separation.exists_compatible_retained_corrections

#print axioms Hilbert16.Separation.exists_compatible_retained_corrections_on_ready_cuts
