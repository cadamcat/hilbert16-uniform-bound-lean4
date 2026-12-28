import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.CutoffFringe
import Hilbert16.Separation.DefectCorrection
import Hilbert16.Separation.Envelope
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.RateDefects
import Hilbert16.Separation.RawLogGluing
import Hilbert16.Separation.RootNarrowing
import Hilbert16.Separation.UniformDecay
/-!
Area Cauchy corrections of the actual full raw logarithms, including the
index preceding the retained scales. The source envelope, cut bound and
vanishing modulus are common to the whole family, as in §3, lines 337–422.
-/

open Set Filter MeasureTheory Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Every retained or preceding full raw logarithm has its actual area
Cauchy correction on sufficiently far cuts of the clipped full union in the
forward window.
The common constants precede every member, index and cut, and each actual
zero-extended source retains one fixed-left exponential strip envelope. -/
theorem exists_fullRawLog_correction_threshold_on_ready_cuts (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) :
    ∃ (far : CoupledFarThreshold G) (M K : ℝ), 0 < M ∧ 0 < K ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i (ub : ℝ), 0 ≤ ub → (A.test i).workingAnchor - R.backstep ≤ ub →
        (∀ u, ub ≤ u → far.threshold.Ready (A.test i).path u) →
        ∀ r : Fin m, p.val ≤ r.val + 1 →
        let U := fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩
          {z : ℂ | ub < z.re}
        let a := zeroExtendedPathDefect U (fullRawLog G i r)
        Integrable a ∧
        (∀ z, ‖a z‖ ≤ M * stripSourceEnvelope (-1) 1 0 z) ∧
        DifferentiableOn ℂ (fun z => fullRawLog G i r z -
          (Complex.I / 2) * areaCauchyTransform a z) U ∧
        Continuous (fun z => (Complex.I / 2) * areaCauchyTransform a z) ∧
        (∀ z, ‖(Complex.I / 2) * areaCauchyTransform a z‖ ≤ K * Real.exp (-ub)) ∧
        Tendsto (fun z => (Complex.I / 2) * areaCauchyTransform a z)
          (comap Complex.re atTop) (𝓝 0) := by
  obtain ⟨logFar, M, hM, hQ, hdecay⟩ := exists_fullRawLog_defect_decay G Q
  obtain ⟨far, hbase, hcontrol⟩ := exists_coupled_threshold_error_and_height logFar zero_lt_one
  obtain ⟨C₀, hC₀, hcorrection⟩ := exists_zeroExtendedPathDefect_correction_bound
  let K := C₀ * 3 * M
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨far, M, K, hM, hK, fun i u h => hQ i u (hbase i u h), ?_⟩
  intro i ub hub hanchor hcutReady r hpr
  let U := fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩
    {z : ℂ | ub < z.re}
  have hU : IsOpen U :=
    (rootClipped_fullCoupledDomain_isOpen Q i).inter
      (isOpen_lt continuous_const Complex.continuous_re)
  have hready {z : ℂ} (hz : z ∈ U) : far.threshold.Ready (A.test i).path z.re :=
    hcutReady z.re hz.2.le
  have hstrip : ∀ z ∈ U, ub < z.re ∧ z.im ∈ Icc (-1 : ℝ) 1 := by
    intro z hz
    obtain ⟨sign, hsign⟩ := hz.1
    obtain ⟨j, _, hband, _⟩ :=
      (rootClippedNarrowing (A.test i).geometry p).coupled_subset sign hsign
    have hpath := path_start_lt_of_band_mem (A.test i).geometry hband
    have him := (hcontrol i z.re (hready hz) ((A.test i).geometry.commonStart_lt_of_mem_room hband)).2 sign j z rfl hband
    exact ⟨hz.2, abs_le.mp him⟩
  have hbound : ∀ z ∈ U, ‖pathDefect (fullRawLog G i r) z‖ ≤ M * Real.exp (-z.re) := by
    intro z hz
    exact hdecay i r z hpr hz.1 (hanchor.trans hz.2.le) (hbase i z.re (hready hz))
  obtain ⟨hint, hhol, hcont, hnorm, hlim⟩ := hcorrection U (fullRawLog G i r)
    (-1) 1 ub M hU ((contDiffOn_fullRawLog Q i r).mono inter_subset_left)
    (by norm_num) hM.le hstrip hbound
  refine ⟨hint, ?_, hhol, hcont, ?_, hlim⟩
  · apply norm_zeroExtendedPathDefect_le hM.le _ hbound
    intro z hz
    exact ⟨hub.trans_lt hz.2, (hstrip z hz).2⟩
  · intro z
    simpa only [show (1 + ((1 : ℝ) - -1)) = 3 by norm_num, K] using hnorm z

/-- The correction estimates on all sufficiently late cuts, obtained from
the prescribed-cut estimates by eventual readiness. -/
theorem exists_fullRawLog_correction_threshold (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) :
    ∃ (far : CoupledFarThreshold G) (M K : ℝ), 0 < M ∧ 0 < K ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i, ∃ start : ℝ, 0 ≤ start ∧ ∀ ub : ℝ, start ≤ ub →
        ∀ r : Fin m, p.val ≤ r.val + 1 →
        let U := fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩
          {z : ℂ | ub < z.re}
        let a := zeroExtendedPathDefect U (fullRawLog G i r)
        Integrable a ∧
        (∀ z, ‖a z‖ ≤ M * stripSourceEnvelope (-1) 1 0 z) ∧
        DifferentiableOn ℂ (fun z => fullRawLog G i r z -
          (Complex.I / 2) * areaCauchyTransform a z) U ∧
        Continuous (fun z => (Complex.I / 2) * areaCauchyTransform a z) ∧
        (∀ z, ‖(Complex.I / 2) * areaCauchyTransform a z‖ ≤ K * Real.exp (-ub)) ∧
        Tendsto (fun z => (Complex.I / 2) * areaCauchyTransform a z)
          (comap Complex.re atTop) (𝓝 0) := by
  obtain ⟨far, M, K, hM, hK, hQ, hcorrection⟩ :=
    exists_fullRawLog_correction_threshold_on_ready_cuts G Q
  refine ⟨far, M, K, hM, hK, hQ, ?_⟩
  intro i
  obtain ⟨start₀, hstart₀⟩ := eventually_atTop.mp (eventually_ready_coupledFarThreshold far i)
  refine ⟨max (max start₀ 0) ((A.test i).workingAnchor - R.backstep),
    (le_max_right _ _).trans (le_max_left _ _), ?_⟩
  intro ub hub
  exact hcorrection i ub (((le_max_right _ _).trans (le_max_left _ _)).trans hub)
    ((le_max_right _ _).trans hub)
    (fun u hu => hstart₀ u (((le_max_left _ _).trans (le_max_left _ _)).trans (hub.trans hu)))

/-- The corrected full raw logarithms are analytic near every point of
their cut domains in the forward window. A single vanishing modulus bounds all their actual
corrections, while retaining the uniform cut bound and fixed source envelope. -/
theorem exists_fullRawLog_correction_common_error_on_ready_cuts (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) :
    ∃ (far : CoupledFarThreshold G) (M K : ℝ) (error : VanishingModulus), 0 < M ∧ 0 < K ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i (ub : ℝ), 0 ≤ ub → (A.test i).workingAnchor - R.backstep ≤ ub →
        (∀ u, ub ≤ u → far.threshold.Ready (A.test i).path u) →
        ∀ r : Fin m, p.val ≤ r.val + 1 →
        let U := fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩
          {z : ℂ | ub < z.re}
        let a := zeroExtendedPathDefect U (fullRawLog G i r)
        Integrable a ∧
        (∀ z, ‖a z‖ ≤ M * stripSourceEnvelope (-1) 1 0 z) ∧
        AnalyticOnNhd ℂ (fun z => fullRawLog G i r z -
          (Complex.I / 2) * areaCauchyTransform a z) U ∧
        Continuous (fun z => (Complex.I / 2) * areaCauchyTransform a z) ∧
        (∀ z, ‖(Complex.I / 2) * areaCauchyTransform a z‖ ≤ K * Real.exp (-ub)) ∧
        (∀ z, ‖(Complex.I / 2) * areaCauchyTransform a z‖ ≤ error.value z.re) ∧
        Tendsto (fun z => (Complex.I / 2) * areaCauchyTransform a z)
          (comap Complex.re atTop) (𝓝 0) := by
  obtain ⟨far, M, K, hM, hK, hQ, hcorrection⟩ :=
    exists_fullRawLog_correction_threshold_on_ready_cuts G Q
  obtain ⟨δ, hδ, hlim, hcommon⟩ :=
    exists_areaCauchyTransform_common_decay_modulus (-1) 1 0 M (by norm_num) hM.le
  refine ⟨far, M, K, ⟨δ, hδ, hlim⟩, hM, hK, hQ, ?_⟩
  intro i ub hub hanchor hcutReady r hpr
  obtain ⟨hint, henv, hhol, hcont, hnorm, htendsto⟩ :=
    hcorrection i ub hub hanchor hcutReady r hpr
  have hU : IsOpen (fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩
      {z : ℂ | ub < z.re}) :=
    (rootClipped_fullCoupledDomain_isOpen Q i).inter
      (isOpen_lt continuous_const Complex.continuous_re)
  refine ⟨hint, henv, hhol.analyticOnNhd hU, hcont, hnorm, ?_, htendsto⟩
  intro z
  calc
    _ ≤ ‖areaCauchyTransform (zeroExtendedPathDefect
        (fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩
          {w : ℂ | ub < w.re}) (fullRawLog G i r)) z‖ := by
      rw [norm_mul]
      apply mul_le_of_le_one_left (norm_nonneg _)
      norm_num [norm_div]
    _ ≤ δ z.re := hcommon _ hint.aestronglyMeasurable (Eventually.of_forall henv) z

/-- The correction estimates on all sufficiently late cuts, obtained from
the prescribed-cut estimates by eventual readiness. -/
theorem exists_fullRawLog_correction_common_error (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) :
    ∃ (far : CoupledFarThreshold G) (M K : ℝ) (error : VanishingModulus), 0 < M ∧ 0 < K ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i, ∃ start : ℝ, 0 ≤ start ∧ ∀ ub : ℝ, start ≤ ub →
        ∀ r : Fin m, p.val ≤ r.val + 1 →
        let U := fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩
          {z : ℂ | ub < z.re}
        let a := zeroExtendedPathDefect U (fullRawLog G i r)
        Integrable a ∧
        (∀ z, ‖a z‖ ≤ M * stripSourceEnvelope (-1) 1 0 z) ∧
        AnalyticOnNhd ℂ (fun z => fullRawLog G i r z -
          (Complex.I / 2) * areaCauchyTransform a z) U ∧
        Continuous (fun z => (Complex.I / 2) * areaCauchyTransform a z) ∧
        (∀ z, ‖(Complex.I / 2) * areaCauchyTransform a z‖ ≤ K * Real.exp (-ub)) ∧
        (∀ z, ‖(Complex.I / 2) * areaCauchyTransform a z‖ ≤ error.value z.re) ∧
        Tendsto (fun z => (Complex.I / 2) * areaCauchyTransform a z)
          (comap Complex.re atTop) (𝓝 0) := by
  obtain ⟨far, M, K, error, hM, hK, hQ, hcorrection⟩ :=
    exists_fullRawLog_correction_common_error_on_ready_cuts G Q
  refine ⟨far, M, K, error, hM, hK, hQ, ?_⟩
  intro i
  obtain ⟨start₀, hstart₀⟩ := eventually_atTop.mp (eventually_ready_coupledFarThreshold far i)
  refine ⟨max (max start₀ 0) ((A.test i).workingAnchor - R.backstep),
    (le_max_right _ _).trans (le_max_left _ _), ?_⟩
  intro ub hub
  exact hcorrection i ub (((le_max_right _ _).trans (le_max_left _ _)).trans hub)
    ((le_max_right _ _).trans hub)
    (fun u hu => hstart₀ u (((le_max_left _ _).trans (le_max_left _ _)).trans (hub.trans hu)))

end Hilbert16.Separation

#print axioms Hilbert16.Separation.exists_fullRawLog_correction_threshold
#print axioms Hilbert16.Separation.exists_fullRawLog_correction_common_error

#print axioms Hilbert16.Separation.exists_fullRawLog_correction_threshold_on_ready_cuts

#print axioms Hilbert16.Separation.exists_fullRawLog_correction_common_error_on_ready_cuts
