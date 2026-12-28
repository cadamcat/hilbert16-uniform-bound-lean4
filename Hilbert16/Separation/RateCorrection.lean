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
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.RateDecay
import Hilbert16.Separation.RateDefects
import Hilbert16.Separation.UniformDecay
/-!
Holomorphic corrections of every actual retained rate on forward cut domains.
The common constants and a fixed strip envelope are independent of the
member, retained index and later cut, as required in §3, lines 379–411.
-/

open Set Filter MeasureTheory Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- All retained full rates have their actual area Cauchy correction on
every sufficiently far cut. One numerical threshold, source amplitude and
correction constant work for all members, retained indices and later cuts.
Their sources also share the strip envelope with left start zero. The cuts
lie in the forward window. -/
theorem exists_fullCoupledRate_correction_threshold_on_ready_cuts (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) :
    ∃ (far : CoupledFarThreshold G) (M K : ℝ), 0 < M ∧ 0 < K ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i (ub : ℝ), 0 ≤ ub → (A.test i).workingAnchor - R.backstep ≤ ub →
        (∀ u, ub ≤ u → far.threshold.Ready (A.test i).path u) →
        ∀ r : Fin m, p ≤ r →
        let U := fullCoupledDomain (A.test i).geometry p ∩ {z : ℂ | ub < z.re}
        let a := zeroExtendedPathDefect U (fullCoupledRate G i r)
        Integrable a ∧
        (∀ z, ‖a z‖ ≤ M * stripSourceEnvelope (-1) 1 0 z) ∧
        DifferentiableOn ℂ (fun z => fullCoupledRate G i r z -
          (Complex.I / 2) * areaCauchyTransform a z) U ∧
        Continuous (fun z => (Complex.I / 2) * areaCauchyTransform a z) ∧
        (∀ z, ‖(Complex.I / 2) * areaCauchyTransform a z‖ ≤ K * Real.exp (-ub)) ∧
        Tendsto (fun z => (Complex.I / 2) * areaCauchyTransform a z)
          (comap Complex.re atTop) (𝓝 0) := by
  obtain ⟨rateFar, M, hM, hQ, hdecay⟩ := exists_fullCoupledRate_defect_decay G Q
  obtain ⟨far, hbase, hcontrol⟩ := exists_coupled_threshold_error_and_height rateFar zero_lt_one
  obtain ⟨C₀, hC₀, hcorrection⟩ := exists_zeroExtendedPathDefect_correction_bound
  let K := C₀ * 3 * M
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨far, M, K, hM, hK, fun i u h => hQ i u (hbase i u h), ?_⟩
  intro i ub hub hanchor hcutReady r hpr
  let U := fullCoupledDomain (A.test i).geometry p ∩ {z : ℂ | ub < z.re}
  have hU : IsOpen U :=
    (fullCoupledDomain_isOpen Q i).inter (isOpen_lt continuous_const Complex.continuous_re)
  have hready {z : ℂ} (hz : z ∈ U) : far.threshold.Ready (A.test i).path z.re :=
    hcutReady z.re hz.2.le
  have hstrip : ∀ z ∈ U, ub < z.re ∧ z.im ∈ Icc (-1 : ℝ) 1 := by
    intro z hz
    obtain ⟨sign, hsign⟩ := hz.1
    obtain ⟨j, _, hband, _⟩ := hsign
    have hpath := path_start_lt_of_band_mem (A.test i).geometry hband
    have him := (hcontrol i z.re (hready hz) ((A.test i).geometry.commonStart_lt_of_mem_room hband)).2 sign j z rfl hband
    exact ⟨hz.2, abs_le.mp him⟩
  have hbound : ∀ z ∈ U, ‖pathDefect (fullCoupledRate G i r) z‖ ≤ M * Real.exp (-z.re) := by
    intro z hz
    exact hdecay i r z hpr hz.1 (hanchor.trans hz.2.le) (hbase i z.re (hready hz))
  obtain ⟨hint, hhol, hcont, hnorm, hlim⟩ := hcorrection U (fullCoupledRate G i r)
    (-1) 1 ub M hU ((contDiffOn_fullCoupledRate Q i r hpr).mono inter_subset_left)
    (by norm_num) hM.le hstrip hbound
  refine ⟨hint, ?_, hhol, hcont, ?_, hlim⟩
  · apply norm_zeroExtendedPathDefect_le hM.le _ hbound
    intro z hz
    exact ⟨hub.trans_lt hz.2, (hstrip z hz).2⟩
  · intro z
    simpa only [show (1 + ((1 : ℝ) - -1)) = 3 by norm_num, K] using hnorm z

/-- The correction estimates on all sufficiently late cuts, obtained from
the prescribed-cut estimates by eventual readiness. -/
theorem exists_fullCoupledRate_correction_threshold (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) :
    ∃ (far : CoupledFarThreshold G) (M K : ℝ), 0 < M ∧ 0 < K ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i, ∃ start : ℝ, 0 ≤ start ∧ ∀ ub : ℝ, start ≤ ub → ∀ r : Fin m, p ≤ r →
        let U := fullCoupledDomain (A.test i).geometry p ∩ {z : ℂ | ub < z.re}
        let a := zeroExtendedPathDefect U (fullCoupledRate G i r)
        Integrable a ∧
        (∀ z, ‖a z‖ ≤ M * stripSourceEnvelope (-1) 1 0 z) ∧
        DifferentiableOn ℂ (fun z => fullCoupledRate G i r z -
          (Complex.I / 2) * areaCauchyTransform a z) U ∧
        Continuous (fun z => (Complex.I / 2) * areaCauchyTransform a z) ∧
        (∀ z, ‖(Complex.I / 2) * areaCauchyTransform a z‖ ≤ K * Real.exp (-ub)) ∧
        Tendsto (fun z => (Complex.I / 2) * areaCauchyTransform a z)
          (comap Complex.re atTop) (𝓝 0) := by
  obtain ⟨far, M, K, hM, hK, hQ, hcorrection⟩ :=
    exists_fullCoupledRate_correction_threshold_on_ready_cuts G Q
  refine ⟨far, M, K, hM, hK, hQ, ?_⟩
  intro i
  obtain ⟨start₀, hstart₀⟩ := eventually_atTop.mp (eventually_ready_coupledFarThreshold far i)
  refine ⟨max (max start₀ 0) ((A.test i).workingAnchor - R.backstep),
    (le_max_right _ _).trans (le_max_left _ _), ?_⟩
  intro ub hub
  exact hcorrection i ub (((le_max_right _ _).trans (le_max_left _ _)).trans hub)
    ((le_max_right _ _).trans hub)
    (fun u hu => hstart₀ u (((le_max_left _ _).trans (le_max_left _ _)).trans (hub.trans hu)))

/-- The actual retained-rate corrections share one vanishing error modulus,
chosen before all members, retained indices and forward cuts in the forward
window. The uniform smallness in the left start remains available at the same time. -/
theorem exists_fullCoupledRate_correction_common_error_on_ready_cuts (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) :
    ∃ (far : CoupledFarThreshold G) (K : ℝ) (error : VanishingModulus), 0 < K ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i (ub : ℝ), 0 ≤ ub → (A.test i).workingAnchor - R.backstep ≤ ub →
        (∀ u, ub ≤ u → far.threshold.Ready (A.test i).path u) →
        ∀ r : Fin m, p ≤ r →
        let U := fullCoupledDomain (A.test i).geometry p ∩ {z : ℂ | ub < z.re}
        let a := zeroExtendedPathDefect U (fullCoupledRate G i r)
        Integrable a ∧
        DifferentiableOn ℂ (fun z => fullCoupledRate G i r z -
          (Complex.I / 2) * areaCauchyTransform a z) U ∧
        Continuous (fun z => (Complex.I / 2) * areaCauchyTransform a z) ∧
        (∀ z, ‖(Complex.I / 2) * areaCauchyTransform a z‖ ≤ K * Real.exp (-ub)) ∧
        (∀ z, ‖(Complex.I / 2) * areaCauchyTransform a z‖ ≤ error.value z.re) := by
  obtain ⟨far, M, K, hM, hK, hQ, hcorrection⟩ :=
    exists_fullCoupledRate_correction_threshold_on_ready_cuts G Q
  obtain ⟨δ, hδ, hlim, hcommon⟩ :=
    exists_areaCauchyTransform_common_decay_modulus (-1) 1 0 M (by norm_num) hM.le
  refine ⟨far, K, ⟨δ, hδ, hlim⟩, hK, hQ, ?_⟩
  intro i ub hub hanchor hcutReady r hpr
  obtain ⟨hint, henv, hhol, hcont, hnorm, _⟩ := hcorrection i ub hub hanchor hcutReady r hpr
  refine ⟨hint, hhol, hcont, hnorm, ?_⟩
  intro z
  calc
    _ ≤ ‖areaCauchyTransform (zeroExtendedPathDefect
        (fullCoupledDomain (A.test i).geometry p ∩ {w : ℂ | ub < w.re})
        (fullCoupledRate G i r)) z‖ := by
      rw [norm_mul]
      apply mul_le_of_le_one_left (norm_nonneg _)
      norm_num [norm_div]
    _ ≤ δ z.re := hcommon _ hint.aestronglyMeasurable (Eventually.of_forall henv) z

/-- The correction estimates on all sufficiently late cuts, obtained from
the prescribed-cut estimates by eventual readiness. -/
theorem exists_fullCoupledRate_correction_common_error (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) :
    ∃ (far : CoupledFarThreshold G) (K : ℝ) (error : VanishingModulus), 0 < K ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i, ∃ start : ℝ, 0 ≤ start ∧ ∀ ub : ℝ, start ≤ ub → ∀ r : Fin m, p ≤ r →
        let U := fullCoupledDomain (A.test i).geometry p ∩ {z : ℂ | ub < z.re}
        let a := zeroExtendedPathDefect U (fullCoupledRate G i r)
        Integrable a ∧
        DifferentiableOn ℂ (fun z => fullCoupledRate G i r z -
          (Complex.I / 2) * areaCauchyTransform a z) U ∧
        Continuous (fun z => (Complex.I / 2) * areaCauchyTransform a z) ∧
        (∀ z, ‖(Complex.I / 2) * areaCauchyTransform a z‖ ≤ K * Real.exp (-ub)) ∧
        (∀ z, ‖(Complex.I / 2) * areaCauchyTransform a z‖ ≤ error.value z.re) := by
  obtain ⟨far, K, error, hK, hQ, hcorrection⟩ :=
    exists_fullCoupledRate_correction_common_error_on_ready_cuts G Q
  refine ⟨far, K, error, hK, hQ, ?_⟩
  intro i
  obtain ⟨start₀, hstart₀⟩ := eventually_atTop.mp (eventually_ready_coupledFarThreshold far i)
  refine ⟨max (max start₀ 0) ((A.test i).workingAnchor - R.backstep),
    (le_max_right _ _).trans (le_max_left _ _), ?_⟩
  intro ub hub
  exact hcorrection i ub (((le_max_right _ _).trans (le_max_left _ _)).trans hub)
    ((le_max_right _ _).trans hub)
    (fun u hu => hstart₀ u (((le_max_left _ _).trans (le_max_left _ _)).trans (hub.trans hu)))

end Hilbert16.Separation

#print axioms Hilbert16.Separation.exists_fullCoupledRate_correction_threshold
#print axioms Hilbert16.Separation.exists_fullCoupledRate_correction_common_error

#print axioms Hilbert16.Separation.exists_fullCoupledRate_correction_threshold_on_ready_cuts

#print axioms Hilbert16.Separation.exists_fullCoupledRate_correction_common_error_on_ready_cuts
