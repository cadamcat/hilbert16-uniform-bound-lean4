import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.DefectCorrection
import Hilbert16.Separation.Envelope
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.RateDefects
import Hilbert16.Separation.WeightedDefects
import Hilbert16.Separation.WeightedHeights
/-!
The full angular domains lie in one common right half-strip. This support
bound and the retained spare cost give the actual weighted Cauchy correction
at a fixed left column. The correction constant precedes every weight and
left column, as in §3, lines 833–853.
-/

open Set Filter MeasureTheory Hilbert16.Blueprint
open scoped Topology BigOperators

namespace Hilbert16.Separation

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Every angular band lies in a right half-strip determined by its
original geometry constant, without a further numerical threshold. -/
theorem band_mem_right_strip (geometry : AngularGeometry P) {sign : Bool}
    {j : Fin m} {z : ℂ} (hz : z ∈ (geometry.room sign j).domain) :
    0 < z.re ∧ |z.im| ≤ geometry.constant ^ 2 := by
  have hpath := path_start_lt_of_band_mem geometry hz
  have hclock := geometry.reference_positive sign j P.smallestNode z.re hz.1
  rw [P.smallest_log z.re hpath] at hclock
  have hrate := geometry.rates_positive sign j z.re hz.1
  have href := geometry.reference_positive sign j j z.re hz.1
  have hbound := (div_le_iff₀ geometry.constant_positive).mp
    (geometry.real_rate_bounds sign j j z.re hz.1).1
  have hone : 1 ≤ geometry.constant * P.rate j z.re := by linarith
  have hpaid := mul_le_mul_of_nonneg_left hone geometry.constant_positive.le
  have hwidth : geometry.constant / P.rate j z.re ≤ geometry.constant ^ 2 := by
    apply (div_le_iff₀ hrate).mpr
    nlinarith [hpaid]
  exact ⟨Real.one_lt_exp_iff.mp hclock, (geometry.angular_width sign j z hz).trans hwidth⟩

variable {Tag : Type} {n : ℕ} {b : Space n} {C : PacketCore Tag F n b}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m}
  {G : CoupledFamily A E p ell}

/-- The common controlled geometry bounds the entire original full coupled
domain, including its early portion. -/
theorem fullCoupledDomain_common_right_strip (i : ι) {z : ℂ}
    (hz : z ∈ fullCoupledDomain (A.test i).geometry p) :
    0 < z.re ∧ |z.im| ≤ A.commonBound ^ 2 := by
  obtain ⟨sign, j, _, hband, _⟩ := hz
  obtain ⟨hre, him⟩ := band_mem_right_strip (A.test i).geometry hband
  refine ⟨hre, him.trans ?_⟩
  nlinarith [(A.test i).geometry.constant_positive, A.geometry_bound i,
    A.commonBound_positive]

/-- Every narrowed proxy domain retains the same original common strip. -/
theorem proxy_domain_common_right_strip (B : CoupledProxyFamily G) {i : ι} {z : ℂ}
    (hz : z ∈ B.domain i) : 0 < z.re ∧ |z.im| ≤ A.commonBound ^ 2 := by
  obtain ⟨sign, hz⟩ := hz
  exact fullCoupledDomain_common_right_strip i
    ⟨sign, (B.narrowing i).coupled_subset sign hz⟩

/-- The closure of the entire proxy domain stays in the corresponding
closed right half-strip. -/
theorem proxy_closure_common_right_strip (B : CoupledProxyFamily G) {i : ι} {z : ℂ}
    (hz : z ∈ closure (B.domain i)) : 0 ≤ z.re ∧ |z.im| ≤ A.commonBound ^ 2 := by
  have hclosed : IsClosed {w : ℂ | 0 ≤ w.re ∧ |w.im| ≤ A.commonBound ^ 2} :=
    (isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_le Complex.continuous_im.abs continuous_const)
  apply closure_minimal (t := {w : ℂ | 0 ≤ w.re ∧ |w.im| ≤ A.commonBound ^ 2}) ?_ hclosed hz
  intro w hw
  obtain ⟨hre, him⟩ := proxy_domain_common_right_strip B hw
  exact ⟨hre.le, him⟩

/-- Nonzero weighted-source values are confined to the fixed cut and to
the common strip, without assuming individual sources are measurable. -/
theorem coupledWeightedSource_support_subset_strip (B : CoupledProxyFamily G)
    (i : ι) (left H D : ℝ) :
    Function.support (coupledWeightedSource B i left H D) ⊆
      {z : ℂ | 0 < z.re ∧ |z.im| ≤ A.commonBound ^ 2 ∧ left < z.re} := by
  classical
  intro z hz
  have hcut : z ∈ B.domain i ∩ {w : ℂ | left < w.re} := by
    by_contra hnot
    exact hz (by simp only [coupledWeightedSource, indicator_of_notMem hnot])
  obtain ⟨hre, him⟩ := proxy_domain_common_right_strip B hcut.1
  exact ⟨hre, him, hcut.2⟩

/-- Holomorphy of the actual barrier on the fixed cut in the forward window makes the
actual weighted value continuously differentiable there over the reals. -/
theorem contDiffOn_coupledWeightedValue_on_cut (B : CoupledProxyFamily G)
    (i : ι) (left H D : ℝ)
    (hbarrier : DifferentiableOn ℂ (B.barrier i) (B.domain i ∩ {w : ℂ | left < w.re}))
    (hwleft : (A.test i).workingAnchor - R.backstep ≤ left) :
    ContDiffOn ℝ 1 (coupledWeightedValue B i H D) (B.domain i ∩ {w : ℂ | left < w.re}) := by
  let U := B.domain i ∩ {w : ℂ | left < w.re}
  have hU : IsOpen U := (B.domain_open i).inter (isOpen_lt continuous_const Complex.continuous_re)
  have hgauge : DifferentiableOn ℂ (coupledGauge B i H D) U := by
    intro z hz
    exact (differentiableAt_coupledGauge B H D hz.1
      (hbarrier.differentiableAt (hU.mem_nhds hz))).differentiableWithinAt
  have hgaugeC : ContDiffOn ℂ 1 (coupledGauge B i H D) U := hgauge.contDiffOn hU
  exact ((B.value_smooth i).mono (B.cut_window i hwleft)).mul (hgaugeC.restrict_scalars ℝ)

/-- The actual weighted source has the common exponential strip envelope
on any fixed cut in the forward window where the spare cost and nonnegative
scale damping apply. -/
theorem norm_coupledWeightedSource_le_common_envelope (Q : CoupledQuantitativeControl G)
    (S : CoupledSourceEnvelope G) (B : CoupledProxyFamily G)
    (ratios : CoupledSourceRatios G B) (i : ι) (left H D : ℝ) (hH : 0 < H) (hD : 0 ≤ D)
    (hbarrier : DifferentiableOn ℂ (B.barrier i) (B.domain i ∩ {w : ℂ | left < w.re}))
    (hwleft : (A.test i).workingAnchor - R.backstep ≤ left)
    (hready : ∀ z ∈ B.domain i ∩ {w : ℂ | left < w.re},
      S.far.threshold.Ready (A.test i).path z.re)
    (hscale : ∀ z ∈ B.domain i ∩ {w : ℂ | left < w.re}, 0 ≤ (B.scale i p z).re)
    (z : ℂ) :
    ‖coupledWeightedSource B i left H D z‖ ≤
      ((G.sourceCount : ℝ) * G.commonBound * S.amplitude *
        Real.exp (sSup (weightedSourceHeights B i left H G.sourcePrecision))) *
          stripSourceEnvelope (-(A.commonBound ^ 2)) (A.commonBound ^ 2) 0 z := by
  classical
  let U := B.domain i ∩ {w : ℂ | left < w.re}
  let K := (G.sourceCount : ℝ) * G.commonBound * S.amplitude
  let s := sSup (weightedSourceHeights B i left H G.sourcePrecision)
  have hK : 0 ≤ K :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) G.commonBound_positive.le) S.amplitude_positive.le
  by_cases hz : z ∈ U
  · have hU : IsOpen U := (B.domain_open i).inter (isOpen_lt continuous_const Complex.continuous_re)
    obtain ⟨sign, hsign⟩ := hz.1
    have hdom : z ∈ B.domain i := ⟨sign, hsign⟩
    have hpoint := norm_coupledWeightedSource_le_spare_cost Q S B ratios left H D hH
      hsign hz.2 hwleft (hbarrier.differentiableAt (hU.mem_nhds hz)) (hready z hz)
    have hdamping : Real.exp (-D * (B.scale i p z).re) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hscale z hz])
    have hdrop : K * Real.exp s * Real.exp (-D * (B.scale i p z).re) ≤ K * Real.exp s := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hdamping (mul_nonneg hK (Real.exp_pos _).le)
    obtain ⟨hre, him⟩ := proxy_domain_common_right_strip B hdom
    have henvelope : stripSourceEnvelope (-(A.commonBound ^ 2)) (A.commonBound ^ 2) 0 z =
        Real.exp (-z.re) := by
      simp only [stripSourceEnvelope, indicator_of_mem (show z.re ∈ Ioi (0 : ℝ) from hre),
        indicator_of_mem (show z.im ∈ Icc (-(A.commonBound ^ 2)) (A.commonBound ^ 2) from
          abs_le.mp him), mul_one]
    rw [henvelope]
    exact hpoint.trans (mul_le_mul_of_nonneg_right hdrop (Real.exp_pos _).le)
  · have hnot : z ∉ B.domain i ∩ {w : ℂ | left < w.re} := hz
    rw [coupledWeightedSource, indicator_of_notMem hnot, norm_zero]
    exact mul_nonneg (mul_nonneg hK (Real.exp_pos _).le)
      (stripSourceEnvelope_nonneg _ _ _ _)

/-- The actual weighted source has its Cauchy correction on the same fixed
left domain in the forward window. The common constant is chosen before every
member, weight, damping coefficient and left column. -/
theorem exists_fixed_left_weighted_correction (Q : CoupledQuantitativeControl G)
    (S : CoupledSourceEnvelope G) (B : CoupledProxyFamily G)
    (ratios : CoupledSourceRatios G B) :
    ∃ K : ℝ, 0 < K ∧ ∀ (i : ι) (left H D : ℝ), 0 < H → 0 ≤ D →
      DifferentiableOn ℂ (B.barrier i) (B.domain i ∩ {w : ℂ | left < w.re}) →
      (A.test i).workingAnchor - R.backstep ≤ left →
      (∀ z ∈ B.domain i ∩ {w : ℂ | left < w.re},
        S.far.threshold.Ready (A.test i).path z.re) →
      (∀ z ∈ B.domain i ∩ {w : ℂ | left < w.re}, 0 ≤ (B.scale i p z).re) →
      Integrable (coupledWeightedSource B i left H D) ∧
      DifferentiableOn ℂ (fun z => coupledWeightedValue B i H D z -
        (Complex.I / 2) * areaCauchyTransform (coupledWeightedSource B i left H D) z)
          (B.domain i ∩ {w : ℂ | left < w.re}) ∧
      Continuous (fun z => (Complex.I / 2) *
        areaCauchyTransform (coupledWeightedSource B i left H D) z) ∧
      (∀ z : ℂ, ‖(Complex.I / 2) * areaCauchyTransform
        (coupledWeightedSource B i left H D) z‖ ≤
          K * Real.exp (sSup (weightedSourceHeights B i left H G.sourcePrecision))) ∧
      Tendsto (fun z => (Complex.I / 2) *
        areaCauchyTransform (coupledWeightedSource B i left H D) z)
          (comap Complex.re atTop) (𝓝 0) := by
  obtain ⟨C₀, hC₀, hcorrection⟩ := exists_zeroExtendedPathDefect_correction_bound
  let W := A.commonBound ^ 2
  let sourceBound := (G.sourceCount : ℝ) * G.commonBound * S.amplitude
  have hW : 0 ≤ W := sq_nonneg _
  have hsourceBound : 0 ≤ sourceBound :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) G.commonBound_positive.le) S.amplitude_positive.le
  let K := C₀ * (1 + (W - -W)) * sourceBound + 1
  have hK : 0 < K := by
    have hbase : 0 ≤ C₀ * (1 + (W - -W)) * sourceBound :=
      mul_nonneg (mul_nonneg hC₀.le (by linarith)) hsourceBound
    dsimp only [K]
    linarith
  refine ⟨K, hK, ?_⟩
  intro i left H D hH hD hbarrier hwleft hready hscale
  let U := B.domain i ∩ {w : ℂ | left < w.re}
  let f := coupledWeightedValue B i H D
  let s := sSup (weightedSourceHeights B i left H G.sourcePrecision)
  let M := sourceBound * Real.exp s
  have hU : IsOpen U := (B.domain_open i).inter (isOpen_lt continuous_const Complex.continuous_re)
  have hM : 0 ≤ M := mul_nonneg hsourceBound (Real.exp_pos _).le
  have hstrip : ∀ z ∈ U, 0 < z.re ∧ z.im ∈ Icc (-W) W := by
    intro z hz
    obtain ⟨hre, him⟩ := proxy_domain_common_right_strip B hz.1
    exact ⟨hre, abs_le.mp him⟩
  have hbound : ∀ z ∈ U, ‖pathDefect f z‖ ≤ M * Real.exp (-z.re) := by
    intro z hz
    have hsource := norm_coupledWeightedSource_le_common_envelope Q S B ratios i left H D
      hH hD hbarrier hwleft hready hscale z
    have heq : coupledWeightedSource B i left H D z = pathDefect f z :=
      indicator_of_mem hz (pathDefect f)
    rw [heq, stripSourceEnvelope, indicator_of_mem (show z.re ∈ Ioi (0 : ℝ) from (hstrip z hz).1),
      indicator_of_mem (hstrip z hz).2, mul_one] at hsource
    exact hsource
  obtain ⟨hint, hhol, hcont, hnorm, hlim⟩ := hcorrection U f (-W) W 0 M hU
    (contDiffOn_coupledWeightedValue_on_cut B i left H D hbarrier hwleft) (by linarith) hM hstrip
    hbound
  refine ⟨hint, hhol, hcont, ?_, hlim⟩
  intro z
  have h := hnorm z
  simp only [neg_zero, Real.exp_zero, mul_one] at h
  have hconstant : C₀ * (1 + (W - -W)) * sourceBound ≤ K := by dsimp only [K]; linarith
  calc
    _ ≤ C₀ * (1 + (W - -W)) * M := h
    _ = (C₀ * (1 + (W - -W)) * sourceBound) * Real.exp s := by dsimp only [M]; ring
    _ ≤ K * Real.exp s := mul_le_mul_of_nonneg_right hconstant (Real.exp_pos _).le

end Hilbert16.Separation

#print axioms Hilbert16.Separation.band_mem_right_strip
#print axioms Hilbert16.Separation.fullCoupledDomain_common_right_strip
#print axioms Hilbert16.Separation.proxy_closure_common_right_strip
#print axioms Hilbert16.Separation.coupledWeightedSource_support_subset_strip
#print axioms Hilbert16.Separation.contDiffOn_coupledWeightedValue_on_cut
#print axioms Hilbert16.Separation.norm_coupledWeightedSource_le_common_envelope
#print axioms Hilbert16.Separation.exists_fixed_left_weighted_correction
