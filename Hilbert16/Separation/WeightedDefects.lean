import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.PackageProofs.SourceRatios.BoundedMechanisms
import Hilbert16.PackageProofs.SourceRatios.CutoffGtEscape
import Hilbert16.PackageProofs.SourceRatios.EscapeExponential
import Hilbert16.PackageProofs.SourceRatios.LargeMechanisms
import Hilbert16.PackageProofs.SourceRatios.TargetComparisons
import Hilbert16.PackageProofs.WeightedMaximum.FinalBounds
import Hilbert16.PackageProofs.WeightedMaximum.FixedCutMaximum
import Hilbert16.Separation.BranchAvoidance
import Hilbert16.Separation.DefectCorrection
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.RateDefects
/-!
Exact defects of the coupled value after a holomorphic exponential gauge.
The derivative identity and measurability use the actual full-domain value;
no measurability of the individual source representatives is needed. These
are the weighted-source identities in §3, lines 823–853.
-/

open Set Filter MeasureTheory Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The proxy family's uncorrected value is the actual full coupled value
on its entire narrowed domain. -/
theorem proxyValue_eqOn_fullCoupledValue (Q : CoupledQuantitativeControl G)
    (B : CoupledProxyFamily G) (i : ι) :
    EqOn (B.value i) (fullCoupledValue G i) (B.domain i) := by
  rintro z ⟨sign, hz⟩
  exact (B.value_on i sign hz).trans
    ((fullCoupledValue_eqOn Q i sign ((B.narrowing i).coupled_subset sign hz)).symm)

/-- The local defect also retains the original full value's derivative. -/
theorem pathDefect_proxyValue (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    {i : ι} {z : ℂ} (hz : z ∈ B.domain i) :
    pathDefect (B.value i) z = pathDefect (fullCoupledValue G i) z := by
  apply pathDefect_congr
  filter_upwards [(B.domain_open i).mem_nhds hz] with w hw
  exact proxyValue_eqOn_fullCoupledValue Q B i hw

/-- The exponential weight used in the coupled maximum estimate. -/
noncomputable def coupledGauge (B : CoupledProxyFamily G) (i : ι) (H D : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((H : ℂ) * B.barrier i z - (D : ℂ) * B.scale i p z)

/-- The modulus of the actual gauge retains both real exponents. -/
theorem norm_coupledGauge (B : CoupledProxyFamily G) (i : ι) (H D : ℝ) (z : ℂ) :
    ‖coupledGauge B i H D z‖ =
      Real.exp (H * B.x i z - D * (B.scale i p z).re) := by
  simp [coupledGauge, Complex.norm_exp, CoupledProxyFamily.x]

/-- Pointwise barrier holomorphy gives holomorphy of its actual gauge. -/
theorem differentiableAt_coupledGauge (B : CoupledProxyFamily G) {i : ι} {z : ℂ}
    (H D : ℝ) (hz : z ∈ B.domain i) (hbarrier : DifferentiableAt ℂ (B.barrier i) z) :
    DifferentiableAt ℂ (coupledGauge B i H D) z := by
  have hscale := (B.scale_holomorphic i p le_rfl z (subset_closure hz)).differentiableAt
  exact ((hbarrier.const_mul (H : ℂ)).sub (hscale.const_mul (D : ℂ))).cexp

/-- Holomorphy of the barrier gives holomorphy of its actual gauge. -/
theorem differentiableOn_coupledGauge (B : CoupledProxyFamily G) (i : ι) (H D : ℝ)
    (hbarrier : DifferentiableOn ℂ (B.barrier i) (B.domain i)) :
    DifferentiableOn ℂ (coupledGauge B i H D) (B.domain i) := by
  intro z hz
  exact (differentiableAt_coupledGauge B H D hz
    (hbarrier.differentiableAt ((B.domain_open i).mem_nhds hz))).differentiableWithinAt

/-- Multiplying by a holomorphic gauge multiplies the actual defect by
that gauge in the open window, using only holomorphy at the evaluation point.
Source: 03-separation.tex:91–112,337–377. -/
theorem pathDefect_coupledWeightedValue_at (B : CoupledProxyFamily G) {i : ι} {z : ℂ}
    (H D : ℝ) (hz : z ∈ B.domain i) (hwin : (A.test i).workingAnchor - R.backstep < z.re)
    (hbarrier : DifferentiableAt ℂ (B.barrier i) z) :
    pathDefect (coupledWeightedValue B i H D) z =
      coupledGauge B i H D z * pathDefect (B.value i) z := by
  have hf := (B.value_smooth i).differentiableOn_one.differentiableAt
    (((B.domain_open i).inter (isOpen_lt continuous_const Complex.continuous_re)).mem_nhds
      ⟨hz, hwin⟩)
  have hg := differentiableAt_coupledGauge B H D hz hbarrier
  change pathDefect (fun w => B.value i w * coupledGauge B i H D w) z = _
  rw [pathDefect_mul hf (hg.hasFDerivAt.restrictScalars ℝ).differentiableAt,
    pathDefect_eq_zero_of_differentiableAt hg, mul_zero, zero_add]

/-- Multiplying by a holomorphic gauge introduces no additional source. -/
theorem pathDefect_coupledWeightedValue (B : CoupledProxyFamily G) {i : ι} {z : ℂ}
    (H D : ℝ) (hz : z ∈ B.domain i) (hwin : (A.test i).workingAnchor - R.backstep < z.re)
    (hbarrier : DifferentiableOn ℂ (B.barrier i) (B.domain i)) :
    pathDefect (coupledWeightedValue B i H D) z =
      coupledGauge B i H D z * pathDefect (B.value i) z :=
  pathDefect_coupledWeightedValue_at B H D hz hwin
    (hbarrier.differentiableAt ((B.domain_open i).mem_nhds hz))

/-- The frozen weighted source is the zero extension of the gauge times
the actual value defect on the full cut domain. -/
theorem coupledWeightedSource_eq_indicator_defect (B : CoupledProxyFamily G)
    (i : ι) (left H D : ℝ)
    (hbarrier : DifferentiableOn ℂ (B.barrier i) (B.domain i))
    (hwleft : (A.test i).workingAnchor - R.backstep ≤ left) :
    coupledWeightedSource B i left H D =
      (B.domain i ∩ {w : ℂ | left < w.re}).indicator
        (fun z => coupledGauge B i H D z * pathDefect (B.value i) z) := by
  apply indicator_congr
  intro z hz
  exact pathDefect_coupledWeightedValue B H D hz.1 (hwleft.trans_lt hz.2) hbarrier

/-- The actual weighted source is measurable even when its individual
source representatives have no measurability fields. -/
theorem aestronglyMeasurable_coupledWeightedSource (B : CoupledProxyFamily G)
    (i : ι) (left H D : ℝ)
    (hbarrier : DifferentiableOn ℂ (B.barrier i) (B.domain i))
    (hwleft : (A.test i).workingAnchor - R.backstep ≤ left) :
    AEStronglyMeasurable (coupledWeightedSource B i left H D) volume := by
  rw [coupledWeightedSource_eq_indicator_defect B i left H D hbarrier hwleft]
  have hopen : IsOpen (B.domain i ∩ {w : ℂ | left < w.re}) :=
    (B.domain_open i).inter (isOpen_lt continuous_const Complex.continuous_re)
  apply (aestronglyMeasurable_indicator_iff hopen.measurableSet).mpr
  exact (((differentiableOn_coupledGauge B i H D hbarrier).continuousOn.mono
    inter_subset_left).mul ((continuousOn_pathDefect
      ((B.domain_open i).inter (isOpen_lt continuous_const Complex.continuous_re))
      (B.value_smooth i)).mono (B.cut_window i hwleft))).aestronglyMeasurable
        hopen.measurableSet

/-- At every retained source point the weighted defect is exactly the
original finite source sum times the holomorphic gauge. -/
theorem coupledWeightedSource_eq_finite_sum (Q : CoupledQuantitativeControl G)
    (B : CoupledProxyFamily G) {i : ι} {sign : Bool} {z : ℂ} (left H D : ℝ)
    (hbarrier : DifferentiableOn ℂ (B.barrier i) (B.domain i))
    (hwleft : (A.test i).workingAnchor - R.backstep ≤ left)
    (hz : z ∈ coupledDomain (B.narrowing i).geometry sign p) (hleft : left < z.re)
    (hready : G.bounds.threshold.Ready (A.test i).path z.re) :
    coupledWeightedSource B i left H D z =
      coupledGauge B i H D z * ∑ q, ((G.packet i sign).source q).value z := by
  have hdom : z ∈ B.domain i := ⟨sign, hz⟩
  rw [coupledWeightedSource_eq_indicator_defect B i left H D hbarrier hwleft,
    indicator_of_mem (show z ∈ B.domain i ∩ {w : ℂ | left < w.re} from ⟨hdom, hleft⟩),
    pathDefect_proxyValue Q B hdom]
  congr 1
  exact fullCoupledValue_exact_defect Q ((B.narrowing i).coupled_subset sign hz)
    ⟨hwleft.trans hleft.le, hready⟩

/-- Holomorphy on the actual cut domain suffices for the weighted source
identity; no assumption is needed to the left of the cut. -/
theorem coupledWeightedSource_eq_indicator_defect_on_cut (B : CoupledProxyFamily G)
    (i : ι) (left H D : ℝ)
    (hbarrier : DifferentiableOn ℂ (B.barrier i) (B.domain i ∩ {w : ℂ | left < w.re}))
    (hwleft : (A.test i).workingAnchor - R.backstep ≤ left) :
    coupledWeightedSource B i left H D =
      (B.domain i ∩ {w : ℂ | left < w.re}).indicator
        (fun z => coupledGauge B i H D z * pathDefect (B.value i) z) := by
  have hopen : IsOpen (B.domain i ∩ {w : ℂ | left < w.re}) :=
    (B.domain_open i).inter (isOpen_lt continuous_const Complex.continuous_re)
  apply indicator_congr
  intro z hz
  exact pathDefect_coupledWeightedValue_at B H D hz.1 (hwleft.trans_lt hz.2)
    (hbarrier.differentiableAt (hopen.mem_nhds hz))

/-- The weighted source is measurable when its barrier is holomorphic on
the cut domain alone. -/
theorem aestronglyMeasurable_coupledWeightedSource_on_cut (B : CoupledProxyFamily G)
    (i : ι) (left H D : ℝ)
    (hbarrier : DifferentiableOn ℂ (B.barrier i) (B.domain i ∩ {w : ℂ | left < w.re}))
    (hwleft : (A.test i).workingAnchor - R.backstep ≤ left) :
    AEStronglyMeasurable (coupledWeightedSource B i left H D) volume := by
  rw [coupledWeightedSource_eq_indicator_defect_on_cut B i left H D hbarrier hwleft]
  have hopen : IsOpen (B.domain i ∩ {w : ℂ | left < w.re}) :=
    (B.domain_open i).inter (isOpen_lt continuous_const Complex.continuous_re)
  have hg : DifferentiableOn ℂ (coupledGauge B i H D) (B.domain i ∩ {w : ℂ | left < w.re}) := by
    intro z hz
    exact (differentiableAt_coupledGauge B H D hz.1
      (hbarrier.differentiableAt (hopen.mem_nhds hz))).differentiableWithinAt
  apply (aestronglyMeasurable_indicator_iff hopen.measurableSet).mpr
  exact (hg.continuousOn.mul ((continuousOn_pathDefect
    ((B.domain_open i).inter (isOpen_lt continuous_const Complex.continuous_re))
    (B.value_smooth i)).mono (B.cut_window i hwleft))).aestronglyMeasurable hopen.measurableSet

/-- All sufficiently far cuts have measurable actual weighted sources,
for every weight and growth coefficient, from the proxy fields alone. -/
theorem exists_coupledWeightedSource_measurable_tail (G : CoupledFamily A E p ell)
    (B : CoupledProxyFamily G) :
    ∀ i, ∃ start : ℝ, ∀ left : ℝ, start ≤ left → ∀ H D : ℝ,
      AEStronglyMeasurable (coupledWeightedSource B i left H D) volume := by
  intro i
  obtain ⟨start, hstart⟩ := exists_proxy_barrier_holomorphic_tail G B i
  exact ⟨max start ((A.test i).workingAnchor - R.backstep), fun left hleft H D =>
    aestronglyMeasurable_coupledWeightedSource_on_cut B i left H D
      (hstart left ((le_max_left _ _).trans hleft)) ((le_max_right _ _).trans hleft)⟩

end Hilbert16.Separation

#print axioms Hilbert16.Separation.proxyValue_eqOn_fullCoupledValue
#print axioms Hilbert16.Separation.pathDefect_proxyValue
#print axioms Hilbert16.Separation.norm_coupledGauge
#print axioms Hilbert16.Separation.differentiableOn_coupledGauge
#print axioms Hilbert16.Separation.pathDefect_coupledWeightedValue
#print axioms Hilbert16.Separation.coupledWeightedSource_eq_indicator_defect
#print axioms Hilbert16.Separation.aestronglyMeasurable_coupledWeightedSource
#print axioms Hilbert16.Separation.coupledWeightedSource_eq_finite_sum

#print axioms Hilbert16.Separation.differentiableAt_coupledGauge
#print axioms Hilbert16.Separation.pathDefect_coupledWeightedValue_at
#print axioms Hilbert16.Separation.coupledWeightedSource_eq_indicator_defect_on_cut
#print axioms Hilbert16.Separation.aestronglyMeasurable_coupledWeightedSource_on_cut
#print axioms Hilbert16.Separation.exists_coupledWeightedSource_measurable_tail
