import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.WeightedMaximum.DefectCalculus
import Hilbert16.PackageProofs.WeightedMaximum.SourceHeights
/-!
# The actual weighted defect on a fixed cut

The proxy value agrees locally with each original packet value. The
holomorphic exponential gauge multiplies that packet's exact finite
source sum. Smoothness of the weighted value gives measurable extension
by zero on the chosen cut, with no further source threshold.
Source: 03-separation.tex:337–377,823–853.
-/

noncomputable section

namespace Hilbert16.PackageProofs.WeightedMaximum

open Set Filter MeasureTheory Hilbert16.Blueprint
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The weighted actual proxy value.
Source: 03-separation.tex:823–853. -/
def weightedValue (B : CoupledProxyFamily G) (i : ι) (H D : ℝ) (z : ℂ) : ℂ :=
  B.value i z * Complex.exp ((H : ℂ) * B.barrier i z - (D : ℂ) * B.scale i p z)

/-- The actual weighted defect, extended by zero from the fixed cut.
Source: 03-separation.tex:337–377,823–853. -/
def weightedSource (B : CoupledProxyFamily G) (i : ι) (left H D : ℝ) : ℂ → ℂ :=
  (B.domain i ∩ {w : ℂ | left < w.re}).indicator (valueDefect (weightedValue B i H D))

/-- Near a retained point, the proxy value is the original packet value
of that same side. Source: 03-separation.tex:270–294,321–433. -/
theorem proxy_value_eventually_packet (Q : CoupledQuantitativeControl G)
    (B : CoupledProxyFamily G) {i : ι} {sign : Bool} {z : ℂ}
    (hz : z ∈ coupledDomain (B.narrowing i).geometry sign p) :
    B.value i =ᶠ[𝓝 z] (G.packet i sign).value := by
  have hdom : z ∈ B.domain i := ⟨sign, hz⟩
  have horiginal := (B.narrowing i).coupled_subset sign hz
  filter_upwards [(B.domain_open i).mem_nhds hdom,
    (Q.domains_open i sign).mem_nhds horiginal] with w hw hold
  obtain ⟨side, hside⟩ := hw
  have hsideOriginal := (B.narrowing i).coupled_subset side hside
  have hvalue := B.value_on i side hside
  cases sign <;> cases side
  · exact hvalue
  · exact hvalue.trans (Q.value_overlap i ⟨hsideOriginal, hold⟩)
  · exact hvalue.trans (Q.value_overlap i ⟨hold, hsideOriginal⟩).symm
  · exact hvalue

/-- The actual proxy defect is the original packet's finite source sum;
proxy readiness supplies the original packet threshold.
Source: 03-separation.tex:321–377,823–853. -/
theorem valueDefect_proxy_eq_sources (Q : CoupledQuantitativeControl G)
    (B : CoupledProxyFamily G) {i : ι} {sign : Bool} {z : ℂ}
    (hz : z ∈ coupledDomain (B.narrowing i).geometry sign p)
    (hzw : (A.test i).workingAnchor - R.backstep ≤ z.re) :
    valueDefect (B.value i) z = ∑ q, ((G.packet i sign).source q).value z := by
  rw [valueDefect_congr (proxy_value_eventually_packet Q B hz)]
  exact (G.packet i sign).exact_defect z ((B.narrowing i).coupled_subset sign hz)
    ⟨hzw, B.far.packet_ready i z.re (B.ready i z ⟨sign, hz⟩)⟩

/-- Actual cut-barrier holomorphy gives holomorphy of its exponential gauge.
Source: 03-separation.tex:823–853. -/
theorem differentiableAt_weighted_gauge (B : CoupledProxyFamily G)
    {i : ι} {z : ℂ} (H D : ℝ) (hz : z ∈ B.domain i)
    (hbarrier : DifferentiableAt ℂ (B.barrier i) z) :
    DifferentiableAt ℂ
      (fun w => Complex.exp ((H : ℂ) * B.barrier i w - (D : ℂ) * B.scale i p w)) z := by
  have hscale := (B.scale_holomorphic i p le_rfl z (subset_closure hz)).differentiableAt
  exact ((hbarrier.const_mul (H : ℂ)).sub (hscale.const_mul (D : ℂ))).cexp

/-- Weighting multiplies the actual defect by the holomorphic gauge.
Source: 03-separation.tex:823–853. -/
theorem valueDefect_weightedValue (B : CoupledProxyFamily G)
    {i : ι} {z : ℂ} (H D : ℝ) (hz : z ∈ B.domain i)
    (hzw : (A.test i).workingAnchor - R.backstep < z.re)
    (hbarrier : DifferentiableAt ℂ (B.barrier i) z) :
    valueDefect (weightedValue B i H D) z =
      Complex.exp ((H : ℂ) * B.barrier i z - (D : ℂ) * B.scale i p z) *
        valueDefect (B.value i) z := by
  have hf := (B.value_smooth i).differentiableOn_one.differentiableAt
    (((B.domain_open i).inter (isOpen_lt continuous_const Complex.continuous_re)).mem_nhds
      ⟨hz, hzw⟩)
  have hg := differentiableAt_weighted_gauge B H D hz hbarrier
  change valueDefect (fun w => B.value i w *
    Complex.exp ((H : ℂ) * B.barrier i w - (D : ℂ) * B.scale i p w)) z = _
  rw [valueDefect_mul hf (hg.hasFDerivAt.restrictScalars ℝ).differentiableAt,
    valueDefect_eq_zero_of_differentiableAt hg, mul_zero, zero_add]

/-- The actual weighted value is C¹ on its original fixed cut.
Source: 03-separation.tex:823–853. -/
theorem contDiffOn_weightedValue_on_cut (B : CoupledProxyFamily G)
    (i : ι) (left H D : ℝ)
    (hbarrier : DifferentiableOn ℂ (B.barrier i) (B.domain i ∩ {w : ℂ | left < w.re}))
    (hwin : (A.test i).workingAnchor - R.backstep ≤ left) :
    ContDiffOn ℝ 1 (weightedValue B i H D) (B.domain i ∩ {w : ℂ | left < w.re}) := by
  let U := B.domain i ∩ {w : ℂ | left < w.re}
  have hU : IsOpen U := (B.domain_open i).inter (isOpen_lt continuous_const Complex.continuous_re)
  have hg : DifferentiableOn ℂ
      (fun w => Complex.exp ((H : ℂ) * B.barrier i w - (D : ℂ) * B.scale i p w)) U := by
    intro z hz
    exact (differentiableAt_weighted_gauge B H D hz.1
      (hbarrier.differentiableAt (hU.mem_nhds hz))).differentiableWithinAt
  exact ((B.value_smooth i).mono (B.cut_window i hwin)).mul
    ((hg.contDiffOn hU).restrict_scalars ℝ)

/-- The zero-extended actual weighted defect is measurable on the fixed
cut, without hypotheses on individual source representatives.
Source: 03-separation.tex:337–377,823–853. -/
theorem aestronglyMeasurable_weightedSource_on_cut (B : CoupledProxyFamily G)
    (i : ι) (left H D : ℝ)
    (hbarrier : DifferentiableOn ℂ (B.barrier i) (B.domain i ∩ {w : ℂ | left < w.re}))
    (hwin : (A.test i).workingAnchor - R.backstep ≤ left) :
    AEStronglyMeasurable (weightedSource B i left H D) volume := by
  apply aestronglyMeasurable_indicator_valueDefect
    ((B.domain_open i).inter (isOpen_lt continuous_const Complex.continuous_re))
  exact contDiffOn_weightedValue_on_cut B i left H D hbarrier hwin

/-- The weighted defect is the gauge times the SAME packet's exact finite
source sum on every retained source point. All readiness is supplied by B.
Source: 03-separation.tex:823–853. -/
theorem weightedSource_eq_finite_sum (Q : CoupledQuantitativeControl G)
    (B : CoupledProxyFamily G) {i : ι} {sign : Bool} {z : ℂ} (left H D : ℝ)
    (hbarrier : DifferentiableOn ℂ (B.barrier i) (B.domain i ∩ {w : ℂ | left < w.re}))
    (hwin : (A.test i).workingAnchor - R.backstep ≤ left)
    (hz : z ∈ coupledDomain (B.narrowing i).geometry sign p) (hleft : left < z.re) :
    weightedSource B i left H D z =
      Complex.exp ((H : ℂ) * B.barrier i z - (D : ℂ) * B.scale i p z) *
        ∑ q, ((G.packet i sign).source q).value z := by
  have hcut : z ∈ B.domain i ∩ {w : ℂ | left < w.re} := ⟨⟨sign, hz⟩, hleft⟩
  have hopen : IsOpen (B.domain i ∩ {w : ℂ | left < w.re}) :=
    (B.domain_open i).inter (isOpen_lt continuous_const Complex.continuous_re)
  rw [weightedSource, indicator_of_mem hcut,
    valueDefect_weightedValue B H D hcut.1 (lt_of_le_of_lt hwin hleft)
      (hbarrier.differentiableAt (hopen.mem_nhds hcut)),
    valueDefect_proxy_eq_sources Q B hz (le_of_lt (lt_of_le_of_lt hwin hleft))]

end Hilbert16.PackageProofs.WeightedMaximum
