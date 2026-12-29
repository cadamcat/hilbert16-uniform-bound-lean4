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

end Hilbert16.Separation
