import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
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
/-!
The angular width shrinks at least exponentially in the real coordinate,
since every owning rate dominates the final exponential rate. Consequently
the entire coupled domain has one common finite area, before any numerical
source threshold or weight is chosen. Source: §3, lines 337–360 and 833–853.
-/

noncomputable section

open Set Filter MeasureTheory Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.PackageProofs.WeightedMaximum

/-- The open exponential cusp in the right half-plane. -/
def rightExponentialCusp (width : ℝ) : Set ℂ :=
  {z | 0 < z.re ∧ |z.im| < width * Real.exp (-z.re)}

/-- Its area is twice its initial half-width. -/
theorem volume_rightExponentialCusp (width : ℝ) (hwidth : 0 ≤ width) :
    volume (rightExponentialCusp width) = ENNReal.ofReal (2 * width) := by
  let f : ℝ → ℝ := fun u => -(width * Real.exp (-u))
  let g : ℝ → ℝ := fun u => width * Real.exp (-u)
  let S := regionBetween f g (Ioi (0 : ℝ))
  have hpre : Complex.measurableEquivRealProd ⁻¹' S = rightExponentialCusp width := by
    ext z
    simp only [mem_preimage, S, regionBetween, mem_ofPred_eq,
      Complex.measurableEquivRealProd_apply, mem_Ioi, mem_Ioo, f, g,
      rightExponentialCusp, abs_lt]
  have hf : IntegrableOn f (Ioi (0 : ℝ)) :=
    ((integrableOn_exp_neg_Ioi 0).const_mul width).neg
  have hg : IntegrableOn g (Ioi (0 : ℝ)) :=
    (integrableOn_exp_neg_Ioi 0).const_mul width
  have harea : (volume.prod volume) S = ENNReal.ofReal (2 * width) := by
    rw [volume_regionBetween_eq_integral hf hg measurableSet_Ioi
      (fun u _ => by dsimp only [f, g]; nlinarith [Real.exp_pos (-u)])]
    have hdiff : g - f = fun u => (2 * width) * Real.exp (-u) := by
      funext u
      simp only [Pi.sub_apply, f, g]
      ring
    rw [hdiff, integral_const_mul, integral_exp_neg_Ioi]
    simp
  calc
    volume (rightExponentialCusp width) = volume (Complex.measurableEquivRealProd ⁻¹' S) :=
      congrArg volume hpre.symm
    _ = volume S := Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv S
    _ = _ := by rw [Measure.volume_eq_prod]; exact harea

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- The normalized last reference logarithm differentiates to the
exponential on its original open real ray. -/
theorem smallest_rate_eq_exp (P : FreePath F) {u : ℝ} (hu : P.start < u) :
    P.rate P.smallestNode u = Real.exp u := by
  have heq : P.referenceLog P.smallestNode =ᶠ[𝓝 u] Real.exp := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with v hv
    exact P.smallest_log v hv
  exact heq.deriv_eq.trans (Real.hasDerivAt_exp u).deriv

/-- Every band already has exponential width on its entire original
domain, including the initial portion before smaller-error thresholds. -/
theorem band_mem_right_exponential_cusp_bound (geometry : AngularGeometry P)
    {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (geometry.room sign j).domain) :
    0 < z.re ∧ |z.im| ≤ geometry.constant * Real.exp (-z.re) := by
  have hpath : P.start < z.re := by
    apply geometry.path_start.trans_lt
    simpa only [geometry.common_start] using hz.1
  have hclock := geometry.reference_positive sign j P.smallestNode z.re hz.1
  rw [P.smallest_log z.re hpath] at hclock
  have hfinal : P.rate P.smallestNode z.re = Real.exp z.re := smallest_rate_eq_exp P hpath
  have hrate : Real.exp z.re ≤ P.rate j z.re := by
    by_cases hj : j = P.smallestNode
    · rw [hj, hfinal]
    · have hjlt : j < P.smallestNode := by
        have hne : j.val ≠ P.smallestNode.val := fun h => hj (Fin.ext h)
        have hlast := P.smallest_last
        have hjBound := j.isLt
        change j.val < P.smallestNode.val
        omega
      exact hfinal ▸ (geometry.real_rate_order sign j j P.smallestNode z.re hz.1 hjlt).le
  refine ⟨Real.one_lt_exp_iff.mp hclock, (geometry.angular_width sign j z hz).trans ?_⟩
  calc
    geometry.constant / P.rate j z.re ≤ geometry.constant / Real.exp z.re :=
      div_le_div_of_nonneg_left geometry.constant_positive.le (Real.exp_pos _) hrate
    _ = geometry.constant * Real.exp (-z.re) := by rw [div_eq_mul_inv, Real.exp_neg]

variable {Tag : Type} {n : ℕ} {b : Space n} {C : PacketCore Tag F n b}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m}
  {G : CoupledFamily A E p ell}

/-- Every actual narrowed full domain has the same exponential width. -/
theorem proxy_domain_exponential_width (B : CoupledProxyFamily G) {i : ι} {z : ℂ}
    (hz : z ∈ B.domain i) : 0 < z.re ∧ |z.im| ≤ A.commonBound * Real.exp (-z.re) := by
  obtain ⟨sign, hsign⟩ := hz
  obtain ⟨j, _, hband, _⟩ := (B.narrowing i).coupled_subset sign hsign
  obtain ⟨hre, him⟩ := band_mem_right_exponential_cusp_bound (A.test i).geometry hband
  exact ⟨hre, him.trans (mul_le_mul_of_nonneg_right (A.geometry_bound i) (Real.exp_pos _).le)⟩

/-- The common area bound is independent of the member, left cut, weight,
and all return times to smaller ordinary neighborhoods. -/
theorem volume_proxy_domain_le (B : CoupledProxyFamily G) (i : ι) :
    volume (B.domain i) ≤ ENNReal.ofReal (4 * A.commonBound) := by
  have hsubset : B.domain i ⊆ rightExponentialCusp (2 * A.commonBound) := by
    intro z hz
    obtain ⟨hre, him⟩ := proxy_domain_exponential_width B hz
    refine ⟨hre, him.trans_lt ?_⟩
    have hpositive := mul_pos A.commonBound_positive (Real.exp_pos (-z.re))
    nlinarith
  calc
    volume (B.domain i) ≤ volume (rightExponentialCusp (2 * A.commonBound)) := measure_mono hsubset
    _ = ENNReal.ofReal (4 * A.commonBound) := by
      rw [volume_rightExponentialCusp _ (mul_nonneg (by norm_num) A.commonBound_positive.le)]
      congr 1
      ring

/-- Every fixed cut inherits finite area without any source readiness
or geometric eligibility premise. -/
theorem volume_proxy_cut_lt_top (B : CoupledProxyFamily G) (i : ι) (left : ℝ) :
    volume (B.domain i ∩ {w : ℂ | left < w.re}) < ⊤ :=
  ((measure_mono inter_subset_left).trans (volume_proxy_domain_le B i)).trans_lt
    ENNReal.ofReal_lt_top

/-- The whole actual proxy domain also lies in one common right strip.
This bound is fixed before selecting any left column or weight. -/
theorem proxy_domain_common_right_strip (B : CoupledProxyFamily G) {i : ι} {z : ℂ}
    (hz : z ∈ B.domain i) : 0 < z.re ∧ |z.im| ≤ A.commonBound := by
  obtain ⟨hre, him⟩ := proxy_domain_exponential_width B hz
  refine ⟨hre, him.trans ?_⟩
  calc
    A.commonBound * Real.exp (-z.re) ≤ A.commonBound * 1 :=
      mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hre.le))
        A.commonBound_positive.le
    _ = A.commonBound := mul_one _

/-- The same closed strip contains the original domain closure. -/
theorem proxy_closure_common_right_strip (B : CoupledProxyFamily G) {i : ι} {z : ℂ}
    (hz : z ∈ closure (B.domain i)) : 0 ≤ z.re ∧ |z.im| ≤ A.commonBound := by
  have hclosed : IsClosed {w : ℂ | 0 ≤ w.re ∧ |w.im| ≤ A.commonBound} :=
    (isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_le Complex.continuous_im.abs continuous_const)
  apply closure_minimal (t := {w : ℂ | 0 ≤ w.re ∧ |w.im| ≤ A.commonBound}) ?_ hclosed hz
  intro w hw
  obtain ⟨hre, him⟩ := proxy_domain_common_right_strip B hw
  exact ⟨hre.le, him⟩

/-- The identity holomorphic coordinate is coercive on the original
closed proxy domain because its imaginary part is uniformly bounded. -/
theorem re_coercive_on_proxy_closure (B : CoupledProxyFamily G) (i : ι) :
    ∀ T : ℝ, ∃ radius : ℝ, ∀ z ∈ closure (B.domain i), radius ≤ ‖z‖ → T ≤ z.re := by
  intro T
  refine ⟨T + A.commonBound, ?_⟩
  intro z hz hnorm
  obtain ⟨hre, him⟩ := proxy_closure_common_right_strip B hz
  have h := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_nonneg hre] at h
  linarith

end Hilbert16.PackageProofs.WeightedMaximum
