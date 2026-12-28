import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.WeightedMaximum.FixedCutCoordinates
import Hilbert16.PackageProofs.WeightedMaximum.RealBound
import Hilbert16.PackageProofs.WeightedMaximum.WeightedDefect
/-!
# Actual weighted growth in the proxy logarithmic coordinate

Original growth and the original column readiness control the damped
modulus on the whole cut closure. Reference-scale comparison then gives
the eventual exponential growth required by the half-domain barrier.
Source: 03-separation.tex:823–832,855–883.
-/

noncomputable section

namespace Hilbert16.PackageProofs.WeightedMaximum

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- A logarithmic positive-part bound controls the original norm,
including at its zeros. -/
theorem norm_le_exp_of_logPlusNorm_le {value : ℂ} {bound : ℝ}
    (h : logPlusNorm value ≤ bound) : ‖value‖ ≤ Real.exp bound := by
  have hpos : 0 < max 1 ‖value‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  calc
    ‖value‖ ≤ max 1 ‖value‖ := le_max_right _ _
    _ = Real.exp (Real.log (max 1 ‖value‖)) := (Real.exp_log hpos).symm
    _ ≤ Real.exp bound := Real.exp_le_exp.mpr h

/-- The continuous damped modulus obeys its path-constant bound on the
entire fixed-cut closure, without any continuity assumption on the barrier. -/
theorem damped_proxy_value_le_on_cut_closure (B : CoupledProxyFamily G)
    (growth : CoupledProxyGrowth G B) (i : ι) (left : ℝ)
    (hstart : (A.test i).workingAnchor - R.backstep + growth.backstep ≤ left)
    (hready : ∀ u, left ≤ u → growth.far.threshold.Ready (A.test i).path u) {z : ℂ}
    (hz : z ∈ closure (B.domain i ∩ {w : ℂ | left < w.re})) :
    ‖B.value i z‖ * Real.exp (-growth.constant * (B.scale i p z).re) ≤
      Real.exp (growth.constant * (A.test i).path.enteringExceptional p) := by
  let U := B.domain i ∩ {w : ℂ | left < w.re}
  have hscale : ContinuousOn (fun w => (B.scale i p w).re) (closure U) :=
    Complex.continuous_re.comp_continuousOn
      ((B.scale_holomorphic i p le_rfl).continuousOn.mono (closure_mono inter_subset_left))
  have hcontinuous : ContinuousOn
      (fun w => ‖B.value i w‖ * Real.exp (-growth.constant * (B.scale i p w).re))
      (closure U) :=
    ((B.value_continuous i).mono (B.cut_closure_window i
      ((le_add_of_nonneg_right growth.backstep_nonnegative).trans hstart)
      fun u hu => growth.proxy_ready i u (hready u hu))).norm.mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hscale))
  apply le_on_closure (s := U) ?_ hcontinuous continuousOn_const hz
  intro w hw
  have hvalue := norm_le_exp_of_logPlusNorm_le
    (growth.growth i w hw.1 (hready w.re hw.2.le)
      ((hstart).trans hw.2.le))
  calc
    _ ≤ Real.exp (growth.constant * (B.scale i p w).re +
        growth.constant * (A.test i).path.enteringExceptional p) *
        Real.exp (-growth.constant * (B.scale i p w).re) :=
      mul_le_mul_of_nonneg_right hvalue (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- The actual weighted value has its original reference-scale growth
on every point of the fixed-cut closure. -/
theorem norm_weightedValue_le_growth_on_cut_closure (B : CoupledProxyFamily G)
    (growth : CoupledProxyGrowth G B) (i : ι) (left : ℝ)
    (hstart : (A.test i).workingAnchor - R.backstep + growth.backstep ≤ left)
    (hready : ∀ u, left ≤ u → growth.far.threshold.Ready (A.test i).path u) (H : ℝ) (hH : 0 ≤ H) {z : ℂ}
    (hz : z ∈ closure (B.domain i ∩ {w : ℂ | left < w.re})) :
    ‖weightedValue B i H growth.constant z‖ ≤
      Real.exp (growth.constant * (A.test i).path.enteringExceptional p) *
        Real.exp (H * B.comparison * (A.test i).path.scale p z.re) := by
  have hx : B.x i z ≤ B.comparison * (A.test i).path.scale p z.re :=
    B.barrier_bound i z (closure_mono inter_subset_left hz)
  rw [norm_weightedValue]
  calc
    _ = (‖B.value i z‖ * Real.exp (-growth.constant * (B.scale i p z).re)) *
        Real.exp (H * B.x i z) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ Real.exp (growth.constant * (A.test i).path.enteringExceptional p) *
        Real.exp (H * B.x i z) := mul_le_mul_of_nonneg_right
      (damped_proxy_value_le_on_cut_closure B growth i left hstart hready hz) (Real.exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left hx hH)) (Real.exp_pos _).le

/-- The actual weighted tail growth required by the two-stage maximum
principle holds on the closure of the original fixed cut. -/
theorem exists_weightedValue_growth_on_cut_tail (B : CoupledProxyFamily G)
    (growth : CoupledProxyGrowth G B) (i : ι) (left : ℝ)
    (hstart : (A.test i).workingAnchor - R.backstep + growth.backstep ≤ left)
    (hready : ∀ u, left ≤ u → growth.far.threshold.Ready (A.test i).path u) (H : ℝ) (hH : 0 ≤ H) :
    ∃ radius : ℝ, ∀ z ∈ closure (B.domain i ∩ {w : ℂ | left < w.re}),
      radius ≤ ‖z‖ → ‖weightedValue B i H growth.constant z‖ ≤
        Real.exp (growth.constant * (A.test i).path.enteringExceptional p) *
          Real.exp ((H * B.comparison * Real.exp 2) * Real.exp (B.logarithm i p z).re) := by
  obtain ⟨radius, hradius⟩ := exists_proxy_reference_scale_bound_on_closure_tail B i p le_rfl
  refine ⟨radius, ?_⟩
  intro z hz hnorm
  have href := hradius z (closure_mono inter_subset_left hz) hnorm
  apply (norm_weightedValue_le_growth_on_cut_closure B growth i left hstart hready H hH hz).trans
  apply mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ (H * B.comparison) * (Real.exp 2 * Real.exp (B.logarithm i p z).re) :=
      mul_le_mul_of_nonneg_left href (mul_nonneg hH B.comparison_positive.le)
    _ = _ := by ring

end Hilbert16.PackageProofs.WeightedMaximum
