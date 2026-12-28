import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripProfiles
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
/-! # A retained quantitative margin at the actual source cut -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

/-- The closed original amplitude box has one quantitative decaying
bound for both reanchored profile vectors. Source: 10-terminal.tex:890–945. -/
theorem layer_rectified_profiles_bound {a : ℕ} {K : ScalarKernel a} {S : LayerSpec}
    (C : LayerCertificate K S) (A : ℝ) (hA : 0 ≤ A) (x : Space a) (hx : x ∈ K.domain) :
    ‖layerProfiles S.left A 1 (C.layout x).2.1‖ ≤ C.amplitude * Real.exp (-A) ∧
    ‖layerProfiles S.right A 1 (C.layout x).2.2.1‖ ≤ C.amplitude * Real.exp (-A) := by
  have ha := (C.admitted x).mp hx
  exact ⟨(layerProfiles_norm_le_exponential _ _ _ hA).trans
    (mul_le_mul_of_nonneg_right ha.2.1.le (Real.exp_nonneg _)),
    (layerProfiles_norm_le_exponential _ _ _ hA).trans
      (mul_le_mul_of_nonneg_right ha.2.2.1.le (Real.exp_nonneg _))⟩

/-- One cut is chosen after the actual source. Its strict quantitative
profile margin is retained together with the same cut's input and actual
admission. Source: 07-regular.tex:68–81; 10-terminal.tex:973–1029. -/
theorem layer_rectified_source_fixed_cut_margin {a : ℕ} {K : ScalarKernel a} {S : LayerSpec}
    (C : LayerCertificate K S) (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ K.domain)
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (z : ℝ → ℝ) (v : ℝ) (hv : Tendsto z atTop (𝓝 v))
    (hfixed : ∀ A : ℝ, 0 < A → Tendsto
      (fun n => K.solution (sequence n) (A / (C.layout (sequence n)).1) - S.base.stateCenter)
      atTop (𝓝 (z A)))
    {η : Space S.ordinaryDimension}
    (hη : Tendsto (fun n => (C.layout (sequence n)).2.2.2.2) atTop (𝓝 η))
    {W : Set (ComplexSpace (S.ordinaryDimension + 3))}
    {V : ComplexSpace (S.ordinaryDimension + 3) → ℂ}
    (R : LayerRectifiedFieldRoom S η W V) (Q : LayerRectifiedSource R) :
    ∃ A : ℝ, 0 < A ∧ C.amplitude * Real.exp (-A) < Q.room.amp ∧ |z A - v| < Q.room.inRad ∧
      (∀ x ∈ K.domain, ‖layerProfiles S.left A 1 (C.layout x).2.1‖ < Q.room.amp ∧
        ‖layerProfiles S.right A 1 (C.layout x).2.2.1‖ < Q.room.amp) ∧
      Tendsto (fun n => (C.layout (sequence n)).1 - 2 * A) atTop atTop ∧
      Tendsto (fun n => layerRectifiedParameter (C.layout (sequence n)).2.2.2.2
        (A / (C.layout (sequence n)).1)) atTop (𝓝 (layerRectifiedParameter η 0)) ∧
      Tendsto (fun n => K.solution (sequence n) (A / (C.layout (sequence n)).1) - S.base.stateCenter - v)
        atTop (𝓝 (z A - v)) ∧
      ∀ᶠ n in atTop, layerRectifiedArguments C R v A (sequence n) ∈ Q.room.kernel.domain := by
  have hz : Tendsto (fun A => |z A - v|) atTop (𝓝 (0 : ℝ)) := by
    simpa only [sub_self, abs_zero] using (hv.sub_const v).abs
  have hc : Tendsto (fun A : ℝ => C.amplitude * Real.exp (-A)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := C.amplitude)).mul Real.tendsto_exp_neg_atTop_nhds_zero
  obtain ⟨A, hA, hnear, hsmall⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((hz.eventually (Iio_mem_nhds Q.room.inRad_pos)).and
      (hc.eventually (Iio_mem_nhds Q.room.amp_pos)))).exists
  have hprofiles (x : Space a) (hx : x ∈ K.domain) :
      ‖layerProfiles S.left A 1 (C.layout x).2.1‖ < Q.room.amp ∧
      ‖layerProfiles S.right A 1 (C.layout x).2.2.1‖ < Q.room.amp := by
    have h := layer_rectified_profiles_bound C A hA.le x hx
    exact ⟨h.1.trans_lt hsmall, h.2.trans_lt hsmall⟩
  have hclock : Tendsto (fun n => (C.layout (sequence n)).1 - 2 * A) atTop atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-(2 * A)) large
  have hδ : Tendsto (fun n => A / (C.layout (sequence n)).1) atTop (𝓝 (0 : ℝ)) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      (tendsto_const_nhds (x := A)).mul (tendsto_inv_atTop_zero.comp large)
  have hparam := layerRectifiedParameter_tendsto hη hδ
  have hinput := (hfixed A hA).sub_const v
  refine ⟨A, hA, hsmall, hnear, hprofiles, hclock, hparam, hinput, ?_⟩
  have hinputBound : ∀ᶠ n in atTop,
      |K.solution (sequence n) (A / (C.layout (sequence n)).1) - S.base.stateCenter - v| < Q.room.inRad :=
    hinput.abs.eventually (Iio_mem_nhds hnear)
  have hp : Tendsto (fun n => ‖layerRectifiedParameter (C.layout (sequence n)).2.2.2.2
      (A / (C.layout (sequence n)).1) - layerRectifiedParameter η 0‖) atTop (𝓝 (0 : ℝ)) := by
    simpa only [sub_self, norm_zero] using (hparam.sub_const (layerRectifiedParameter η 0)).norm
  filter_upwards [hclock.eventually (eventually_gt_atTop Q.room.thr), hinputBound,
    hp.eventually (Iio_mem_nhds Q.room.pSlack_pos)] with n hn hi hp
  apply ((Q.room.certificate Q.positive).admitted _).mpr
  change Q.room.thr < ((layerEquiv S.left.count S.right.count (S.ordinaryDimension + 1)) (layerRectifiedArguments C R v A (sequence n))).1 ∧
    ‖((layerEquiv S.left.count S.right.count (S.ordinaryDimension + 1)) (layerRectifiedArguments C R v A (sequence n))).2.1‖ < Q.room.amp ∧
    ‖((layerEquiv S.left.count S.right.count (S.ordinaryDimension + 1)) (layerRectifiedArguments C R v A (sequence n))).2.2.1‖ < Q.room.amp ∧
    |((layerEquiv S.left.count S.right.count (S.ordinaryDimension + 1)) (layerRectifiedArguments C R v A (sequence n))).2.2.2.1 - 0| < Q.room.inRad ∧
    ‖((layerEquiv S.left.count S.right.count (S.ordinaryDimension + 1)) (layerRectifiedArguments C R v A (sequence n))).2.2.2.2 -
      layerRectifiedParameter η 0‖ < Q.room.pSlack
  simp only [layerRectifiedArguments, ContinuousLinearEquiv.apply_symm_apply, sub_zero]
  exact ⟨hn, (hprofiles _ (admitted n)).1, (hprofiles _ (admitted n)).2, hi, hp⟩


end Hilbert16.RawPackets
