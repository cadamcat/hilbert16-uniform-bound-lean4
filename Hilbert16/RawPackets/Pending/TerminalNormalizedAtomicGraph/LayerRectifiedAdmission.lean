import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripProfiles
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
/-! # One fixed cut admits the actual original inputs to the rectified source -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

theorem layerRectifiedParameter_tendsto {p : ℕ} {η : ℕ → Space p} {δ : ℕ → ℝ}
    {η₀ : Space p} {δ₀ : ℝ} (hη : Tendsto η atTop (𝓝 η₀)) (hδ : Tendsto δ atTop (𝓝 δ₀)) :
    Tendsto (fun n => layerRectifiedParameter (η n) (δ n)) atTop
      (𝓝 (layerRectifiedParameter η₀ δ₀)) := by
  apply tendsto_pi_nhds.mpr
  intro j
  refine Fin.cases ?_ (fun j => ?_) j
  · exact hδ
  · exact (tendsto_pi_nhds.mp hη) j

def layerRectifiedArguments {a : ℕ} {K : ScalarKernel a} {S : LayerSpec}
    (C : LayerCertificate K S) {η : Space S.ordinaryDimension}
    {W : Set (ComplexSpace (S.ordinaryDimension + 3))}
    {V : ComplexSpace (S.ordinaryDimension + 3) → ℂ}
    (R : LayerRectifiedFieldRoom S η W V) (v A : ℝ) (x : Space a) : LayerPoint R.spec :=
  (layerEquiv S.left.count S.right.count (S.ordinaryDimension + 1)).symm
    ((C.layout x).1 - 2 * A, layerProfiles S.left A 1 (C.layout x).2.1,
      layerProfiles S.right A 1 (C.layout x).2.2.1,
      K.solution x (A / (C.layout x).1) - S.base.stateCenter - v,
      layerRectifiedParameter (C.layout x).2.2.2.2 (A / (C.layout x).1))

/-- After the actual source radii have been fixed, one fixed fast cut
admits both original inner amplitudes and the input measured from the same
fast endpoint. The residual clock diverges and the independent ordinary
tuple converges strictly inside that same source's parameter room.
Source: 07-regular.tex:68–81; 10-terminal.tex:890–945,973–1029. -/
theorem layer_rectified_source_fixed_cut {a : ℕ} {K : ScalarKernel a} {S : LayerSpec}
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
    ∃ A : ℝ, 0 < A ∧ |z A - v| < Q.room.inRad ∧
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
    have ha := (C.admitted x).mp hx
    constructor
    · exact ((layerProfiles_norm_le_exponential _ _ _ hA.le).trans
        (mul_le_mul_of_nonneg_right ha.2.1.le (Real.exp_nonneg _))).trans_lt hsmall
    · exact ((layerProfiles_norm_le_exponential _ _ _ hA.le).trans
        (mul_le_mul_of_nonneg_right ha.2.2.1.le (Real.exp_nonneg _))).trans_lt hsmall
  have hclock : Tendsto (fun n => (C.layout (sequence n)).1 - 2 * A) atTop atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-(2 * A)) large
  have hδ : Tendsto (fun n => A / (C.layout (sequence n)).1) atTop (𝓝 (0 : ℝ)) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      (tendsto_const_nhds (x := A)).mul (tendsto_inv_atTop_zero.comp large)
  have hparam := layerRectifiedParameter_tendsto hη hδ
  have hinput := (hfixed A hA).sub_const v
  refine ⟨A, hA, hnear, hprofiles, hclock, hparam, hinput, ?_⟩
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
