import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.WeightedMaximum.DomainArea
import Hilbert16.Separation.Maximum
/-!
# Nonnegative damping on the original cut

Interior growth gives a preliminary lower bound for the scale. Frontier
growth and the bounded maximum principle for its negative exponential
remove the exceptional constant on the same cut. The original domain's
right-strip geometry supplies the identity holomorphic barrier.
Source: 03-separation.tex:823–853,877–898.
-/

noncomputable section

namespace Hilbert16.PackageProofs.WeightedMaximum

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Closing a cut preserves its closed left bound. -/
theorem left_le_re_of_mem_proxy_cut_closure (B : CoupledProxyFamily G)
    {i : ι} {left : ℝ} {z : ℂ}
    (hz : z ∈ closure (B.domain i ∩ {w : ℂ | left < w.re})) : left ≤ z.re :=
  closure_lt_subset_le continuous_const Complex.continuous_re
    (closure_mono inter_subset_right hz)

/-- A cut-frontier point off its column is on the original frontier. -/
theorem mem_proxy_frontier_of_mem_cut_frontier (B : CoupledProxyFamily G)
    {i : ι} {left : ℝ} {z : ℂ}
    (hz : z ∈ frontier (B.domain i ∩ {w : ℂ | left < w.re}))
    (hne : z.re ≠ left) : z ∈ frontier (B.domain i) := by
  have hleft : left < z.re := lt_of_le_of_ne
    (left_le_re_of_mem_proxy_cut_closure B (frontier_subset_closure hz)) hne.symm
  rcases frontier_inter_subset (B.domain i) {w : ℂ | left < w.re} hz with h | h
  · exact h.1
  · have hnot : z ∉ {w : ℂ | left < w.re} := by
      rw [(isOpen_lt continuous_const Complex.continuous_re).frontier_eq] at h
      exact h.2.2
    exact (hnot hleft).elim

/-- A safe column and the original zero-barrier sides give growth on
all of the same cut's frontier. -/
theorem logPlusNorm_proxy_value_le_on_cut_frontier (B : CoupledProxyFamily G)
    (growth : CoupledProxyGrowth G B) (i : ι) (left : ℝ)
    (hstart : (A.test i).workingAnchor - R.backstep + growth.backstep ≤ left)
    (hready : ∀ u, left ≤ u → growth.far.threshold.Ready (A.test i).path u)
    (hsafe : ∀ z ∈ closure (B.domain i), z.re = left →
      logPlusNorm (B.value i z) ≤ growth.constant * (B.scale i p z).re)
    (hfrontier : ∀ z ∈ frontier (B.domain i ∩ {w : ℂ | left < w.re}),
      z.re = left ∨ B.x i z = 0)
    {z : ℂ} (hz : z ∈ frontier (B.domain i ∩ {w : ℂ | left < w.re})) :
    logPlusNorm (B.value i z) ≤ growth.constant * (B.scale i p z).re := by
  have hclosure : z ∈ closure (B.domain i) :=
    closure_mono inter_subset_left (frontier_subset_closure hz)
  by_cases hleft : z.re = left
  · exact hsafe z hclosure hleft
  · have hside := (hfrontier z hz).resolve_left hleft
    have hle := left_le_re_of_mem_proxy_cut_closure B (frontier_subset_closure hz)
    exact growth.side_growth i z (mem_proxy_frontier_of_mem_cut_frontier B hz hleft)
      hside (hready z.re hle) (hstart.trans_lt (lt_of_le_of_ne hle (Ne.symm hleft)))

/-- Nonnegative logarithmic growth forces a nonnegative scale on the
cut frontier, including its intersections with the original column. -/
theorem proxy_scale_re_nonneg_on_cut_frontier (B : CoupledProxyFamily G)
    (growth : CoupledProxyGrowth G B) (i : ι) (left : ℝ)
    (hstart : (A.test i).workingAnchor - R.backstep + growth.backstep ≤ left)
    (hready : ∀ u, left ≤ u → growth.far.threshold.Ready (A.test i).path u)
    (hsafe : ∀ z ∈ closure (B.domain i), z.re = left →
      logPlusNorm (B.value i z) ≤ growth.constant * (B.scale i p z).re)
    (hfrontier : ∀ z ∈ frontier (B.domain i ∩ {w : ℂ | left < w.re}),
      z.re = left ∨ B.x i z = 0)
    {z : ℂ} (hz : z ∈ frontier (B.domain i ∩ {w : ℂ | left < w.re})) :
    0 ≤ (B.scale i p z).re := by
  have hlog : 0 ≤ logPlusNorm (B.value i z) := Real.log_nonneg (le_max_left _ _)
  have hbound := logPlusNorm_proxy_value_le_on_cut_frontier B growth i left
    hstart hready hsafe hfrontier hz
  nlinarith [growth.constant_positive]

/-- Interior growth supplies a preliminary lower scale bound on the
whole original cut closure. Its exceptional constant may depend on the path. -/
theorem neg_exceptional_le_proxy_scale_re_on_cut_closure (B : CoupledProxyFamily G)
    (growth : CoupledProxyGrowth G B) (i : ι) (left : ℝ)
    (hstart : (A.test i).workingAnchor - R.backstep + growth.backstep ≤ left)
    (hready : ∀ u, left ≤ u → growth.far.threshold.Ready (A.test i).path u)
    {z : ℂ} (hz : z ∈ closure (B.domain i ∩ {w : ℂ | left < w.re})) :
    -(A.test i).path.enteringExceptional p ≤ (B.scale i p z).re := by
  let U := B.domain i ∩ {w : ℂ | left < w.re}
  have hcontinuous : ContinuousOn (fun w => (B.scale i p w).re) (closure U) :=
    Complex.continuous_re.comp_continuousOn
      ((B.scale_holomorphic i p le_rfl).continuousOn.mono (closure_mono inter_subset_left))
  apply le_on_closure (s := U) ?_ continuousOn_const hcontinuous hz
  intro w hw
  have hlog : 0 ≤ logPlusNorm (B.value i w) := Real.log_nonneg (le_max_left _ _)
  have hbound := growth.growth i w hw.1 (hready w.re hw.2.le) (hstart.trans hw.2.le)
  nlinarith [growth.constant_positive]

/-- The bounded maximum principle removes the exceptional scale loss
without moving the original cut or imposing any further readiness. -/
theorem proxy_scale_re_nonneg_on_cut_closure (B : CoupledProxyFamily G)
    (growth : CoupledProxyGrowth G B) (i : ι) (left : ℝ)
    (hstart : (A.test i).workingAnchor - R.backstep + growth.backstep ≤ left)
    (hready : ∀ u, left ≤ u → growth.far.threshold.Ready (A.test i).path u)
    (hfront : ∀ z ∈ frontier (B.domain i ∩ {w : ℂ | left < w.re}),
      0 ≤ (B.scale i p z).re)
    {z : ℂ} (hz : z ∈ closure (B.domain i ∩ {w : ℂ | left < w.re})) :
    0 ≤ (B.scale i p z).re := by
  let U := B.domain i ∩ {w : ℂ | left < w.re}
  have hscale : ContinuousOn (B.scale i p) (closure U) :=
    (B.scale_holomorphic i p le_rfl).continuousOn.mono (closure_mono inter_subset_left)
  have hf : DiffContOnCl ℂ (fun w => Complex.exp (-(B.scale i p w))) U := by
    refine ⟨?_, Complex.continuous_exp.comp_continuousOn hscale.neg⟩
    intro w hw
    exact (B.scale_holomorphic i p le_rfl w (subset_closure hw.1)).differentiableAt.neg.cexp.differentiableWithinAt
  apply le_on_closure (s := U) ?_ continuousOn_const
    (Complex.continuous_re.comp_continuousOn hscale) hz
  intro w hw
  have hnorm : ‖Complex.exp (-(B.scale i p w))‖ ≤ 1 := by
    apply Hilbert16.Separation.norm_le_of_bounded_of_holomorphic_barrier
      (p := fun z : ℂ => z) (M := Real.exp ((A.test i).path.enteringExceptional p))
      hf ⟨differentiableOn_id, continuousOn_id⟩ zero_le_one (Real.exp_pos _).le
    · intro v hv
      rw [Complex.norm_exp, Complex.neg_re]
      exact Real.exp_le_exp.mpr (by linarith
        [neg_exceptional_le_proxy_scale_re_on_cut_closure B growth i left hstart hready hv])
    · intro v hv
      rw [Complex.norm_exp, Complex.neg_re]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hfront v hv))
    · intro v hv
      exact (proxy_closure_common_right_strip B (closure_mono inter_subset_left hv)).1
    · intro T
      obtain ⟨radius, hradius⟩ := re_coercive_on_proxy_closure B i T
      exact ⟨radius, fun v hv hnorm => hradius v (closure_mono inter_subset_left hv) hnorm⟩
    · exact hw
  rw [Complex.norm_exp, Complex.neg_re, Real.exp_le_one_iff] at hnorm
  change 0 ≤ (B.scale i p w).re
  linarith

end Hilbert16.PackageProofs.WeightedMaximum
