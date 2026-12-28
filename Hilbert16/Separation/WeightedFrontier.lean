import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.WeightedRealBounds
/-!
The safe column and the actual proxy sides give the boundary estimate
for the weighted coupled value. Damping by the growth coefficient cancels
the original boundary growth exactly. Source: §3, lines 807–832 and 888–898.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The closure of a left cut retains its original closed left bound. -/
theorem left_le_re_of_mem_proxy_cut_closure (B : CoupledProxyFamily G)
    {i : ι} {left : ℝ} {z : ℂ}
    (hz : z ∈ closure (B.domain i ∩ {w : ℂ | left < w.re})) : left ≤ z.re :=
  closure_lt_subset_le continuous_const Complex.continuous_re
    (closure_mono inter_subset_right hz)

/-- A boundary point away from the cutting column is an actual proxy
boundary point. -/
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

/-- The same original growth coefficient controls the whole cut frontier,
including its intersections with the left column. -/
theorem logPlusNorm_proxy_value_le_on_cut_frontier (B : CoupledProxyFamily G)
    (growth : CoupledProxyGrowth G B) (L : CoupledLeftColumns G B growth)
    {i : ι} {z : ℂ}
    (hz : z ∈ frontier (B.domain i ∩ {w : ℂ | L.column i < w.re})) :
    logPlusNorm (B.value i z) ≤ growth.constant * (B.scale i p z).re := by
  have hclosure : z ∈ closure (B.domain i) :=
    closure_mono inter_subset_left (frontier_subset_closure hz)
  by_cases hleft : z.re = L.column i
  · exact L.safe_growth i z hclosure hleft
  · have hside := (L.frontier i z hz).resolve_left hleft
    have hle := left_le_re_of_mem_proxy_cut_closure B (frontier_subset_closure hz)
    exact growth.side_growth i z (mem_proxy_frontier_of_mem_cut_frontier B hz hleft)
      hside (L.ready_forward i z.re hle)
      ((L.commonStart_backstep i).trans_lt (lt_of_le_of_ne hle (Ne.symm hleft)))

/-- Boundary growth itself forces the damping scale to be nonnegative
on the entire cut frontier. -/
theorem proxy_scale_re_nonneg_on_cut_frontier (B : CoupledProxyFamily G)
    (growth : CoupledProxyGrowth G B) (L : CoupledLeftColumns G B growth)
    {i : ι} {z : ℂ}
    (hz : z ∈ frontier (B.domain i ∩ {w : ℂ | L.column i < w.re})) :
    0 ≤ (B.scale i p z).re := by
  have hlog : 0 ≤ logPlusNorm (B.value i z) :=
    Real.log_nonneg (le_max_left _ _)
  have hbound := logPlusNorm_proxy_value_le_on_cut_frontier B growth L hz
  nlinarith [growth.constant_positive]

/-- Damping by the actual growth coefficient leaves only the weighted
left height on the full frontier. No sign assumption on the scale is
needed for this exact cancellation. -/
theorem norm_coupledWeightedValue_le_on_cut_frontier (B : CoupledProxyFamily G)
    (growth : CoupledProxyGrowth G B) (L : CoupledLeftColumns G B growth)
    (i : ι) (H : ℝ) (hH : 0 ≤ H) {z : ℂ}
    (hz : z ∈ frontier (B.domain i ∩ {w : ℂ | L.column i < w.re})) :
    ‖coupledWeightedValue B i H growth.constant z‖ ≤
      Real.exp (H * sSup (leftProxyHeights B i (L.column i))) := by
  have hvalue := norm_le_exp_of_logPlusNorm_le
    (logPlusNorm_proxy_value_le_on_cut_frontier B growth L hz)
  have hx : B.x i z ≤ sSup (leftProxyHeights B i (L.column i)) := by
    rcases L.frontier i z hz with hleft | hside
    · exact le_csSup (L.heights_bounded i) ⟨z,
        closure_mono inter_subset_left (frontier_subset_closure hz), hleft, rfl⟩
    · rw [hside]
      exact L.height_nonnegative i
  rw [norm_coupledWeightedValue]
  calc
    _ ≤ Real.exp (growth.constant * (B.scale i p z).re) *
        Real.exp (H * B.x i z - growth.constant * (B.scale i p z).re) :=
      mul_le_mul_of_nonneg_right hvalue (Real.exp_pos _).le
    _ = Real.exp (H * B.x i z) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hH)

end Hilbert16.Separation

#print axioms Hilbert16.Separation.left_le_re_of_mem_proxy_cut_closure
#print axioms Hilbert16.Separation.mem_proxy_frontier_of_mem_cut_frontier
#print axioms Hilbert16.Separation.logPlusNorm_proxy_value_le_on_cut_frontier
#print axioms Hilbert16.Separation.proxy_scale_re_nonneg_on_cut_frontier
#print axioms Hilbert16.Separation.norm_coupledWeightedValue_le_on_cut_frontier
