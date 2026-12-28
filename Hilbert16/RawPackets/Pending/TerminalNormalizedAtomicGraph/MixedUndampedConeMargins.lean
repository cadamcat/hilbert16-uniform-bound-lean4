import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeCone
/-! # Divergent affine margins for independent undamped clock cones -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

theorem mixed_affine_clock_action_large (L W : ℕ → ℝ) (r b c : ℝ)
    (positive : ∀ n, 0 < L n) (large : Tendsto L atTop atTop)
    (ratio : Tendsto (fun n => W n/L n) atTop (𝓝 r)) (h : 0 < b+c*r) :
    Tendsto (fun n => b*L n+c*W n) atTop atTop := by
  have hf : Tendsto (fun n => b+c*(W n/L n)) atTop (𝓝 (b+c*r)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul ratio)
  apply (hf.pos_mul_atTop h large).congr'
  apply Eventually.of_forall
  intro n
  field_simp [(positive n).ne']
  <;> ring

/-- Both cone faces have divergent affine action. At the zero slope the
lower-face action is exactly the second clock, which is still large.
Source: 08-mixed.tex:41–65; 10-terminal.tex:973–1029. -/
theorem MixedUndampedSlopeCone.affine_margins {S : MixedSpec}
    {Q : MixedUndampedMiddleSource S} (D : MixedUndampedSlopeCone Q)
    (L W : ℕ → ℝ) (positive : ∀ n, 0 < L n)
    (largeL : Tendsto L atTop atTop) (largeW : Tendsto W atTop atTop)
    (ratio : Tendsto (fun n => W n/L n) atTop (𝓝 S.slopeLimit)) :
    Tendsto (fun n => -D.lower*L n+W n) atTop atTop ∧
      Tendsto (fun n => D.upper*L n-W n) atTop atTop := by
  constructor
  · rcases D.lower_limit with h | ⟨_,h⟩
    · simpa only [one_mul] using mixed_affine_clock_action_large L W S.slopeLimit
        (-D.lower) 1 positive largeL ratio (by linarith)
    · simpa only [h,neg_zero,zero_mul,zero_add] using largeW
  · simpa only [neg_one_mul,← sub_eq_add_neg] using mixed_affine_clock_action_large L W S.slopeLimit
      D.upper (-1) positive largeL ratio (by linarith [D.upper_limit])

end Hilbert16.RawPackets
