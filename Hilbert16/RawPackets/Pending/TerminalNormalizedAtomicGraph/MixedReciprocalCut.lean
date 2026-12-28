import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedClockConeLimits
/-! # Reciprocal-clock cuts with a bounded endpoint clock in every regime -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

def mixedReciprocalCut (A L W : ℝ) : ℝ := A/L+A/W
def mixedReciprocalEndpointLength (A L W : ℝ) : ℝ := A*(1+L/W)
def mixedReciprocalEndpointDamping (A L W : ℝ) : ℝ := A*(1+W/L)
def mixedReciprocalMiddleLength (A L W : ℝ) : ℝ := L*(1-2*mixedReciprocalCut A L W)
def mixedReciprocalMiddleDamping (A L W : ℝ) : ℝ := W*(1-2*mixedReciprocalCut A L W)

theorem mixedReciprocalCut_clock_identities (A L W : ℝ) (hL : L ≠ 0) (hW : W ≠ 0) :
    L*mixedReciprocalCut A L W = mixedReciprocalEndpointLength A L W ∧
      W*mixedReciprocalCut A L W = mixedReciprocalEndpointDamping A L W := by
  constructor <;> dsimp [mixedReciprocalCut,mixedReciprocalEndpointLength,mixedReciprocalEndpointDamping] <;>
    field_simp <;> ring

/-- Both elapsed primary actions exceed the same fixed cut, including
unbalanced clocks. No minimum or ordering enters the independent formula.
Source: 08-mixed.tex:3–39; 10-terminal.tex:890–945,973–1029. -/
theorem mixedReciprocalCut_bounds (A L W : ℝ) (hA : 0 ≤ A) (hL : 0 < L) (hW : 0 < W) :
    0 ≤ mixedReciprocalCut A L W ∧
      A ≤ L*mixedReciprocalCut A L W ∧ A ≤ W*mixedReciprocalCut A L W := by
  have hi := mixedReciprocalCut_clock_identities A L W hL.ne' hW.ne'
  refine ⟨add_nonneg (div_nonneg hA hL.le) (div_nonneg hA hW.le),?_,?_⟩
  · rw [hi.1,mixedReciprocalEndpointLength]
    nlinarith [div_pos hL hW]
  · rw [hi.2,mixedReciprocalEndpointDamping]
    nlinarith [div_pos hW hL]

theorem mixedReciprocalCut_tendsto (A : ℝ) (L W : ℕ → ℝ)
    (hL : Tendsto L atTop atTop) (hW : Tendsto W atTop atTop) :
    Tendsto (fun n => mixedReciprocalCut A (L n) (W n)) atTop (𝓝 0) := by
  simpa only [mixedReciprocalCut,div_eq_mul_inv,mul_zero,add_zero,Function.comp_def] using
    ((tendsto_const_nhds (x := A)).mul (tendsto_inv_atTop_zero.comp hL)).add
      ((tendsto_const_nhds (x := A)).mul (tendsto_inv_atTop_zero.comp hW))

/-- Removing both endpoint pieces preserves divergence of both middle
clocks. This uses the same original sequence and a fixed cut chosen once.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778. -/
theorem mixedReciprocalMiddle_large (A : ℝ) (L W : ℕ → ℝ)
    (positive : ∀ n, 0 < L n ∧ 0 < W n)
    (hL : Tendsto L atTop atTop) (hW : Tendsto W atTop atTop) :
    Tendsto (fun n => mixedReciprocalMiddleLength A (L n) (W n)) atTop atTop ∧
      Tendsto (fun n => mixedReciprocalMiddleDamping A (L n) (W n)) atTop atTop := by
  have hs := (mixedReciprocalCut_tendsto A L W hL hW).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/4))
  constructor
  · apply tendsto_atTop_mono' atTop _ (hL.const_mul_atTop (by norm_num : 0 < (1/2 : ℝ)))
    filter_upwards [hs] with n hn
    dsimp [mixedReciprocalMiddleLength]
    nlinarith [(positive n).1]
  · apply tendsto_atTop_mono' atTop _ (hW.const_mul_atTop (by norm_num : 0 < (1/2 : ℝ)))
    filter_upwards [hs] with n hn
    dsimp [mixedReciprocalMiddleDamping]
    nlinarith [(positive n).2]

theorem mixedReciprocalMiddle_ratio (A L W : ℝ)
    (hcut : mixedReciprocalCut A L W < 1/2) :
    mixedReciprocalMiddleDamping A L W / mixedReciprocalMiddleLength A L W = W/L := by
  have h : 1-2*mixedReciprocalCut A L W ≠ 0 := by linarith
  exact mul_div_mul_right W L h

end Hilbert16.RawPackets
