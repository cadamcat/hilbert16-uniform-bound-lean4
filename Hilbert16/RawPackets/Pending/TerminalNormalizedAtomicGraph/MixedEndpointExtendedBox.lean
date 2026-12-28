import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteBoxes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteProfiles
/-! # Actual endpoint tuples in a larger retained working-state box -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Metric Hilbert16.Blueprint

/-- Positive affine time restriction preserves the closed rate and
amplitude constraints. The initial state uses any supplied working-state
radius, without requiring the old admitted input radius.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–789. -/
theorem mixed_endpoint_extended_box_mem {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (δ : ℝ) (left : Bool) (x : Space a) (hx : x ∈ K.domain)
    (hδ : δ ∈ Icc (0 : ℝ) 1) (v β M N : ℝ) (hv : |v-S.stateCenter| ≤ β)
    (hL : (C.layout x).1*δ ≤ M) (hW : (C.layout x).2.1*δ ≤ N) :
    C.layout (mixedEndpointArguments C δ left x v) ∈
      mixedFiniteParameterBox S M N C.amplitude β C.parameterSlack := by
  obtain ⟨hl,hw,_,_,_,_,_,he,hd,_,hη⟩ := (C.admitted x).mp hx
  have hb := mixedFiniteParameterBox_original_mem C x hx (C.layout x).1 (C.layout x).2.1 le_rfl le_rfl
  have hshiftL : 0 ≤ (if left then (0 : ℝ) else 1-δ) := by
    cases left <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> linarith [hδ.2]
  have hshiftR : 0 ≤ (if left then 1-δ else (0 : ℝ)) := by
    cases left <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> linarith [hδ.2]
  rw [mixedEndpointArguments_layout]
  refine ⟨⟨⟨mul_nonneg hl.le hδ.1,hL⟩,⟨mul_nonneg hw.le hδ.1,hW⟩,?_,?_,?_,?_⟩,?_,?_⟩
  · rw [mem_closedBall,dist_zero_right]
    exact (mixedFiniteProfiles_norm_le S.left (C.layout x).1 (C.layout x).2.1 _
      (C.layout x).2.2.1 hb.2.1 hshiftL).trans he.le
  · rw [mem_closedBall,dist_zero_right]
    exact (mixedFiniteProfiles_norm_le S.right (C.layout x).1 (C.layout x).2.1 _
      (C.layout x).2.2.2.1 hb.2.2 hshiftR).trans hd.le
  · simpa only [mixedFiniteEndpointParameters,mem_closedBall,Real.dist_eq] using hv
  · rw [mem_closedBall,dist_eq_norm]
    exact hη.le
  · intro j
    change 0 ≤ (S.left.intercept j : ℝ)*((C.layout x).1*δ)+
      (S.left.slope j : ℝ)*((C.layout x).2.1*δ)
    nlinarith only [mul_nonneg (hb.2.1 j) hδ.1]
  · intro j
    change 0 ≤ (S.right.intercept j : ℝ)*((C.layout x).1*δ)+
      (S.right.slope j : ℝ)*((C.layout x).2.1*δ)
    nlinarith only [mul_nonneg (hb.2.2 j) hδ.1]

end Hilbert16.RawPackets
