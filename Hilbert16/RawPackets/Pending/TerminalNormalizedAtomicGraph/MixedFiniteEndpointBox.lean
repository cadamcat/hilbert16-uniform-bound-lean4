import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointExtendedBox
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteBoxes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteProfiles
/-! # Broad finite mixed boxes under repeated affine time restriction -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Metric Hilbert16.Blueprint

/-- Affine restriction contracts the independent profiles and preserves
all closed rate inequalities. Only the actual new initial state needs a
working-state bound; no smaller old input admission is used.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–789. -/
theorem mixedFiniteEndpointParameters_box {S : MixedSpec}
    {p : MixedFiniteParameters S} {M N α β σ : ℝ}
    (hp : p ∈ mixedFiniteParameterBox S M N α β σ)
    (δ : ℝ) (hδ : δ ∈ Icc (0 : ℝ) 1) (left : Bool) (v M' N' : ℝ)
    (hv : |v-S.stateCenter| ≤ β) (hL : p.1*δ ≤ M') (hW : p.2.1*δ ≤ N') :
    mixedFiniteEndpointParameters S p δ left v ∈ mixedFiniteParameterBox S M' N' α β σ := by
  have hshiftL : 0 ≤ (if left then (0 : ℝ) else 1-δ) := by
    cases left <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> linarith [hδ.2]
  have hshiftR : 0 ≤ (if left then 1-δ else (0 : ℝ)) := by
    cases left <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> linarith [hδ.2]
  refine ⟨⟨⟨mul_nonneg hp.1.1.1 hδ.1,hL⟩,⟨mul_nonneg hp.1.2.1.1 hδ.1,hW⟩,?_,?_,?_,?_⟩,?_,?_⟩
  · rw [mem_closedBall,dist_zero_right]
    exact (mixedFiniteProfiles_norm_le S.left p.1 p.2.1 _ p.2.2.1 hp.2.1 hshiftL).trans
      (by simpa only [mem_closedBall,dist_zero_right] using hp.1.2.2.1)
  · rw [mem_closedBall,dist_zero_right]
    exact (mixedFiniteProfiles_norm_le S.right p.1 p.2.1 _ p.2.2.2.1 hp.2.2 hshiftR).trans
      (by simpa only [mem_closedBall,dist_zero_right] using hp.1.2.2.2.1)
  · simpa only [mixedFiniteEndpointParameters,mem_closedBall,Real.dist_eq] using hv
  · exact hp.1.2.2.2.2.2
  · intro j
    change 0 ≤ (S.left.intercept j : ℝ)*(p.1*δ)+(S.left.slope j : ℝ)*(p.2.1*δ)
    nlinarith only [mul_nonneg (hp.2.1 j) hδ.1]
  · intro j
    change 0 ≤ (S.right.intercept j : ℝ)*(p.1*δ)+(S.right.slope j : ℝ)*(p.2.1*δ)
    nlinarith only [mul_nonneg (hp.2.2 j) hδ.1]

end Hilbert16.RawPackets
