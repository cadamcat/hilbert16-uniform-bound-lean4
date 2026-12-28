import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointExtendedBox
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteBoxes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.OriginalNonclockCompactness
/-! # Compact endpoint arguments retain the actual working-state range -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint
open scoped Topology

/-- Erasing the two endpoint clocks leaves a compact tuple even when
the endpoint initial state lies outside the original admitted input box.
The complete endpoint path retains the same strict working-state bound.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–789. -/
theorem mixed_endpoint_working_compactness
    {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
    (working : (PrimitiveCertificate.mixed S C).WorkingRoom) :
    ∃ β : ℝ, 0 < β ∧ β < S.stateRadius ∧
      ∀ (x : Space a) (hx : x ∈ K.domain) (δ : ℝ) (hδ : δ ∈ Icc (0 : ℝ) 1) (left : Bool),
        C.layout ((PrimitiveCertificate.mixed S C).withoutClocks
          (mixedEndpointArguments C δ left x (K.solution x (mixedEndpointTime δ left 0)))) ∈
            mixedFiniteParameterBox S 0 0 C.amplitude β C.parameterSlack ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          |K.solution x (mixedEndpointTime δ left t)-S.stateCenter| ≤ β := by
  obtain ⟨ρ,β,hρ,hρS,hβ,hβS,hwork⟩ := working
  refine ⟨β,hβ,hβS,?_⟩
  intro x hx δ hδ left
  have hs (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      |K.solution x (mixedEndpointTime δ left t)-S.stateCenter| ≤ β :=
    (hwork x hx _ (mixedEndpointTime_mem δ left hδ t ht)).2.2
  have hb := mixed_endpoint_extended_box_mem C δ left x hx hδ _ β
    ((C.layout x).1*δ) ((C.layout x).2.1*δ) (hs 0 (by norm_num)) le_rfl le_rfl
  refine ⟨?_,hs⟩
  simp only [PrimitiveCertificate.withoutClocks,ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨⟨⟨le_rfl,le_rfl⟩,⟨le_rfl,le_rfl⟩,hb.1.2.2⟩,?_,?_⟩
  · intro j
    simp only [mul_zero,add_zero]
    exact le_rfl
  · intro j
    simp only [mul_zero,add_zero]
    exact le_rfl

end Hilbert16.RawPackets
